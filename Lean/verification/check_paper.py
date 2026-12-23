"""Check the paper map against Lean sources and the kernel dependency graph.

Run in Lean/ with Python 3.10+. Use --replay verification_output after verify.sh
to check the new graph and read back the linked public declarations in Lean.
"""
import argparse
import collections
import csv
import io
import re
import subprocess
import tarfile
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def text(path):
    return Path(path).read_text(encoding="utf-8")


def read_graph(lines):
    roots, declarations = set(), {}
    edges = collections.defaultdict(set)
    for line in lines:
        tag, *fields = line.decode().rstrip().split("\t")
        if tag == "ROOT":
            roots.add(fields[0])
        elif tag == "DECL":
            declarations[fields[0]] = fields[1]
        elif tag in {"TYPE", "BODY", "STRUCTURE"} and fields[2].startswith("AllSpin"):
            edges[fields[0]].add(fields[1])
    require(tag == "END" and fields == [f"root_count={len(roots)}"], "Incomplete graph")
    require(roots == set(text("checks/ExpectedAxiomAnchors.txt").split()), "Root list changed")
    reachable = collections.defaultdict(set)
    for root in roots:
        todo = [root]
        while todo:
            node = todo.pop()
            require(node in declarations, node)
            if root not in reachable[node]:
                reachable[node].add(root)
                todo.extend(edges[node])
    require(set(reachable) == set(declarations), "Disconnected graph")
    return roots, declarations, reachable


def paper_links():
    paper = text("../classification.tex").splitlines()
    guide = text("PAPER.md")
    names = {}
    spans = collections.defaultdict(list)
    covered = set()
    chapters = re.findall(r"\*\*\[.+?\]\(\.\./classification.tex#L(\d+)-L(\d+)\)\*\* [^\n]+\n\n([^\n]+)", guide)
    for start, end, row in chapters:
        a, b = int(start), int(end)
        require(1 <= a <= b <= len(paper), (a, b))
        covered.update(range(a, b + 1))
        links = re.findall(r"\[`([\w.]+)`\]\((AllSpin/\w+\.lean)#L(\d+)\)", row)
        require(links and len(links) == row.count("](AllSpin/"), row)
        for short, path, number in links:
            line = text(path).splitlines()[int(number) - 1]
            match = re.search(r"\b(theorem|lemma|structure|def|abbrev) " + re.escape(short) + r"(?=\s|$)", line)
            require(match, (short, path, number))
            module = path[:-5].replace("/", ".")
            name = "AllSpin." + short
            if "private " in line:
                name = f"_private.{module}.0.{name}"
            entry = (module, path, number, match[1])
            require(names.setdefault(name, entry) == entry, name)
            spans[name].append(f"{a}-{b}")
    start = paper.index(r"\begin{abstract}") + 1
    end = paper.index(r"\paragraph{Formalization.}")
    missing = [i for i in range(start, end) if paper[i-1].strip() and i not in covered
               and not paper[i-1].startswith(r"\Needspace")]
    require(not missing, f"Unmapped manuscript lines {missing}")
    require(len(names) == 233, f"Found {len(names)} distinct references")
    print(f"{len(chapters)} passages, {len(names)} declarations")
    return names, spans


def make_index(graph, names, spans):
    roots, declarations, reachable = graph
    require(roots <= names.keys(), "Missing checked entry point")
    output = io.StringIO()
    table = csv.writer(output, delimiter="\t", lineterminator="\n")
    table.writerow(["declaration", "source", "line", "kind", "tex_lines", "role", "reachable_from"])
    for name, (module, path, number, kind) in sorted(names.items()):
        if name in declarations:
            require(declarations[name] == module, name)
            role = "root" if name in roots else "dependency"
        else:
            require(not name.startswith("_private."), name)
            role = "separate"
        table.writerow([name, path, number, kind, ",".join(spans[name]), role,
                        ",".join(sorted(reachable.get(name, ("-",))))])
    return output.getvalue()


def readback(output, names):
    public = {n for n in names if n.startswith("AllSpin.")}
    query = output / "PaperStatements.lean"
    query.write_text("import AllSpin\n\n" + "".join(
        f"#check @{n}\n#print axioms {n}\n" for n in sorted(public)), encoding="utf-8")
    log = output / "paper-statements.log"
    with log.open("w", encoding="utf-8") as dest:
        result = subprocess.run(["lake", "env", "lean", str(query)], stdout=dest, check=False)
    if result.returncode:
        print("\n".join(line for line in text(log).splitlines() if "error:" in line))
        result.check_returncode()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found = {}
    for line in text(log).splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if match:
            name, axioms = match.groups()
            require(name not in found, name)
            found[name] = set((axioms or "").split(", ")) - {""}
            require(found[name] <= allowed, (name, found[name]))
    require(public == found.keys(), sorted(public ^ found.keys()))
    print(f"Checked types and axiom dependencies of {len(public)} public declarations")


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--replay", type=Path, help="output directory from verify.sh")
parser.add_argument("--write-index", action="store_true", help="regenerate the index from archived evidence")
args = parser.parse_args()
names, spans = paper_links()
with tarfile.open("evidence/kernel-dependencies.tar.gz") as archive:
    index = make_index(read_graph(archive.extractfile("kernel_dependency_dag.tsv")), names, spans)
if args.write_index:
    Path("declarations.tsv").write_text(index, encoding="utf-8", newline="\n")
require(index == text("declarations.tsv"), "Outdated declaration index")
if args.replay:
    with (args.replay / "kernel_dependency_dag.tsv").open("rb") as dag:
        require(index == make_index(read_graph(dag), names, spans), "Replay graph differs for mapped declarations")
    readback(args.replay, names)
