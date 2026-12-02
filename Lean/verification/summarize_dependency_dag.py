#!/usr/bin/env python3
"""Summarize actual Lean value/type/structure dependencies from a separately generated DAG."""
import argparse
import collections
import csv
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("dag", type=Path)
args = parser.parse_args()
root_list = []
declarations = {}
edges = collections.defaultdict(list)
expected_roots = None
got_header = False
with args.dag.open(encoding="utf-8") as fh:
    for number, line in enumerate(fh, 1):
        fields = line.rstrip("\n").split("\t")
        tag = fields[0]
        if tag == "KERNEL_DAG_V1" and number == 1:
            got_header = True
        elif tag == "ROOT" and len(fields) == 3:
            _, symbol, module = fields
            root_list.append((symbol, module))
        elif tag == "DECL" and len(fields) == 5:
            _, symbol, origin, kind, has_body = fields
            if symbol in declarations:
                raise ValueError(f"Duplicate declaration {symbol}")
            declarations[symbol] = origin, kind, has_body
        elif tag in {"BODY", "TYPE", "STRUCTURE"} and len(fields) == 5:
            _, source, target, module, kind = fields
            edges[source].append((tag, target, module, kind))
        elif tag == "END" and len(fields) == 2:
            expected_roots = int(fields[1].removeprefix("root_count="))
        else:
            raise ValueError(f"Unexpected line {number}: {line!r}")
if not got_header or expected_roots != len(root_list) or not root_list:
    raise ValueError("Truncated or malformed dependency DAG")

def closure(root: str, body_only: bool):
    seen = set()
    external = set()
    todo = [root]
    while todo:
        symbol = todo.pop()
        if symbol in seen:
            continue
        seen.add(symbol)
        for kind, dep, module, declkind in edges[symbol]:
            if body_only and kind != "BODY":
                continue
            if dep in declarations:
                if declarations[dep][0] != module:
                    raise ValueError(f"Provenance mismatch for {dep}")
                todo.append(dep)
            else:
                if module.startswith("AllSpin."):
                    raise ValueError(f"Unexpanded local dependency {dep}")
                external.add((dep, module, declkind))
    return seen, external

out = csv.writer(__import__("sys").stdout, dialect="excel-tab", lineterminator="\n")
out.writerow(["target", "origin", "direct_body_edges", "direct_type_edges", "body_closure_local", "body_external_boundary", "full_closure_local", "full_external_boundary", "project_axioms", "direct_project_proofs"])
for target, origin in root_list:
    info = declarations[target]
    if info[0] != origin or info[1] not in {"theorem", "definition", "opaque"} or info[2] != "true":
        raise ValueError(f"Root {target} has no concrete loaded kernel theorem/definition value")
    body, bext = closure(target, True)
    full, fext = closure(target, False)
    axioms = [d for d in full if declarations[d][1] == "axiom"]
    if axioms:
        raise ValueError(f"Project axiom(s) in {target}: {axioms!r}")
    direct_project = sorted({
        d for k, d, _m, kind in edges[target]
        if k == "BODY" and kind == "theorem" and d in declarations
    })
    out.writerow([target, origin,
                  sum(k == "BODY" for k, *_ in edges[target]),
                  sum(k == "TYPE" for k, *_ in edges[target]),
                  len(body)-1, len(bext), len(full)-1, len(fext), len(axioms),
                  ";".join(direct_project)])
