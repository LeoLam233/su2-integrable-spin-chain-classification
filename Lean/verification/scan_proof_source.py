#!/usr/bin/env python3
import re
from pathlib import Path
import sys

# Source diagnostic only. Axiom checking and kernel replay are independent.
def hide_comments_and_strings(s):
    depth, string, i = 0, False, 0
    result = []
    while i < len(s):
        two = s[i:i+2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/":
                depth -= 1
                i += 2
                continue
        elif string:
            if s[i] == "\\" and i+1 < len(s):
                i += 2
                continue
            if s[i] == '"':
                string = False
        else:
            if two == "/-":
                depth = 1
                i += 2
                continue
            if two == "--":
                nl = s.find("\n", i+2)
                i = len(s) if nl == -1 else nl
                continue
            if s[i] == '"':
                string = True
            else:
                result.append(s[i])
                i += 1
                continue
        if s[i] == "\n":
            result.append("\n")
        i += 1
    if depth:
        raise ValueError("Unterminated block comment")
    return "".join(result)

paths = [Path("AllSpin.lean"), *sorted(Path("AllSpin").glob("*.lean"))]
pat = re.compile(r"\b(sorry|admit|native_decide|implemented_by)\b|@\[\s*extern\b|^\s*(?:private\s+|protected\s+)?(axiom|unsafe)\b")
hits = []
for path in paths:
    text = hide_comments_and_strings(path.read_text(encoding="utf-8"))
    for line_number, line in enumerate(text.splitlines(), 1):
        if pat.search(line):
            hits.append((path, line_number, line.strip()))
print(f"Scanned {len(paths)} Lean files including root aggregate; forbidden-token hits: {len(hits)}")
for h in hits:
    print(*h, sep="\t")
sys.exit(bool(hits))
