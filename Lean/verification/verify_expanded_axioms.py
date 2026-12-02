#!/usr/bin/env python3
import re
import sys
from pathlib import Path

expected = Path(sys.argv[1]).read_text().split()
assert len(expected) > 26 and len(expected) == len(set(expected))
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = {}
for line in Path(sys.argv[2]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
    if not m:
        continue
    name, axioms = m.groups()
    if name in found:
        raise ValueError(f"Repeated axiom receipt: {name}")
    found[name] = frozenset(x.strip() for x in (axioms or "").split(",") if x.strip())
if set(found) != set(expected):
    raise ValueError(f"Anchor mismatch; missing {set(expected)-set(found)}, unexpected {set(found)-set(expected)}")
if any(found[n] != allowed for n in expected[:26]):
    raise ValueError("One or more inherited anchor axiom sets differ from the frozen L5 result")
for n in expected:
    if not found[n] <= allowed:
        raise ValueError(f"Prohibited axiom(s) for {n}: {found[n]-allowed}")
    print(f"{n}\t{','.join(sorted(found[n]))}")
print(f"PASS: {len(expected)} exact audited names; no axioms beyond Lean standard allowlist")
