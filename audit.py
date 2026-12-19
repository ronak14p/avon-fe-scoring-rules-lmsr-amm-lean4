"""Check the Lean source inventory, kernel reports and assumption ledger."""
import csv
import re
import sys
from pathlib import Path

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

names = []
for source in sorted(Path("Markets").glob("*.lean")) + [Path("Markets.lean")]:
    body = source.read_text()
    require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern)\b', body), source)
    require(not re.search(r'\b(lemma|example|postulate)\b', body), source)
    found = re.findall(r'^theorem (\w+)', body, re.M)
    require(len(found) == len(re.findall(r'\btheorem\b', body)), source)
    names.extend(found)
require(len(names) == len(set(names)) > 0, "duplicate or absent declarations")
commands = "import Markets\n\n" + "".join(f"#print axioms Market.{name}\n" for name in names)
if sys.argv[1:] == ["generate"]:
    Path("Audit.lean").write_text(commands)
    sys.exit()
require(Path("Audit.lean").read_text() == commands, "audit inventory changed")
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = set()
reports = Path("axioms.txt").read_text().splitlines()
require(len(reports) == len(names), "incomplete audit")
for name, line in zip(names, reports):
    result = re.fullmatch(r"'Market\.(\w+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
    require(result and result[1] == name, line)
    if result[2]:
        used.update(result[2].split(", "))
require(used <= allowed, used)
rows = list(csv.DictReader(Path("assumptions.tsv").open(), delimiter="\t"))
covered = [name for row in rows for name in row["declarations"].split()]
require(sorted(covered) == sorted(names), "ledger mismatch")
require(all(all(row.values()) for row in rows), "empty ledger field")
print(f"{len(names)} theorems checked. Dependencies allowed and used: {', '.join(sorted(used))}")
