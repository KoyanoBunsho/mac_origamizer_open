"""Build Lean and check the axiom reports for the grid reduction."""

from pathlib import Path
import re
import subprocess

LEAN = Path(__file__).resolve().parents[1] / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify():
    subprocess.run(["lake", "build"], cwd=LEAN, check=True)
    audit = LEAN / "Audit.lean"
    requested = {
        "Origamizer." + name
        for name in re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
    }
    result = subprocess.run(
        ["lake", "env", "lean", audit.name],
        cwd=LEAN,
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    )
    print(result.stdout, end="")
    seen = set()
    for name, axioms in re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout,
    ):
        unexpected = {
            token.strip() for token in axioms.split(",") if token.strip()
        } - ALLOWED
        if unexpected:
            raise RuntimeError(f"Unexpected axioms in {name}: {unexpected}")
        seen.add(name)
    if not requested or seen != requested:
        raise RuntimeError(f"Unexpected or missing axiom report: {requested ^ seen}")
    print(f"{len(seen)} declarations checked.")


if __name__ == "__main__":
    verify()
