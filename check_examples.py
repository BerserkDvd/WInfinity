"""Check each Lean block in the package documentation in a fresh Lean process."""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LIBRARIES = ("VertexAlgebraTools", "W1Infinity", "RectangularW")
ANY = "(?:" + "|".join(LIBRARIES) + ")"


def examples(path, *, required=True):
    """Read fenced Lean blocks. Never treat a missing end fence as a passing check."""
    lines = path.read_text(encoding="utf-8").splitlines()
    start = None
    found = False
    for number, line in enumerate(lines, 1):
        if start is None:
            if re.match(r"^\s*```\s*lean", line, re.I):
                if line.rstrip() != "```lean":
                    raise ValueError(f"{path}:{number}: use a ```lean fence")
                start = number
        elif line.strip().startswith("```"):
            if line.rstrip() != "```":
                raise ValueError(f"{path}:{start}: missing closing fence")
            code = "\n".join(lines[start:number - 1]) + "\n"
            if not re.search(rf"^import {ANY}(?:\.\w+)+\s*$", code, re.M):
                raise ValueError(f"{path}:{start}: expected a focused import")
            yield start + 1, code
            found = True
            start = None
    if start is not None:
        raise ValueError(f"{path}:{start}: unclosed Lean block")
    if required and not found:
        raise ValueError(f"{path}: no Lean examples")


def companion_entries(root, text):
    """Check each source link against the exported declaration header."""
    topic = None
    seen = set()
    link = re.compile(rf"\[`([\w.]+)`\]\(({ANY}/[\w/]+)\.lean#L(\d+)\)")
    for line in text.splitlines():
        if line.startswith("## "):
            topic = line[3:]
        matches = link.findall(line)
        if line.count("[`") != len(matches):
            raise ValueError(f"malformed companion link in {line}")
        for name, path, number in matches:
            if not topic or name in seen:
                raise ValueError(f"missing topic or duplicate name for {name}")
            src = (root / (path + ".lean")).read_text(encoding="utf-8").splitlines()
            i = int(number) - 1
            leaf = name.split(".")[-1]
            if not 0 <= i < len(src) or not re.search(
                    rf"\b(?:def|theorem|abbrev|structure|lemma) (?:[\w.]+\.)?{leaf}\b", src[i]):
                raise ValueError(f"stale source link for {name} at {path}:{number}")
            seen.add(name)
            yield path.replace("/", "."), topic, name, i + 1
    if not seen:
        raise ValueError("empty companion index")


def checked_index(root, companion, reference):
    """Every lookup in the reference must point to the same theorem as the companion."""
    entries = list(companion_entries(root, companion))
    targets = {name: (module, line) for module, _, name, line in entries}
    for module, _, name, line in companion_entries(root, reference):
        if targets.get(name) != (module, line):
            raise ValueError(f"reference link differs from companion for {name}")
    return entries


def named_links(root, text):
    """A link from the name of a definition or a theorem must lead to the file that contains it."""
    link = re.compile(r"\[`([^`]+)`\]\((?:\.\./)*([\w/]+)\.lean(?:#L\d+)?\)")
    for name, path in link.findall(text):
        leaf = re.escape(name.split()[0].split(".")[-1])
        source = (root / (path + ".lean")).read_text(encoding="utf-8")
        if not ("/" + path).endswith("/" + name.replace(".", "/")) and not re.search(
                rf"\b(?:def|theorem|abbrev|structure|class|inductive|instance|lemma) (?:\S+\.)?{leaf}(?![\w'.])", source):
            raise ValueError(f"{path}.lean does not contain {name}")
        yield name, path


def full_name(module, name):
    """Names are written without the name of the library that contains the file."""
    return name if name.split(".")[0] in LIBRARIES else module.split(".")[0] + "." + name


def check_companion():
    entries = checked_index(ROOT, (ROOT / "Companion.md").read_text(encoding="utf-8"),
                            (ROOT / "Reference.md").read_text(encoding="utf-8"))
    code = "".join(f"import {library}\n" for library in LIBRARIES)
    code += "".join(f"#check {full_name(module, name)}\n" for module, _, name, _ in entries)
    lean = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          cwd=ROOT, input=code, text=True, encoding="utf-8", stdout=subprocess.PIPE)
    if lean.returncode:
        sys.exit(lean.stdout)
    print(f"Checked {len(entries)} declarations and the companion and reference links.", flush=True)


def main():
    count = sum(len(list(named_links(ROOT, path.read_text(encoding="utf-8")))) for path in ROOT.rglob("*.md")
                if ".lake" not in path.parts)
    print(f"Checked the files in {count} links with names.", flush=True)
    check_companion()
    guides = sorted((ROOT / "Guides").rglob("*.md"))
    if not guides:
        raise ValueError("no guides found")
    count = 0
    required = [ROOT / "Examples.md", ROOT / "WorkedExamples.md", *guides, ROOT / "README.md"]
    for path in [*required, *sorted(set(ROOT.glob("*.md")) - set(required))]:
        for line, code in examples(path, required=path in required):
            label = f"{path.relative_to(ROOT)}:{line}"
            print(f"Checking {label}", flush=True)
            result = subprocess.run(
                ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                 "-DwarningAsError=true", "--stdin"],
                cwd=ROOT, input=code, text=True, encoding="utf-8",
            )
            if result.returncode:
                sys.exit(f"{label}: failed (line numbers in Lean output are relative to this block)")
            count += 1
    print(f"Checked {count} independent Lean examples.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
