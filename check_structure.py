"""Check the arrangement of the files of the three libraries. This needs no Lean.

`VertexAlgebraTools` consists of directories in a fixed order. The table `MAY_IMPORT` says from which other directories the
files of a directory may import. If a new file does not fit, it belongs to a later directory, or it treats two topics."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
TOOLS, ALGEBRA, MATRICES = "VertexAlgebraTools", "W1Infinity", "RectangularW"
MAY_IMPORT = {
    "Algebra": [],
    "Series": ["Algebra"],
    "LinearAlgebra": ["Algebra"],
    "Induction": ["Algebra"],
    "CommutingTriples": ["Algebra"],
    "PlanePartitions": ["Algebra"],
    "DifferentialOperators": ["Algebra", "Series"],
    "Basic": ["Algebra"],
    "Constructions": ["Algebra", "Basic"],
    "Conformal": ["Algebra", "Basic", "Constructions"],
    "FreeBosons": ["Algebra", "Basic", "Constructions"],
    "OperatorProducts": ["Algebra", "Basic", "Constructions"],
    "SimpleQuotients": ["Algebra", "Basic", "Constructions", "Conformal", "OperatorProducts"],
    "Correlators": ["Algebra", "Series", "DifferentialOperators", "Basic", "Constructions", "Conformal", "FreeBosons",
        "OperatorProducts", "SimpleQuotients"],
    "LeadingTerms": ["Algebra", "Basic", "OperatorProducts"],
    "IndexCalculus": ["Algebra", "Basic", "OperatorProducts"],
    "AffineAlgebras": ["Algebra", "Basic", "Constructions", "OperatorProducts", "SimpleQuotients"],
    "Modules": ["Algebra", "Basic", "Constructions", "Conformal", "FreeBosons", "OperatorProducts", "Correlators",
        "LinearAlgebra"],
    "WeylModules": ["Algebra", "Series", "Basic", "Constructions", "OperatorProducts", "LeadingTerms", "Modules"],
    "ModeLocalization": ["Algebra", "Basic", "Constructions", "OperatorProducts", "Modules"],
    "FreePairs": ["Algebra", "Basic", "Constructions", "OperatorProducts", "Modules", "ModeLocalization"],
    "BRST": ["Algebra", "Basic", "Constructions", "OperatorProducts", "LeadingTerms", "AffineAlgebras", "Modules",
        "WeylModules"],
    "GeneralLinear": ["Algebra", "Basic", "Constructions", "OperatorProducts", "AffineAlgebras", "Modules",
        "WeylModules", "BRST"],
    "Representations": ["Algebra", "Basic", "OperatorProducts", "LeadingTerms", "AffineAlgebras", "GeneralLinear"],
    "MultiplicitySpaces": ["Algebra", "Basic", "Constructions", "FreeBosons", "OperatorProducts", "AffineAlgebras",
        "Modules", "WeylModules", "BRST", "GeneralLinear", "Representations"],
}
# The files on matrices of fields that compare with the algebra with one field in every weight.
COMPARISONS = {MATRICES + ".RankOne", MATRICES + ".Correlators.RankOneFormula"}
# The files on matrices with even and odd indices. The other files do not import them.
SIGNS = MATRICES + ".Super."
IMPORT = re.compile(r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)


def modules(library):
    """All modules below a directory, with their imports."""
    found = {}
    for path in sorted((ROOT / library).rglob("*.lean")):
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        found[name] = [m for m in IMPORT.findall(path.read_text(encoding="utf-8")) if not m.startswith("Mathlib")]
    return found


def lists(module, expected):
    """A file that collects others must import exactly these."""
    path = ROOT / (module.replace(".", "/") + ".lean")
    listed = set(re.findall(r"^public import (\S+)", path.read_text(encoding="utf-8"), re.M))
    for name in sorted(listed ^ expected):
        yield f"{module}: {'imports' if name in listed else 'does not import'} {name}"


def errors():
    order = list(MAY_IMPORT)
    for k, (topic, others) in enumerate(MAY_IMPORT.items()):
        if not set(others) <= set(order[:k]):
            yield f"MAY_IMPORT: {topic} may import only directories in front of it"
    files = {library: modules(library) for library in (TOOLS, ALGEBRA, MATRICES)}
    guides = {f"{TOOLS}.{topic}" for topic in order}
    collecting = {TOOLS, ALGEBRA, MATRICES, *guides}
    if unknown := {m for m in files[TOOLS] if m not in guides and m.split(".")[1] not in MAY_IMPORT} - {TOOLS + ".Audit"}:
        yield f"not in a directory of {TOOLS}: {', '.join(sorted(unknown))}"
    known = {m for library in files.values() for m in library} | collecting
    for library, found in files.items():
        for module, imports in found.items():
            if module.endswith(".Audit") or module in guides:
                continue
            for name in imports:
                if name not in known:
                    yield f"{module}: unknown module {name}"
                elif name in collecting:
                    yield f"{module}: imports {name}, which is only for users of the library"
                elif library == TOOLS and (not name.startswith(TOOLS + ".") or name.split(".")[1] not in
                                           (module.split(".")[1], *MAY_IMPORT[module.split(".")[1]])):
                    yield f"{module}: may not import {name}"
                elif library == ALGEBRA and name.startswith(MATRICES + ".") or (
                        library == MATRICES and name.startswith(ALGEBRA + ".") and module not in COMPARISONS):
                    yield f"{module}: may not import {name}"
                elif name.startswith(SIGNS) and not module.startswith(SIGNS):
                    yield f"{module}: may not import {name}, a file on even and odd matrix indices"
    yield from lists(TOOLS, guides)
    for guide in sorted(guides):
        yield from lists(guide, {m for m in files[TOOLS] if m.startswith(guide + ".")})
    for library in (ALGEBRA, MATRICES):
        yield from lists(library, set(files[library]) - {library + ".Audit"})


def main():
    found = list(errors())
    if found:
        sys.exit("\n".join(found))
    print("The arrangement of the files is correct.")


if __name__ == "__main__":
    main()
