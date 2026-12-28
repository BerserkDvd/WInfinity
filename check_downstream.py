"""Compile the README and worked examples as modules in a separate Lake project."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
DEPENDENCY = 'git = "https://github.com/DGaiotto/WInfinity"\nrev = "main"\n'
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
from check_examples import examples  # noqa: E402


def client(work):
    """Replace the address by this copy and reuse the package checkouts at their locked revisions."""
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    packages = ROOT / ".lake/packages"
    readme = ROOT / "README.md"
    configs = re.findall(r"^```toml\n(.*?)^```$", readme.read_text(encoding="utf-8"), re.M | re.S)
    if len(configs) != 1 or configs[0].count(DEPENDENCY) != 1:
        raise ValueError("expected one README lakefile with a Git dependency on WInfinity")
    # The temporary project lives outside the source directory. The rest stays as in the README.
    config = configs[0].replace(DEPENDENCY, f"path = {json.dumps(str(ROOT), ensure_ascii=False)}\n")
    config = f"packagesDir = {json.dumps(str(packages), ensure_ascii=False)}\n" + config
    (work / "lakefile.toml").write_text(config, encoding="utf-8")
    (work / "Client").mkdir()
    [(_, sample)] = examples(readme)
    (work / "Client/Start.lean").write_text(sample, encoding="utf-8")
    imports = ["import Client.Start\n"]
    for i, (_, code) in enumerate(examples(ROOT / "WorkedExamples.md"), 1):
        (work / f"Client/Case{i}.lean").write_text(code, encoding="utf-8")
        imports.append(f"import Client.Case{i}\n")
    (work / "Client.lean").write_text("".join(imports), encoding="utf-8")


def main():
    env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")
    for name in ["LEAN_PATH", "LEAN_SRC_PATH"]:
        env.pop(name, None)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        client(work)
        subprocess.run(["lake", "update"], cwd=work, env=env, check=True)
        locked = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
        manifest = json.loads((work / "lake-manifest.json").read_text(encoding="utf-8"))
        pins = {p["name"]: p.get("rev") for p in manifest["packages"]}
        if any(pins.get(p["name"]) != p["rev"] for p in locked["packages"]):
            sys.exit("Downstream revisions differ from the WInfinity lockfile")
        subprocess.run(["lake", "build", "--wfail", "Client"], cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
