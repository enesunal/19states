"""Build the PDF, three source archives and checksums from the shipped files."""

import gzip
import hashlib
from io import BytesIO
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / "dist"
NAME = "19-State-Rotation-Theorem"
EPOCH = 1797897600  # 22 December 2026, 00:00 UTC (preprint version 1.0.0)
TEX = ("main.tex", "example.tex", "polygon.tex", "twist.tex",
       "joins.tex", "witnesses.tex", "packing.tex")
PROJECT = ("Rotation.lean", "Verify.lean", "lakefile.toml", "lake-manifest.json",
           "lean-toolchain", "LICENSE")


def package(dest, kind, files):
    """Keep paths, ordering and timestamps independent of the build machine."""
    path = dest / f"{NAME}-{kind}.tar.gz"
    with path.open("wb") as out, gzip.GzipFile(fileobj=out, filename="", mode="wb",
                                              mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode="w") as archive:
            for name, data in sorted(files.items()):
                entry = tarfile.TarInfo(name)
                entry.size = len(data)
                entry.mtime = EPOCH
                archive.addfile(entry, BytesIO(data))


def typeset(dest, paper):
    # Compile only the distributed inputs, without a local .aux or .bbl.
    with TemporaryDirectory() as tmp:
        for name, data in paper.items():
            (Path(tmp) / name).write_bytes(data)
        env = dict(os.environ, SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE="1",
                   TZ="UTC")
        for _ in range(3):
            subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                            "-interaction=nonstopmode", "main.tex"],
                           cwd=tmp, env=env, check=True)
        shutil.copyfile(Path(tmp) / "main.pdf", dest / f"{NAME}.pdf")


def main():
    proof = {name: (ROOT / name).read_bytes() for name in PROJECT}
    proof.update({path.relative_to(ROOT).as_posix(): path.read_bytes()
                  for path in (ROOT / "Rotation").rglob("*.lean")})
    paper = {name: (HERE / name).read_bytes() for name in TEX}
    checker = (HERE / "reproduce.py").read_bytes()
    license_text = (HERE / "LICENSE.txt").read_bytes()

    with TemporaryDirectory() as tmp:
        dest = Path(tmp)
        typeset(dest, paper)
        package(dest, "source", {
            **paper, "reproduce.py": checker, "LICENSE": proof["LICENSE"],
            "LICENSE.txt": license_text,
        })
        package(dest, "Lean", {f"{NAME}/{key}": data for key, data in proof.items()})
        package(dest, "arXiv", {
            **paper,
            "anc/README.txt": (HERE / "ancillary.txt").read_bytes(),
            "anc/LICENSE.txt": license_text,
            "anc/reproduce.py": checker,
            **{f"anc/lean/{key}": data for key, data in proof.items()},
        })

        OUT.mkdir(exist_ok=True)
        checksums = []
        for path in sorted(dest.iterdir()):
            shutil.copyfile(path, OUT / path.name)
            checksums.append(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}\n")
        (OUT / "SHA256SUMS").write_text("".join(checksums), encoding="ascii", newline="\n")


if __name__ == "__main__":
    main()
