"""Build the two linked REVTeX PDFs in a clean directory."""
import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
DOCUMENTS = (("paper", "main"), ("supplement", "supplement"))


def run(directory, *command):
    result = subprocess.run(command, cwd=directory, capture_output=True)
    if result.returncode:
        message = (result.stdout + result.stderr).decode(errors="replace")
        raise SystemExit(f"{' '.join(command)} failed in {directory.name}\n{message[-4000:]}")


def build(output):
    with tempfile.TemporaryDirectory() as temporary:
        stage = Path(temporary)
        for folder, _ in DOCUMENTS:
            source, target = PACKAGE / folder, stage / folder
            target.mkdir()
            for pattern in ("*.tex", "*.bib"):
                for file in source.glob(pattern):
                    shutil.copy2(file, target / file.name)
            shutil.copytree(source / "figures", target / "figures")

        def typeset():
            for folder, name in DOCUMENTS:
                run(stage / folder, "pdflatex", "-interaction=nonstopmode",
                    "-file-line-error", "-halt-on-error", name + ".tex")

        typeset()
        for folder, name in DOCUMENTS:
            run(stage / folder, "bibtex", name)
        for _ in range(3):
            typeset()
        for folder, name in DOCUMENTS:
            log = (stage / folder / (name + ".log")).read_text(errors="replace")
            if "undefined references" in log or "undefined citations" in log:
                raise SystemExit(f"Unresolved cross-references in {name}.tex")
        for folder, name in DOCUMENTS:
            target = output / folder / (name + ".pdf")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(stage / folder / target.name, target)
            print(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PACKAGE / "code" / "output",
                        help="parent of the two linked output directories")
    build(parser.parse_args().output)
