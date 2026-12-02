"""Restore the large input certificates from the published v1.0 archive."""
import argparse
import hashlib
import os
import shutil
import tempfile
from pathlib import Path
from zipfile import ZipFile

RELEASE_SHA256 = "8656cdd1e7010d3c766667baa52b409e7fae71bcfb823ea8b6b3f80481f1a295"
INPUTS = (
    "bruhat_matrix_flow_certificates.json.gz",
    "bruhat_matrix_sparse_certificates.jsonl.gz",
    "bruhat_witness_certificate.json.gz",
    "exact_ppt_L12_j0_t1over5.json.gz",
    "exact_ppt_L12_j1_t1over5.json.gz",
    "ppt_L12_integer_congruences_2026-11-05.npz",
)


def restore(archive, results):
    with archive.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != RELEASE_SHA256:
            raise SystemExit("Archive does not match the published v1.0 SHA-256.")
        source.seek(0)
        with ZipFile(source) as bundle:
            hashes = {}
            for line in bundle.read("SHA256SUMS").decode().splitlines():
                if line.strip():
                    digest, member = line.split("  ", 1)
                    hashes[member] = digest
            results.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=results) as temporary:
                stage = Path(temporary)
                for name in INPUTS:
                    member = "results/" + name
                    target = results / name
                    if target.exists():
                        with target.open("rb") as existing:
                            if hashlib.file_digest(existing, "sha256").hexdigest() != hashes[member]:
                                raise SystemExit(f"Existing file differs from the release: {target}")
                        continue
                    with bundle.open(member) as data, (stage / name).open("w+b") as copy:
                        shutil.copyfileobj(data, copy)
                        copy.seek(0)
                        if hashlib.file_digest(copy, "sha256").hexdigest() != hashes[member]:
                            raise SystemExit(f"Certificate checksum mismatch: {member}")
                for item in stage.iterdir():
                    os.replace(item, results / item.name)
    print(f"Verified {len(INPUTS)} input files in {results}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="path to v1.0 reproducibility.zip")
    restore(parser.parse_args().archive, Path(__file__).resolve().parent / "results")
