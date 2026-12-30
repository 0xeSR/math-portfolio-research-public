"""Recreate the release ZIP and detached SHA-256 from the exact archived file set."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import stat
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from verify_export import ROOT, MANIFEST, integrity, links, reports

NAME = "Gilbert_8_Export_2026-12-27"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new or empty destination outside the bundle")
    args = parser.parse_args()
    dst = args.output.resolve()
    if dst.is_relative_to(ROOT):
        raise SystemExit("Choose an output directory outside the release.")
    dst.mkdir(exist_ok=True, parents=True)
    path = dst / (NAME + ".zip")
    checksum = dst / (NAME + ".zip.sha256")
    if path.exists() or checksum.exists():
        raise SystemExit("Output already exists. Choose a fresh directory.")
    files = integrity(False)
    links(files | {MANIFEST.name})
    reports()
    with ZipFile(path, "x", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for name in sorted(files | {MANIFEST.name}):
            info = ZipInfo(NAME + "/" + name, date_time=(2026, 12, 27, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (stat.S_IFREG | 0o644) << 16
            z.writestr(info, (ROOT / name).read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(path) as z:
        if z.testzip() is not None or len(z.namelist()) != len(files) + 1:
            raise SystemExit("ZIP CRC or inventory mismatch")
    digest = sha256(path.read_bytes()).hexdigest()
    checksum.write_text(digest + "  " + path.name + "\n", encoding="ascii")
    print(digest, path.name)


if __name__ == "__main__":
    main()
