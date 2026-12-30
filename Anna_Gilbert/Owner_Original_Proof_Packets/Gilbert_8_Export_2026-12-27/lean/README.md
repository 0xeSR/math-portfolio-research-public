# Lean source and reproduction guide

[Overview](../README.md) · [Module index](INDEX.md) · [Proof scope](../VERIFICATION.md) · [Printed signatures](logs/statements.txt) · [Audit](logs/Audit.txt)

The 165 proof modules and generated `Audit.lean` share one directory. The [example driver](examples/RunRepairs.lean) is separate. No compiled objects or local installation paths are required in the archive. This is a source distribution with a pinned dependency manifest.

## 1. Inspect the archived reports

From the **bundle root**, use Python 3.10 or newer. The following is an offline check of hashes, local links, stored proof reports and example output. Run the strict inventory check before creating any local files.

```sh
python3 -B checks/verify_export.py --strict
```

With local files such as `.lake` now present, omit `--strict`. All listed file hashes are still checked.

## 2. Prepare Lean and Mathlib

The [toolchain file](lean-toolchain) requests Lean 4.24.0. The [Lake configuration](lakefile.toml) pins Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The [manifest](lake-manifest.json) records all nine packages.

If an installed cache is available, set `LEAN_PACKAGES` to its `.lake/packages` directory and `LEAN_BIN` to the Lean 4.24.0 executable. Use absolute paths in those local environment variables. Otherwise, with Git and [elan](https://github.com/leanprover/elan) installed, use Lake from the bundle root. This step uses the network for missing dependencies.

```sh
cd lean
lake exe cache get
cd ..
python3 -B checks/dependencies.py
```

See the [Mathlib cache instructions](https://github.com/leanprover-community/mathlib4/blob/v4.24.0/README.md). Keep the shipped manifest. The recorded run used existing pinned dependencies, so a fresh download was not tested.

## 3. Rebuild without changing the reports

From the bundle root run the following command. It builds project modules in a temporary directory, regenerates the axiom audit output, executes the 312 examples, runs the second combined-source build, and compares types and results.

```sh
python3 -B checks/verify_export.py --lean --jobs 2
```

Use `--jobs 1` to reduce concurrent compilation. The working directory for relative environment paths is `lean/`. No Python graph or solver libraries are required for the Lean builds.

## Individual tools for a working copy

The commands below **rewrite** reports in that copy. Keep the extracted release unchanged if you want its SHA-256 checks to keep passing.

```sh
cd lean
python3 -B verify.py --jobs 2
python3 -B one_pass.py
python3 -B check_reports.py
```

- [verify.py](verify.py) defaults to a disposable build directory. Supply `--build-dir checked` to retain objects in an empty directory.
- [audit.py](audit.py) checks for omitted or unexpected named declarations and disallowed axioms. After intentionally adding or removing declarations, `python3 -B audit.py --generate` regenerates the import and reporting file before a new build.
- [one_pass.py](one_pass.py) re-elaborates the source with no project object imports. [check_reports.py](check_reports.py) compares both reports, including the exact sequence of selected types after whitespace normalization.
- [examples/check.py](examples/check.py) independently enumerates edge supports. To replay that comparison on the archived data, run `python3 -B examples/check.py < examples/repairs.txt` in this directory.

The original run produced [23 linter warnings](../VERIFICATION.md) in three modules. They remain visible in the included logs. The release uses the same Lean kernel and libraries in both builds.
