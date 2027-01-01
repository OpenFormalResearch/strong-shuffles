# Rebuilding the accompanying proofs

This is a source distribution. No compiled project module, account, secret, network access or remote runner is needed for the audit. External Lean binaries, a **prebuilt** Mathlib installation and the cached TeX resources are prerequisites. They are not bundled.

## Before running commands

Review the launcher and the code it invokes. Use a disposable, unprivileged working environment without credentials. The local build requires trusted executables, the pinned dependency tree and permission to create temporary files. The path to the package directory must not contain a colon. The commands below do not install dependencies or send results to any service.

The [snapshot inventory](SHA256SUMS) lists every shipped file other than itself. For a pristine snapshot use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. A matching digest detects changed bytes. It conveys no claim of authorship or priority.

## Local audit

Run from the repository root on a POSIX system with Python 3.9 or newer and support for file locks and symbolic links. The first command checks the locked inputs without invoking Lean. The second and third lines illustrate how to point at existing dependencies. Use absolute paths.

```sh
sh lean/verify.sh --check-inputs
export PROOF_PACKAGES="/absolute/path/to/.lake/packages"
export PROOF_LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
sh lean/verify.sh
```

The last command prints a new directory for the build. To name that directory yourself use `sh lean/verify.sh --output /absolute/path/to/new-audit`. It must not exist. Inspect `audit/endpoints.txt`, `audit/axioms.tsv`, `audit/replay.tsv` and `audit/modules.txt` there. The output can be removed after inspection. The distributed copies are under [lean/expected](lean/expected). The summary line is documented in [README.md](README.md).

## Locked environment

- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The reference host was macOS on Apple silicon, with Python 3.9.6. Other systems have not been certified.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [dependencies.json](lean/dependencies.json) lists the source repositories and revisions of all nine packages. The archive hashes there are historical metadata. The audit computes its own fingerprints of the main Lean sources. It does not re-download archives.
- To prepare dependencies on another machine, use a separate Lake project with the specified toolchain and a Git requirement on [Mathlib at the pinned commit](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Resolve its dependencies against the recorded revisions and build or obtain the official library cache before running this offline audit. The packages must be siblings named as in the lock file. Leave sources in place, with the compiled library files in each package's `.lake/build/lib/lean` layout. Missing Mathlib modules are rebuilt in a fresh overlay, using the installed sources. The reference overlay list is descriptive and can be empty on a fully built system. No existing package is edited.
- [foreign.py](lean/foreign.py) hashes each package's main Lean entry file, then the sorted Lean files under its matching namespace directory, using the relative path, a null byte and the binary SHA-256 of each source. The file hashes are sensitive to line endings. Fingerprints are in [source-tree.json](lean/source-tree.json).
- External object files and their correspondence with the source snapshots remain a trust assumption. For stronger assurance, rebuild the pinned dependencies separately from reviewed sources. This package tests a fresh project build on pre-existing external dependencies. It does not bootstrap the compiler or recheck the entire library.

## What is checked

The verifier checks the input hashes, computes the dependency closure of [roots.txt](lean/roots.txt), builds it in a new directory on a single worker, checks every project kernel declaration for axiom use and replays its body in a kernel initialized with external imports alone. It rejects unlisted local imports, added project axioms, unexpected axiom dependencies, duplicate names and skipped or mismatched declarations. The permitted external axioms are `propext`, `Classical.choice` and `Quot.sound`. The reference includes the module order, the raw inventory, the replay report, and the text of the selected definitions, signatures and their axiom dependencies. Changes to the input, module list or compared output cause failure. A successful replay checks the formal statements. Human readers still need to compare the statements with the mathematics and assess attribution.

## Paper

The document has a single top-level file, [paper/main.tex](paper/main.tex), with an inline bibliography. On a machine with Tectonic 0.17.0 and the necessary bundle files already cached, use the following command.

```sh
sh build-paper.sh
```

The script uses an empty directory, disables network downloads and rejects unresolved citations, missing glyphs and overfull boxes. A stable date is passed to the engine. TeX fonts and caches are external. Printed page breaks or PDF bytes can depend on them. The typesetting check is separate from the mathematical audit. Inspect the generated pages as well as the log. Server-side arXiv compilation and a second platform have not been tested.
