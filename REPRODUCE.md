# Reproducing v1.0.0

Run the commands from the root of a **clean copy**. Keep results outside it. No Python packages are required. The shortest check takes just Python 3.10 or newer with assertions enabled.

~~~sh
python3 -B reproduce.py
~~~

The expected path profit is 2, the optional bill is 4 and the forced bill is 6 in both placement modes. The program terminates with `"result": "PASS"` or a nonzero exit code. [Read the example](examples/README.md).

## Check the release files

For the named distribution asset, put the ZIP and its checksum together and check before extraction. Use `sha256sum` in place of `shasum -a 256` on systems with GNU coreutils.

~~~sh
shasum -a 256 -c two-size-caching-v1.0.0.zip.sha256
unzip two-size-caching-v1.0.0.zip
cd two-size-caching
shasum -a 256 -c SHA256SUMS
python3 -B reproduce.py integrity
~~~

The internal manifest lists every distributed file except itself. Compare the outer digest with a trusted release record. A checksum alone cannot authenticate its publisher. GitHub's automatically generated source archives have different packaging from the named asset.

Each mode checks the internal hashes before and after running. Unlisted files are rejected except for Git metadata, `lean/.lake`, Python bytecode caches and `.DS_Store`. Use a new or empty `--out` directory outside the source tree for each run. Without it the detailed results are temporary. Keep UTF-8 file contents and LF line endings.

## Choose a check

| Mode after `python3 -B reproduce.py` | Work performed | Additional requirements |
|---|---|---|
| `integrity` | File list and SHA-256 | None |
| `demo` (default) | Two objects, six optima and two encodings | None |
| `examples` | Demo, four 630-job examples, repricing, regeneration, 254,996 small decisions and corruption tests | None |
| `tests` | Seven full finite suites covering the main construction and Sections 6–9 | None |
| `sat` | Two full SAT suites, including local checks of the negative certificates | CaDiCaL 2.1.2 |
| `papers` | Build both PDFs and compare their bytes | Matching pdfLaTeX distribution and fonts |
| `lean` | Recompile, replay, analyze axioms, print interfaces, run eight cross-checks | Lean 4.33.1, Git and pinned upstream libraries |
| `all` | All standard checks in 15 steps plus integrity | All of the above |

~~~sh
python3 -B reproduce.py examples --out ../examples-check
python3 -B reproduce.py tests --out ../finite-check
python3 -B reproduce.py sat --out ../sat-check
python3 -B reproduce.py papers --out ../paper-check
python3 -B reproduce.py lean --out ../lean-check
~~~

The default Lean audit uses one worker. Use `--jobs 2` or `--jobs 4` if memory permits. Each Lean process uses two threads. In `all` mode with multiple workers, the finite checks and typesetting run sequentially alongside Lean. Expect the complete run to take much longer than the examples. Reserve several GB of free space for upstream libraries and temporary files.

## Prepare the tools

### Lean

Use [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1), including `leanchecker`. The audit checks the version and toolchain commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. [The manifest](lean/lake-manifest.json) pins nine Git checkouts, including [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Keep these revisions fixed.

If using Elan and Lake, a one-time [networked setup](https://leanprover-community.github.io/install/project.html) with the toolchain installed is

~~~sh
(cd lean && lake exe cache get)
~~~

Alternatively, supply the directory containing the nine existing checkouts and their built libraries with `--packages`. It should contain `mathlib/.git` and `mathlib/.lake/build/lib/lean/Mathlib`. The auditor reads dependency revisions and uses the upstream libraries. It does not fetch packages or reuse project objects. Ensure the toolchain is installed locally before working offline. Use trusted, clean checkouts and caches. A Git revision check does not attest to local changes or the origin of compiled dependencies.

### Typesetting

The reference uses pdfTeX 3.141592653-2.6-1.40.29 (TeX Live 2026), the LaTeX article class, T1 encoding, Latin Modern, AMS fonts, `geometry`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `graphicx`, `xcolor`, `hyperref` and `bookmark`. Both figures and references are in the TeX sources. No separate bibliography processor, shell escape or image converter is needed.

[The builder](paper/build.py) collects the input files for each document and runs pdfLaTeX three times in an isolated directory using a fixed date and a source-derived trailer ID. It checks for warnings and compares the last two runs. Different TeX formats, packages or fonts may change bytes even with the same engine. To build on another installation, use

~~~sh
python3 -B paper/build.py --no-match --out ../local-typesetting
~~~

This skips the two reference hash comparisons only. The output reports `matched_reference: false`. A successful local build with that option does not establish byte identity. Add `--only capsule` or `--only formal` for one document.

### SAT certificates

Make [CaDiCaL 2.1.2](https://github.com/arminbiere/cadical/tree/rel-2.1.2) available as `cadical`. Check `cadical --version`. Each solver call has a 1,800-second timeout in the wrapper. [The proof reader](verify/proofcount.py) checks positive LRAT hints and the derivation of the empty clause on negative instances. For positive instances the programs check the selections. SAT runs are separate from the Lean proofs.

## Run the entire acceptance procedure

With the prerequisites in place, choose one command. On systems using an external dependency directory, set `PACKAGES` to that directory first.

~~~sh
python3 -B reproduce.py all --jobs 4 --out ../verification
~~~

~~~sh
python3 -B reproduce.py all --jobs 4 --packages "$PACKAGES" --out ../external-verification
~~~

Read `summary.json` for the file digest, statuses, timings and output digests. `pdf/` contains the rebuilt papers. `lean/` contains the declaration table (`axioms.tsv`), theorem statements (`signatures.txt`), replay record (`kernel.txt`) and detailed counts (`audit.json`). Platform labels and timings can differ across hosts.

### What the Lean audit checks

[The auditor](lean/audit.py) builds all 698 reachable project modules with warnings treated as errors, including the import-only root. It runs a fresh-environment replay and one separate replay per non-root module (697). It checks 468 named theorems and analyzes all 12,280 project declarations, including generated declarations. Of these, 8,493 have Lean declaration kind `theorem`. The auditor compares Lean's collected axioms with reverse reachability through the 24,710-constant dependency closure. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The eight comparisons test the executable interfaces against separately implemented Python checks.

| Comparison | Selected coverage |
|---|---|
| `capsulecross` | 121 words and 139,343 LP coordinates |
| `amountcross` | 735 arithmetic cases and 11 constructions with 102,587 jobs |
| `tallycross` | 960 fee pairs and 20,400 table cells |
| `bitcross` | 1,213 small machine runs, raw decoding and graph files |
| `relaycross` | Four outputs on ten inputs, two tuples of literal unary bit strings, and 8,186 proposed certificates |
| `rayscross` | 18 price-region instances and 413,576 visits |
| `binarycross` | 40 files with 3,634,052 bits and 3,255 parser or saturation tests |
| `collarcross` | 34 graph outputs and 300 low-capacity words |

After an ordinary Lake build, these optional commands exercise the file writers on signed triples. The outputs can be large.

~~~sh
(cd lean && lake build Twin)
(cd lean && lake env lean --run RelayPrint.lean 1,2,1,1,0,1,0,0,0,1,1,1) > ../unary-fields.txt
(cd lean && lake env lean --run BinaryPrint.lean 1,2,1,2,1,0,0,0,1,1,1) > ../binary-strings.txt
~~~

The unary example supplies sizes, fees, mode 0 for field lists, variable count and literal triples. A literal is twice the zero-based variable index plus a negation bit. The binary writer omits the mode. Each emits path, cache, fractional and whole-plan outputs. The machine compiler's full transition table is not materialized.

### Individual finite tests

Each suite can be run with `python3 -B verify/NAME_test.py --full`, replacing `NAME` by `capsule`, `capsigma`, `amount`, `tally`, `rays`, `pareto` or `collar`. The optional `python3 -B verify/pareto_test.py --large` adds two slower signed cases at sizes 3 and 5 beyond the standard §8 suite. Finite cases provide regression checks only. See the [proof map](PROOF-MAP.md) for the universal claims and their limits.
