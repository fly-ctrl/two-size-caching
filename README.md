# Two Sizes Suffice for Hard Offline Caching

**Research preprint · [v1.0.0](https://github.com/fly-ctrl/two-size-caching/releases/tag/v1.0.0)**  |  [Main paper](paper/two-sizes-suffice.pdf)  |  [Technical supplement](paper/single-tape-supplement.pdf)  |  [中文导读](README.zh-CN.md)

How hard is it to choose which objects to keep when the entire request sequence is known? Even two fixed sizes suffice for strong NP-completeness. This holds when each object is requested exactly twice and its fee depends only on its size.

**Research contributions.** OpenAI Codex autonomously searched the literature, designed the reduction, developed the proofs, wrote the Lean formalization and software, ran the experiments, and wrote and reviewed both papers. **fly-ctrl** (Project Organizer and Repository Maintainer) set the scope, selected the material and approved publication. No independent human proof check or peer review is claimed. See [contributions and limits](DISCLOSURE.md).

## What the theorem says

Fix integers $0<a<b$ and positive rational fees $A,B$. Both sizes occur. The capacity $C\ge b$ is part of the input. There are three decisions, each with two variants.

| Decision | Input and objective | Aggregate capacity | Permanent aligned addresses |
|---|---|---|---|
| Unsplittable flow on a path | Select whole intervals of profit at least $Z$ on a uniform-capacity path with distinct endpoints. | Strongly NP-complete | Strongly NP-complete |
| Optional loading | Start empty. A miss may bypass the cache. Is the bill within budget? | Strongly NP-complete | Strongly NP-complete |
| Forced loading | A miss must fit at service, even if immediately evicted. Is the bill within budget? | Strongly NP-complete | Strongly NP-complete |

An address is chosen by the solution. Its start must be a multiple of the object's size, it stays fixed on every use and simultaneous blocks cannot overlap. Under forced loading this includes both services of an object missed twice.

For fixed fees, a single reduction produces one request sequence and one capacity for both policies. The two visits to each object are its path endpoints. The cache budget is the all-miss bill minus $Z$. Satisfiable inputs have a solution even with permanent addresses. On unsatisfiable inputs, aggregate capacity alone prevents reaching the target. The two policies can give different answers on arbitrary sequences.

The special cases $a=1,b=2$ address the questions in [Bonsma, Schulz and Wiese, §7, p. 34](https://arxiv.org/pdf/1102.3643v2#page=34) and [Folwarczný and Sgall, Question 1.2, p. 3](https://iuuk.mff.cuni.cz/~sgall/ps/hardness_small_pages.pdf#page=3), including equal fees and size-proportional fees. We make no claim of priority. The results concern exact optimization.

## Start with four requests

With Python 3.10+ and its standard library, run these commands from the repository root.

~~~sh
python3 -B reproduce.py demo
python3 -B reproduce.py examples --out ../example-results
~~~

The first command checks the release files and exhausts [a two-object instance](examples/two-objects.json). With capacity two, sizes and fees 1 and 2, and requests `0 1 0 1`, optional loading costs **4** and forced loading costs **6**. A budget of 5 separates them. The second command also checks four 630-object instances, a change of prices and the small verifier itself. Use an empty output folder. See [how to read the examples](examples/README.md).

## Reading and verification

- [Main paper](paper/two-sizes-suffice.pdf) · [LaTeX](paper/capsule.tex). Sections 1–5 give the direct reduction, the shared optimal fractional vertex and a whole solution within one small-object fee. Sections 6–9 treat sharp losses, counts of distinct amounts, repricing and fixed capacity. Section 10 states the verification limits.
- [Technical supplement](paper/single-tape-supplement.pdf) · [LaTeX](paper/formal.tex). The supplement explains the single-tape machine model, encodings, membership on all strings, and four polynomial-time output procedures. It accompanies the main paper.
- [Proof map](PROOF-MAP.md) · [Lean root](lean/Twin.lean). The core result with integral fees covers all six languages with unary and binary fields. The formal proof uses the machine definitions in the supplement. Rational rescaling, ETH arguments, some running-time bounds and the oracle complexity classification are on paper.
- [Reproduction guide](REPRODUCE.md) · [File hashes](SHA256SUMS). After installing the pinned prerequisites, `python3 -B reproduce.py all --out ../verification` runs the examples, larger checks, SAT certificates, both typesettings and the complete Lean audit. Finite tests complement the proofs.

At **fixed** capacity the six variants separate. Five admit polynomial-time algorithms for each fixed capacity. Forced loading with permanent aligned addresses is strongly NP-complete for $C\ge\max(b,2a)$ and polynomial for $b\le C<2a$. An object missed twice can impose an address constraint long after its first service.

## Cite and reuse

[Cite the preprint by title and version](CITATION.md). The [v1.0.0 release](https://github.com/fly-ctrl/two-size-caching/releases/tag/v1.0.0) provides both PDFs, the complete project ZIP and checksums.

The papers, LaTeX, original figures and documentation use CC BY 4.0. The Lean, Python and other project code use MIT. The synthetic examples and project-generated verification data use CC0 1.0. These terms cover only rights that fly-ctrl can lawfully grant or waive. See the [license map and full terms](LICENSE.md) and [third-party exceptions](RIGHTS.md).
