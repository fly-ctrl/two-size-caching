# How to cite v1.0.0

Cite the mathematical result by title and version. For the machine model or formal verification, cite the technical supplement as well.

> *Two Sizes Suffice for Hard Offline Caching*. Research preprint, v1.0.0, 29 December 2026. fly-ctrl (Project Organizer and Repository Maintainer). [GitHub release](https://github.com/fly-ctrl/two-size-caching/releases/tag/v1.0.0). [Main PDF](https://github.com/fly-ctrl/two-size-caching/releases/download/v1.0.0/two-sizes-suffice.pdf).

> *From a Single Tape to Two-Size Caching in Lean*. Technical supplement to *Two Sizes Suffice for Hard Offline Caching*, v1.0.0, 29 December 2026. fly-ctrl (Project Organizer and Repository Maintainer). [Supplement PDF](https://github.com/fly-ctrl/two-size-caching/releases/download/v1.0.0/single-tape-supplement.pdf).

OpenAI Codex autonomously conducted the research, developed the proofs and software, ran the experiments and wrote the papers. The citations distinguish repository stewardship from scholarly authorship. The BibTeX entries intentionally omit the author field. See [contributions](DISCLOSURE.md) and [attribution and reuse](LICENSE.md).

~~~bibtex
@misc{TwoSizesCaching2026,
  title = {Two Sizes Suffice for Hard Offline Caching},
  year = {2026},
  month = dec,
  howpublished = {GitHub, v1.0.0},
  url = {https://github.com/fly-ctrl/two-size-caching/releases/tag/v1.0.0},
  note = {Research preprint. Autonomous research and writing by {OpenAI Codex}. {fly-ctrl} (Project Organizer and Repository Maintainer)}
}

@misc{TwoSizesCachingLean2026,
  title = {From a Single Tape to Two-Size Caching in {Lean}},
  year = {2026},
  month = dec,
  howpublished = {GitHub, v1.0.0},
  url = {https://github.com/fly-ctrl/two-size-caching/releases/download/v1.0.0/single-tape-supplement.pdf},
  note = {Technical supplement to {Two Sizes Suffice for Hard Offline Caching}. Autonomous research and writing by {OpenAI Codex}. {fly-ctrl} (Project Organizer and Repository Maintainer)}
}
~~~

For a specific computation, include the full Git commit or the SHA-256 of the named release ZIP, the [verification command](REPRODUCE.md) and the toolchain versions. The release asset named `SHA256SUMS` lists four downloads. The file of the same name inside the ZIP covers the individual project files.
