# Research contributions and limits

**OpenAI Codex** autonomously carried out the mathematical research and wrote both papers. **fly-ctrl** is the Project Organizer and Repository Maintainer. This role describes human decisions about the project and the distribution of its results. No mathematical authorship is attributed to the maintainer.

The name OpenAI Codex identifies the AI system used. It does not imply endorsement or review by its provider.

| Activity | Contribution |
|---|---|
| fly-ctrl | Set the research scope, selected the main manuscript and technical supplement, specified the release requirements, decided on attribution and licensing, and authorized publication on GitHub. |
| OpenAI Codex | Searched and compared the literature, developed the reductions and proofs, implemented the Lean library and executable checks, designed and ran the experiments and tests, wrote both manuscripts and prepared the release. |
| OpenAI Codex during review | Revisited the original questions and prior work, reviewed the proofs and their formal statements, rebuilt the project from source, checked dependencies and tested reproducibility. |
| Lean and other tools | Lean checks formal terms against the specified definitions. Small enumerators, numerical comparisons and checked SAT derivations test finite examples. |

No independent human derivation, external proof verification or peer review is claimed. No precise backend identifier is asserted beyond the system name. The Git commit identifies the publisher of the repository snapshot. For citations, use the [title and version](CITATION.md).

## What a reader should verify

1. Check that the two-visit, empty-cache, service and placement conventions match the intended question. The older questions concern aggregate capacity. The address requirement is an additional result.
2. Inspect the [definitions and theorem interfaces](PROOF-MAP.md). The formal proofs are relative to the stated single-tape machine model. Their relation to other conventions, rational rescaling, the ETH implications and parts of the later complexity analysis are mathematical arguments in the papers.
3. Check the [build assumptions](REPRODUCE.md). Toolchain integrity, upstream libraries, the Lean kernel and the execution environment remain trusted. The formal proof does not verify the Python implementation.
4. Compare the result with the original questions and relevant prior work in §1 of the [main paper](paper/two-sizes-suffice.pdf). Public searches can miss work. No claim of priority, exclusivity or endorsement by the question authors is made.
