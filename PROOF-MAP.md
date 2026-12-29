# A reader's guide to the Lean proof

[Main paper](paper/two-sizes-suffice.pdf) · [Technical supplement](paper/single-tape-supplement.pdf) · [Build and audit](REPRODUCE.md)

Start at [`Binary.unary_binary`](lean/Twin/BinaryFinal.lean) and unfold [`Pledge.six`](lean/Twin/PledgeFinal.lean) and [`Binary.six`](lean/Twin/BinaryFinal.lean). Each name below omits the common prefix `Twin.`. Links lead to the defining Lean source. The top-level [import file](lean/Twin.lean) introduces no declarations.

The parameters are in [`Spec`](lean/Twin/Basic.lean). They are positive integers with $a<b$. Fees need not be ordered. Both sizes must occur and capacity is at least $b$ in [`Poly.File.full`](lean/Twin/PolyFile.lean). A path file gives the left and right endpoints. A cache file instead gives the requests. The second field denotes required profit on a path and allowed cost in a cache. Fees are fixed parameters of the language.

## Check the model before the proof

| Mathematical object | Lean entry points | What to inspect |
|---|---|---|
| Selected intervals | [`Line.Word`](lean/Twin/Line.lean), [`Line.PathYes`](lean/Twin/Line.lean) | The events have distinct ranks. Jobs are kept whole, and occupy the gaps from opening up to but excluding closing. |
| Two visits and miss costs | [`Input.Twice`](lean/Twin/Cache.lean), [`Input.Run`](lean/Twin/Cache.lean), [`Input.usage`](lean/Twin/Cache.lean), [`Input.cost`](lean/Twin/Cache.lean) | Start empty. A charge depends on the inventory immediately before the request. Only the current object can enter. Forced service checks the union of the next inventory with the current object. |
| Aligned addresses | [`Line.Fixed`](lean/Twin/CellHistory.lean), [`Input.needs`](lean/Twin/CellHistory.lean), [`Input.Places`](lean/Twin/CellHistory.lean), [`Input.Static`](lean/Twin/CellHistory.lean) | Alignment, containment and disjointness use a single address function, including transient loads. A different solution can choose a different function. |
| Fractional point | [`Line.LP`](lean/Twin/Linear.lean), [`Line.forcedLP`](lean/Twin/ForcedLP.lean), [`Line.Vertex`](lean/Twin/Linear.lean), [`Line.opt`](lean/Twin/Linear.lean) | The coordinates are occupied **space**. A full object has coordinate equal to its size. The midpoint test and the two optimality claims concern aggregate LPs only. |
| Canonical files | [`Poly.language`](lean/Twin/PolyFile.lean), [`Relay.placed`](lean/Twin/RelaySame.lean), [`Pledge.fixedPath`](lean/Twin/PledgePath.lean) | Check the unary round trip, exact field counts, domains and semantic predicates. The reduction certificates are extra outputs, never required as part of the decision input. |
| Binary languages | [`Binary.target`](lean/Twin/BinaryChoice.lean), [`Binary.standard`](lean/Twin/BinaryLanguage.lean), [`Binary.all_strings`](lean/Twin/BinaryLanguage.lean) | `none` selects a path. `some false` and `some true` select optional and forced service. A separate Boolean selects the address rule. Membership handles malformed inputs and very large field values. |

## The direct proof in the main paper

| Section | Lean entry points | Result |
|---|---|---|
| Sections 2–3 | [`Capsule.CNF.original`](lean/Twin/CapsuleOpen.lean), [`Capsule.Mix.conflict`](lean/Twin/CapsuleConflict.lean), [`Capsule.filter_drop`](lean/Twin/CapsuleDrop.lean), [`Capsule.select`](lean/Twin/CapsuleSelect.lean), [`Capsule.sound`](lean/Twin/CapsuleSound.lean) | Signed clauses become homogeneous clauses. A residue obstruction and the filters force a true literal if the full area is attained. |
| §4 | [`Capsule.create`](lean/Twin/CapsuleWrite.lean), [`Capsule.Board.places`](lean/Twin/CapsuleLoan.lean), [`Capsule.shape`](lean/Twin/CapsuleCount.lean), [`Capsule.area`](lean/Twin/CapsuleCount.lean) | Whole plans with aligned addresses, actual services, the job count and the area identity. |
| Sections 4–5 | [`Capsule.CNF.promise`](lean/Twin/CapsuleNear.lean), [`Mist.both`](lean/Twin/MistPath.lean), [`Mist.proved`](lean/Twin/MistComplete.lean) | Equivalence for the aggregate path and both cache policies, with and without permanent cache addresses. The basic construction supplies a whole plan losing one small fee and a shared optimal vertex. |
| Theorem 1.1 | [`Pledge.rooms_iff`](lean/Twin/PledgePath.lean), [`Pledge.all_six`](lean/Twin/PledgeFinal.lean), [`Binary.unary_binary`](lean/Twin/BinaryFinal.lean) | The aligned path equivalence is a separate step. The final results include machine-level membership and hardness, with both encodings. |

The direct reduction uses one capacity and one request sequence for the two policies at any fixed specification. The graph proof in §3 of the supplement has a different forced-service construction and proves only the three aggregate unary languages through [`Poly.Counter.full`](lean/Twin/PolyCTimeClass.lean).

## From a machine to four outputs

1. [`Poly.TM.NP`](lean/Twin/PolyMachine.lean) uses a polynomial horizon and permits idle steps. [`Poly.Counter.strict`](lean/Twin/PolyCTimeClass.lean) identifies this with an accepting path of length at most $(n+2)^d$. [`Poly.Counter.Computes`](lean/Twin/PolyCTransduce.lean) requires deterministic termination with no applicable rule, head zero and the exact final tape. See [`Poly.Counter.NPComplete`](lean/Twin/PolyCTransduce.lean) for the reduction quantifiers.
2. [`Poly.TM.local_np`](lean/Twin/PolyHard.lean) and [`Relay.from_check`](lean/Twin/RelayProof.lean) link the source computation to signed triples. The target checkers also work on inputs that the reduction never prints.
3. [`Relay.synced`](lean/Twin/RelayBundleIO.lean) fixes the relation between the path and cache files. [`Relay.certified`](lean/Twin/RelayBundleIO.lean) interprets the LP output in job order. [`Relay.Response`](lean/Twin/RelayResult.lean) relates the decisions to the same source proposition. [`Pledge.realized`](lean/Twin/PledgeDecoded.lean) decodes twice the address plus a selection bit per job, and checks the exact loss and both loading policies.
4. [`Pledge.four`](lean/Twin/PledgeFinal.lean) and [`Binary.four`](lean/Twin/BinaryFinal.lean) supply four deterministic polynomial-time functions for each source language and specification. They are fixed **before** the input is quantified. The word, capacity, budget and witnesses must agree within each output tuple. The two encodings have separate existential statements.
5. [`Binary.Certificates`](lean/Twin/BinaryResponse.lean), [`Binary.criterion`](lean/Twin/BinaryResponse.lean) and [`Binary.tail_iff`](lean/Twin/BinaryFold.lean) connect well-formed bit strings, decoded decisions and the tail-recursive parser. The examples compare executable file writers. They do not materialize a full machine transition table from the compiler.

## Scope of the later results

| Section | Lean entry points | Boundary |
|---|---|---|
| §6 | [`Gap.coin_iff`](lean/Twin/CoinBounds.lean), [`Gap.smallest_eq`](lean/Twin/Smallest.lean), [`Seam.Kit.full`](lean/Twin/SeamComplete.lean), [`Seam.sharp`](lean/Twin/SeamComplete.lean) | The least positive loss compares whole solutions with **a whole optimum of the LP**. The modified construction attains the sharp alternative. |
| §7 | [`Amount.verified`](lean/Twin/AmountComplete.lean), [`Tally.census`](lean/Twin/TallyComplete.lean), [`Tally.fixed`](lean/Twin/TallyComplete.lean), [`Tally.correct`](lean/Twin/TallyCompute.lean) | Sets of attainable amounts and counts for one formula and equal-shape lists, calibration and bit recovery. Padding arbitrary lists and the oracle complexity classification are on paper. |
| §8 | [`Rays.Axis.repriced`](lean/Twin/RaysShared.lean), [`Rays.Border.minimal`](lean/Twin/RaysMinimal.lean), [`Rays.confirmed`](lean/Twin/RaysFinal.lean) | Price regions and simultaneous thresholds for coprime sizes and positive integer fees. Normalization to general sizes and rational fees is explained in the paper. |
| §9 | [`Collar.graph`](lean/Twin/CollarGraph.lean), [`Collar.Print.uniform`](lean/Twin/CollarOutput.lean), [`Collar.Small.optimal`](lean/Twin/CollarBest.lean), [`Collar.boundary`](lean/Twin/CollarBoundary.lean) | The fixed-capacity boundary for forced aligned caching in both encodings. The algorithms for the other five models are paper arguments. |

The library uses its own machine definitions. Their relation to common textbook models is discussed in §8 of the supplement. The Lean claims do not include ETH or sparsification, the running times of the refinements in Sections 6–8, or a formalization of the entire prose. See the [disclosure](DISCLOSURE.md) for review limits.
