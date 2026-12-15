# Module map

[Home](../README.md) · [Architecture](ARCHITECTURE.md) ·
[Reading guide](READING_GUIDE.md) · [Verification](VERIFY.md)

To inspect the decision theorem, open [`correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145-L151).
For the proof in nine steps, follow the [theorem route](READING_GUIDE.md#7-a-short-theorem-route).
For other entry points, compare the [input interfaces](ARCHITECTURE.md#choosing-an-entry-point).

The [library entry](../Lean/ATLWeakGames.lean) imports all 120 modules below.
The [inspection entry](../Lean/Verification/Results.lean) is separate. Each
table lists direct imports. The six groups organize the mathematics.

| Area | Modules |
| --- | --- |
| [Semantics, ranks and acceptance](#semantics-ranks-and-acceptance) | 12 |
| [Reference indexed construction](#reference-indexed-construction) | 26 |
| [Attractors and solving](#attractors-and-solving) | 35 |
| [Earlier input interfaces](#earlier-input-interfaces) | 4 |
| [Explicit model representation](#explicit-model-representation) | 20 |
| [Concrete construction and final composition](#concrete-construction-and-final-composition) | 23 |

Import names outside `ATLWeakGames` belong to the bundled compiler library, Lean or mathlib.

## Semantics, ranks and acceptance

From [`ProgramRank.support_atom_label_descent`](../Lean/ATLWeakGames/ProgramRank.lean#L85) to [`OriginWeakGame.origin_objective_iff_weak`](../Lean/ATLWeakGames/OriginWeakGame.lean#L54). [All areas](#module-map)

| Module | Direct imports | Role |
| --- | --- | --- |
| [`ATLWeakGames.Sequences`](../Lean/ATLWeakGames/Sequences.lean) | `Lean.Elab.Tactic.Omega` | Bounded monotone stabilization and bounded-past recurrence |
| [`ATLWeakGames.Colouring`](../Lean/ATLWeakGames/Colouring.lean) | `ATLWeakGames.Sequences` | Origin tags, priorities, generic playwise recolouring |
| [`ATLWeakGames.CompilerRank`](../Lean/ATLWeakGames/CompilerRank.lean) | `ATLCompilation` | Actual formula compiler rank/descent |
| [`ATLWeakGames.CompilerColouring`](../Lean/ATLWeakGames/CompilerColouring.lean) | `ATLWeakGames.CompilerRank`, `ATLWeakGames.Colouring` | Formula/candidate-index priority specialization |
| [`ATLWeakGames.ProgramRank`](../Lean/ATLWeakGames/ProgramRank.lean) | `ATLWeakGames.CompilerColouring`, `ACGExecutableTransition`, `Lean.Elab.Tactic.Omega` | Occurrence-Program supports, rank and proved compiled cap |
| [`ATLWeakGames.OriginArena`](../Lean/ATLWeakGames/OriginArena.lean) | `ATLWeakGames.ProgramRank`, `ACGFiniteMoves`, `ACGFiniteArena`, `Lean.Elab.Tactic.Omega` | Concrete vertices/validity/edges, totality, bounded rounds and local erasure/lifting |
| [`ATLWeakGames.OriginGame`](../Lean/ATLWeakGames/OriginGame.lean) | `ATLWeakGames.OriginArena` | Origin/shared Büchi games and global Accept winning-region equivalence |
| [`ATLWeakGames.OriginWeakGame`](../Lean/ATLWeakGames/OriginWeakGame.lean) | `ATLWeakGames.OriginGame` | Same-arena weak objective, priority stabilization, both-player strategy and region equivalences, compiled shared-game composition |
| [`ATLWeakGames.SharedIndexedGame`](../Lean/ATLWeakGames/SharedIndexedGame.lean) | `ATLWeakGames.OriginGame`, `ACGFiniteInitialIndex` | Closed-list indexing, explicit Accept strategy transport, shared/indexed and semantic acceptance bridges |
| [`ATLWeakGames.WeakAcceptance`](../Lean/ATLWeakGames/WeakAcceptance.lean) | `ATLWeakGames.SharedIndexedGame`, `ATLWeakGames.OriginWeakGame` | Initial origin vertex and composition to ACG acceptance, coded input meaning and ATL satisfaction |
| [`ATLWeakGames.OriginEnumeration`](../Lean/ATLWeakGames/OriginEnumeration.lean) | `ATLWeakGames.OriginGame`, `ACGFiniteUsedAtoms` | Support-local vertex and successor lists, exact coverage, finite valid subtype and edge correspondence |
| [`ATLWeakGames.OriginSize`](../Lean/ATLWeakGames/OriginSize.lean) | `ATLWeakGames.OriginEnumeration`, `ACGFiniteEnumerationSize`, `ACGFiniteMoveVolume` | Local block accounting and linear vertex/edge output-volume bounds |

## Reference indexed construction

Start at [`ConstructedWeakGame.initial_win_iff_accepts`](../Lean/ATLWeakGames/ConstructedWeakGame.lean#L138) to see what the indexed construction must preserve. [All areas](#module-map)

| Module | Direct imports | Role |
| --- | --- | --- |
| [`ATLWeakGames.IndexedProgram`](../Lean/ATLWeakGames/IndexedProgram.lean) | `ATLExecutable`, `Init.Data.Array.Lemmas`, `Lean.Elab.Tactic.Omega` | Counted node-array preparation and exact lookup/node/schema/acceptance correspondence |
| [`ATLWeakGames.IndexedSupports`](../Lean/ATLWeakGames/IndexedSupports.lean) | `ATLWeakGames.IndexedProgram`, `ACGFiniteProgramSupportCost` | Real support preparation from array reads and prepare-once batch counters with explicit primitive prices |
| [`ATLWeakGames.PreparedOrigin`](../Lean/ATLWeakGames/PreparedOrigin.lean) | `ATLWeakGames.IndexedSupports`, `ATLWeakGames.OriginSize`, `ACGFiniteAtomPreparationCost` | Actual prepared vertex enumeration, weighted counter bounds and exact vertex/successor correspondence |
| [`ATLWeakGames.OriginOccurrenceIndex`](../Lean/ATLWeakGames/OriginOccurrenceIndex.lean) | `ATLWeakGames.PreparedOrigin` | Counted consecutive occurrence addresses, erasure/position laws and composed linear construction counter |
| [`ATLWeakGames.LocalUnique`](../Lean/ATLWeakGames/LocalUnique.lean) | `ATLWeakGames.PreparedOrigin` | Counted local deduplication, membership/nodup/length laws and quadratic local bound |
| [`ATLWeakGames.OriginCanonical`](../Lean/ATLWeakGames/OriginCanonical.lean) | `ATLWeakGames.LocalUnique` | Duplicate-free origin enumeration with exact valid-vertex and semantic-edge coverage |
| [`ATLWeakGames.CanonicalConstruction`](../Lean/ATLWeakGames/CanonicalConstruction.lean) | `ATLWeakGames.OriginCanonical`, `ATLWeakGames.OriginOccurrenceIndex` | Actual prepared canonical construction with local deduplication charged |
| [`ATLWeakGames.CanonicalIndex`](../Lean/ATLWeakGames/CanonicalIndex.lean) | `ATLWeakGames.CanonicalConstruction` | Unique destination specifications, composed numbering counter and arithmetic directory keys |
| [`ATLWeakGames.PositionDirectory`](../Lean/ATLWeakGames/PositionDirectory.lean) | `ATLWeakGames.CanonicalIndex`, `Init.Data.Array.Lemmas` | Counted array initialization and selected-position scan; no-overwrite lookup proofs |
| [`ATLWeakGames.OriginStateDirectory`](../Lean/ATLWeakGames/OriginStateDirectory.lean) | `ATLWeakGames.PositionDirectory` | Constructed state-block offsets, executable direct state queries and composed linear preparation counter for dense CGSs |
| [`ATLWeakGames.ParentOffsets`](../Lean/ATLWeakGames/ParentOffsets.lean) | `ATLWeakGames.OriginStateDirectory` | Counted three-slot preorder annotation; reference/address soundness and parent-value correspondence |
| [`ATLWeakGames.OriginParentOffsets`](../Lean/ATLWeakGames/OriginParentOffsets.lean) | `ATLWeakGames.ParentOffsets` | Canonical preorder proof, every auxiliary parent link, original-edge correspondence and composed linear preparation counter |
| [`ATLWeakGames.OriginEdgeMass`](../Lean/ATLWeakGames/OriginEdgeMass.lean) | `ATLWeakGames.OriginParentOffsets` | Proof-only successor-volume bound on canonical vertices using local move-pair accounting |
| [`ATLWeakGames.OriginEdgeTargets`](../Lean/ATLWeakGames/OriginEdgeTargets.lean) | `ATLWeakGames.OriginEdgeMass` | Counted terminal positions, direct state-response destinations, semantic split and per-row counters |
| [`ATLWeakGames.OriginIndexedEdges`](../Lean/ATLWeakGames/OriginIndexedEdges.lean) | `ATLWeakGames.OriginEdgeTargets` | Complete numerical edge-list emission, exact edge correspondence, bounded endpoints and composed linear counter |
| [`ATLWeakGames.IndexedAdjacency`](../Lean/ATLWeakGames/IndexedAdjacency.lean) | `ATLWeakGames.PositionDirectory` | Actual array-of-lists allocation and pair scan; exact membership, bounded destinations and direct-query counters |
| [`ATLWeakGames.OriginAdjacency`](../Lean/ATLWeakGames/OriginAdjacency.lean) | `ATLWeakGames.IndexedAdjacency`, `ATLWeakGames.OriginIndexedEdges` | Composed origin adjacency, cached size, original-edge equivalence, bounded/total rows and linear preparation counter |
| [`ATLWeakGames.IndexedRank`](../Lean/ATLWeakGames/IndexedRank.lean) | `ATLWeakGames.IndexedProgram`, `ATLWeakGames.ProgramRank` | Actual row-based rank/acceptance array, exact semantic values, linear preparation and direct-query counters |
| [`ATLWeakGames.OriginMetadata`](../Lean/ATLWeakGames/OriginMetadata.lean) | `ATLWeakGames.IndexedRank`, `ATLWeakGames.OriginAdjacency`, `ATLWeakGames.OriginWeakGame` | Combined indexed owner/priority preparation, same weak priorities, nondecrease on stored edges and linear counter |
| [`ATLWeakGames.RankCap`](../Lean/ATLWeakGames/RankCap.lean) | `ATLWeakGames.OriginMetadata` | Counted scan of cached ranks, least upper-bound property, sufficient compiled cap |
| [`ATLWeakGames.CappedOrigin`](../Lean/ATLWeakGames/CappedOrigin.lean) | `ATLWeakGames.RankCap` | Single combined construction with computed cap, retained edge/totality certificates and linear counter |
| [`ATLWeakGames.GameTransport`](../Lean/ATLWeakGames/GameTransport.lean) | `ATLWeakGames.OriginWeakGame` | Proof-only two-way positional Accept winning transport through owner/edge/objective-preserving bijections |
| [`ATLWeakGames.ConstructedWeakGame`](../Lean/ATLWeakGames/ConstructedWeakGame.lean) | `ATLWeakGames.CappedOrigin`, `ATLWeakGames.GameTransport`, `ATLWeakGames.WeakAcceptance` | Actual array weak game, semantic bijection, direct initial index and winning iff ACG acceptance / ATL satisfaction |
| [`ATLWeakGames.IndexedRowMass`](../Lean/ATLWeakGames/IndexedRowMass.lean) | `ATLWeakGames.IndexedAdjacency` | Proof-only stored occurrence mass, prefix sums and equality with emitted edge-list length |
| [`ATLWeakGames.IndexedSolverData`](../Lean/ATLWeakGames/IndexedSolverData.lean) | `ATLWeakGames.IndexedRowMass` | Actual predecessor/degree arrays, exact multiplicities, boundedness and linear scan counter |
| [`ATLWeakGames.OriginSolverData`](../Lean/ATLWeakGames/OriginSolverData.lean) | `ATLWeakGames.IndexedSolverData`, `ATLWeakGames.ConstructedWeakGame` | Preparation from the constructed game's outgoing rows, inherited initial ATL theorem and composed linear counter |

## Attractors and solving

Follow [`PropagationAmortized.runTimed_potential`](../Lean/ATLWeakGames/PropagationAmortized.lean#L47) for cost or [`LabelledWinning.phases_winning`](../Lean/ATLWeakGames/LabelledWinning.lean#L46) for correctness. [All areas](#module-map)

| Module | Direct imports | Role |
| --- | --- | --- |
| [`ATLWeakGames.WorkQueue`](../Lean/ATLWeakGames/WorkQueue.lean) | `ATLWeakGames.IndexedSolverData` | Marked append-only FIFO, no repeated insertion, bounded cursor, exact processed prefix and counted requests/pops |
| [`ATLWeakGames.RemainingCounters`](../Lean/ATLWeakGames/RemainingCounters.lean) | `ATLWeakGames.IndexedSolverData` | Erased residual occurrence specification and executable point-decrement laws |
| [`ATLWeakGames.CounterPropagation`](../Lean/ATLWeakGames/CounterPropagation.lean) | `ATLWeakGames.WorkQueue`, `ATLWeakGames.RemainingCounters` | Actual predecessor propagation, exact residual invariant, queue exhaustion and linear phase counter |
| [`ATLWeakGames.PredecessorMass`](../Lean/ATLWeakGames/PredecessorMass.lean) | `ATLWeakGames.IndexedSolverData` | Actual transpose preserves total occurrence mass |
| [`ATLWeakGames.OriginPropagation`](../Lean/ATLWeakGames/OriginPropagation.lean) | `ATLWeakGames.CounterPropagation`, `ATLWeakGames.PredecessorMass`, `ATLWeakGames.OriginSolverData` | Concrete game-array initialization, seed requests and complete single-player propagation phase |
| [`ATLWeakGames.PropagationMembership`](../Lean/ATLWeakGames/PropagationMembership.lean) | `ATLWeakGames.CounterPropagation` | Exact row/step mark effects, queue monotonicity and finite-index residual consequences |
| [`ATLWeakGames.AttractorClosure`](../Lean/ATLWeakGames/AttractorClosure.lean) | `ATLWeakGames.PropagationMembership` | Independent least controllable-predecessor fixed point; soundness, processed effects and exact exhaustion characterization |
| [`ATLWeakGames.SeededPropagation`](../Lean/ATLWeakGames/SeededPropagation.lean) | `ATLWeakGames.AttractorClosure` | Counted fresh-queue allocation, supplied seed insertion, exact attractor call and direct Boolean mark query |
| [`ATLWeakGames.OriginAttractor`](../Lean/ATLWeakGames/OriginAttractor.lean) | `ATLWeakGames.SeededPropagation`, `ATLWeakGames.OriginPropagation` | Actual constructed-game attractor equality for either player and complete single-call counter |
| [`ATLWeakGames.AttractorRanks`](../Lean/ATLWeakGames/AttractorRanks.lean) | `ATLWeakGames.AttractorClosure` | Finite-layer characterization of the attractor and least natural ranks with strict predecessor descent |
| [`ATLWeakGames.AttractorStrategies`](../Lean/ATLWeakGames/AttractorStrategies.lean) | `ATLWeakGames.AttractorRanks` | Uniform positional reachability and avoidance, complement totality, and exact forcing characterization |
| [`ATLWeakGames.OriginAttractorStrategies`](../Lean/ATLWeakGames/OriginAttractorStrategies.lean) | `ATLWeakGames.AttractorStrategies`, `ATLWeakGames.OriginAttractor` | Actual mark iff positional seed reachability for either player; uniform strategies and total unmarked subarena |
| [`ATLWeakGames.RelativeAttractor`](../Lean/ATLWeakGames/RelativeAttractor.lean) | `ATLWeakGames.AttractorClosure` | Guarded active-set least attractor, induced-subtype equivalence and total complement |
| [`ATLWeakGames.RelativePropagation`](../Lean/ATLWeakGames/RelativePropagation.lean) | `ATLWeakGames.RelativeAttractor` | Processed-old-vertex coverage, relative closure/soundness and exact new-mark characterization |
| [`ATLWeakGames.PropagationAmortized`](../Lean/ATLWeakGames/PropagationAmortized.lean) | `ATLWeakGames.PropagationMembership` | Retained vertex/edge work potential and telescoping run inequality |
| [`ATLWeakGames.PersistentAttractor`](../Lean/ATLWeakGames/PersistentAttractor.lean) | `ATLWeakGames.RelativePropagation`, `ATLWeakGames.PropagationAmortized`, `ATLWeakGames.SeededPropagation` | Actual persistent seeding/phases, preserved boundary and aggregate supplied-schedule counter |
| [`ATLWeakGames.OriginPersistentAttractor`](../Lean/ATLWeakGames/OriginPersistentAttractor.lean) | `ATLWeakGames.PersistentAttractor`, `ATLWeakGames.OriginAttractor` | Concrete game-array relative phases and complete one-initialization schedule execution/counter |
| [`ATLWeakGames.PriorityBuckets`](../Lean/ATLWeakGames/PriorityBuckets.lean) | `ATLWeakGames.IndexedRowMass` | Counted vertex-to-colour grouping, exact membership and total seed mass |
| [`ATLWeakGames.PrioritySchedule`](../Lean/ATLWeakGames/PrioritySchedule.lean) | `ATLWeakGames.PriorityBuckets`, `ATLWeakGames.PersistentAttractor` | Descending parity-selected phases, exact K/B and S/V accounting, generation counter |
| [`ATLWeakGames.ScheduledPropagation`](../Lean/ATLWeakGames/ScheduledPropagation.lean) | `ATLWeakGames.PrioritySchedule` | Decreasing active-priority bound and complete removal by generated phases |
| [`ATLWeakGames.OriginPrioritySchedule`](../Lean/ATLWeakGames/OriginPrioritySchedule.lean) | `ATLWeakGames.ScheduledPropagation`, `ATLWeakGames.OriginPersistentAttractor` | Actual metadata schedule, persistent execution and aggregate compiled O(NT) source counter |
| [`ATLWeakGames.PhaseLabels`](../Lean/ATLWeakGames/PhaseLabels.lean) | `ATLWeakGames.IndexedSolverData` | Actual optional-player array, exact reads/writes and direct query counter |
| [`ATLWeakGames.LabelledPropagation`](../Lean/ATLWeakGames/LabelledPropagation.lean) | `ATLWeakGames.PhaseLabels`, `ATLWeakGames.PropagationMembership` | Label on unique pop, exact core erasure, assignment invariant and cursor-based extra counter |
| [`ATLWeakGames.LabelledAttractor`](../Lean/ATLWeakGames/LabelledAttractor.lean) | `ATLWeakGames.LabelledPropagation`, `ATLWeakGames.PersistentAttractor` | Persistent relative phase attribution, old-label preservation and telescoping schedule cost |
| [`ATLWeakGames.OriginLabelledSchedule`](../Lean/ATLWeakGames/OriginLabelledSchedule.lean) | `ATLWeakGames.LabelledAttractor`, `ATLWeakGames.OriginPrioritySchedule` | Phase labels for the generated schedule, coverage and compiled O(NT) source counter |
| [`ATLWeakGames.PhaseRegionSafety`](../Lean/ATLWeakGames/PhaseRegionSafety.lean) | `ATLWeakGames.RelativeAttractor`, `ATLWeakGames.AttractorStrategies` | Exit guard, top-seed stability, cumulative closure, staying strategies and preservation under strategy extension |
| [`ATLWeakGames.LabelledRegionSafety`](../Lean/ATLWeakGames/LabelledRegionSafety.lean) | `ATLWeakGames.PhaseRegionSafety`, `ATLWeakGames.LabelledAttractor`, `ATLWeakGames.ScheduledPropagation` | Exact stored-region updates and safety induction over descending phases |
| [`ATLWeakGames.OriginRegionSafety`](../Lean/ATLWeakGames/OriginRegionSafety.lean) | `ATLWeakGames.LabelledRegionSafety`, `ATLWeakGames.OriginLabelledSchedule` | Actual generated-game region safety, unique partition and uniform positional permanence |
| [`ATLWeakGames.RelativeAttractorRanks`](../Lean/ATLWeakGames/RelativeAttractorRanks.lean) | `ATLWeakGames.RelativeAttractor` | Active finite layers, least proof ranks and strict relative descent |
| [`ATLWeakGames.RelativeProgress`](../Lean/ATLWeakGames/RelativeProgress.lean) | `ATLWeakGames.RelativeAttractorRanks`, `ATLWeakGames.PhaseRegionSafety` | Extend old strategies, force seed reachability on active plays and stabilize top seeds |
| [`ATLWeakGames.PhaseWinning`](../Lean/ATLWeakGames/PhaseWinning.lean) | `ATLWeakGames.RelativeProgress`, `ATLWeakGames.Sequences` | Both eventual-parity objectives and positional winning composition for a descending phase |
| [`ATLWeakGames.LabelledWinning`](../Lean/ATLWeakGames/LabelledWinning.lean) | `ATLWeakGames.PhaseWinning`, `ATLWeakGames.LabelledRegionSafety` | Winning invariant for the sequence of labelled phases |
| [`ATLWeakGames.OriginWinning`](../Lean/ATLWeakGames/OriginWinning.lean) | `ATLWeakGames.LabelledWinning`, `ATLWeakGames.OriginRegionSafety`, `ATLWeakGames.OriginAttractorStrategies` | Exact stored-label/winning-region equivalences and initial ATL truth |
| [`ATLWeakGames.OriginDecision`](../Lean/ATLWeakGames/OriginDecision.lean) | `ATLWeakGames.OriginWinning` | Executable initial Boolean, ATL correctness and solve-and-query source counter |
| [`ATLWeakGames.OriginPipeline`](../Lean/ATLWeakGames/OriginPipeline.lean) | `ATLWeakGames.OriginDecision` | Shared construction and Boolean decision, exact summed counter, symbolic and unit bounds, correctness and cost of one result |

## Earlier input interfaces

Compare [`InputDecision.correct_cost`](../Lean/ATLWeakGames/InputDecision.lean#L83) with [`LabelInputDecision.correct_cost`](../Lean/ATLWeakGames/LabelInputDecision.lean#L105) to isolate label preparation. [All areas](#module-map)

| Module | Direct imports | Role |
| --- | --- | --- |
| [`ATLWeakGames.InputCompiler`](../Lean/ATLWeakGames/InputCompiler.lean) | `ATLExecutable` | Counted normalization and build returning the symbolic program; exact value/cost and linear compiler bound |
| [`ATLWeakGames.InputDecision`](../Lean/ATLWeakGames/InputDecision.lean) | `ATLWeakGames.InputCompiler`, `ATLWeakGames.OriginPipeline` | Compile once and reuse the result in counted construction/decision; both Boolean outcomes and accumulated source cost |
| [`ATLWeakGames.DenseInputTable`](../Lean/ATLWeakGames/DenseInputTable.lean) | `ATLWeakGames.IndexedProgram` | Array construction from row-major input; complete cell preservation, valid queries and exact preparation/access counters |
| [`ATLWeakGames.LabelInputDecision`](../Lean/ATLWeakGames/LabelInputDecision.lean) | `ATLWeakGames.DenseInputTable`, `ATLWeakGames.InputDecision` | Reuse the prepared Boolean label reader, install its query price, and prove both Boolean outcomes and same-result total counter |

## Explicit model representation

[`TransitionDirectoryCGS.mass_eq_dense_sum`](../Lean/ATLWeakGames/TransitionDirectoryCGS.lean#L25) relates the input length to the number of joint actions. [All areas](#module-map)

| Module | Direct imports | Role |
| --- | --- | --- |
| [`ATLWeakGames.MixedRadix`](../Lean/ATLWeakGames/MixedRadix.lean) | `ATLWeakGames.DenseInputTable`, `Mathlib.Logic.Equiv.Fin.Basic`, `Mathlib.Data.List.FinRange` | Concrete radix/digit tuples; inverse arithmetic indexing, exact source counters, complete no-duplicate joint enumeration (uncounted) |
| [`ATLWeakGames.JointProfile`](../Lean/ATLWeakGames/JointProfile.lean) | `ATLWeakGames.MixedRadix`, `ACGFiniteMoveVolume` | Functional-code equivalence, agreement with CGS move combination, exact jointMoveCount cardinality |
| [`ATLWeakGames.TransitionRow`](../Lean/ATLWeakGames/TransitionRow.lean) | `ATLWeakGames.JointProfile` | Actual per-state successor-array preparation and query with computed index, semantic correspondence and same-result source cost |
| [`ATLWeakGames.TransitionDirectory`](../Lean/ATLWeakGames/TransitionDirectory.lean) | `ATLWeakGames.TransitionRow`, `Mathlib.Tactic.Ring` | Actual global descriptor/successor arrays, ordered row preservation, direct state/profile queries and exact aggregate source counters |
| [`ATLWeakGames.TransitionDirectoryCGS`](../Lean/ATLWeakGames/TransitionDirectoryCGS.lean) | `ATLWeakGames.TransitionDirectory` | Exact moveVolume mass, agreement with CGS move combination, same-result prepare/query correctness and aggregate bounds |
| [`ATLWeakGames.MixedRadixEnumeration`](../Lean/ATLWeakGames/MixedRadixEnumeration.lean) | `ATLWeakGames.MixedRadix`, `Mathlib.Tactic.Ring` | Descending profile enumeration; length, exact membership, nodup and completeness |
| [`ATLWeakGames.CoalitionProfile`](../Lean/ATLWeakGames/CoalitionProfile.lean) | `ATLWeakGames.MixedRadixEnumeration`, `ATLWeakGames.JointProfile` | Counted binary/masked radix construction; mask and coalition-code equivalences; positive-volume bounds |
| [`ATLWeakGames.CoalitionEnumeration`](../Lean/ATLWeakGames/CoalitionEnumeration.lean) | `ATLWeakGames.CoalitionProfile` | Actual all-mask/all-move generation, stored-list invariants, exact counters and storage/generation bounds; inherited CGS semantic views |
| [`ATLWeakGames.CoalitionIndex`](../Lean/ATLWeakGames/CoalitionIndex.lean) | `ATLWeakGames.CoalitionEnumeration` | Exact descending enumeration positions, separately counted capacity and direct binary mask encoding |
| [`ATLWeakGames.CoalitionCache`](../Lean/ATLWeakGames/CoalitionCache.lean) | `ATLWeakGames.CoalitionIndex` | Actual per-state mask/list arrays, complete preservation, direct reverse-index lookup and preparation/query counters |
| [`ATLWeakGames.CoalitionDirectory`](../Lean/ATLWeakGames/CoalitionDirectory.lean) | `ATLWeakGames.CoalitionCache`, `ATLWeakGames.TransitionDirectory` | Actual state-ordered cache descriptors, direct state/mask queries and aggregate counters |
| [`ATLWeakGames.CoalitionDirectoryCGS`](../Lean/ATLWeakGames/CoalitionDirectoryCGS.lean) | `ATLWeakGames.CoalitionDirectory`, `ATLWeakGames.TransitionDirectoryCGS` | CGS move-list correspondence, exact coalition counts, preparation bound against T and same-result prepare/query bound |
| [`ATLWeakGames.ProfileAdapters`](../Lean/ATLWeakGames/ProfileAdapters.lean) | `ATLWeakGames.JointProfile`, `Mathlib.Tactic.Ring` | Counted tuple access, timed view formation, packing with explicit reader costs and round trip |
| [`ATLWeakGames.MaskAdapters`](../Lean/ATLWeakGames/MaskAdapters.lean) | `ATLWeakGames.ProfileAdapters`, `ATLWeakGames.CoalitionIndex` | Counted mask access/packing, concrete complement/involution and direct-key equality |
| [`ATLWeakGames.CoalitionAdapters`](../Lean/ATLWeakGames/CoalitionAdapters.lean) | `ATLWeakGames.MaskAdapters` | Selected-move timed views, coordinate merging and packing, explicit quadratic bound and CGS combination correspondence |
| [`ATLWeakGames.CoalitionTransition`](../Lean/ATLWeakGames/CoalitionTransition.lean) | `ATLWeakGames.CoalitionAdapters`, `ATLWeakGames.TransitionDirectoryCGS` | Actual combined tuple through prepared transition query; same-result semantic and source-counter bound |
| [`ATLWeakGames.CoalitionListViews`](../Lean/ATLWeakGames/CoalitionListViews.lean) | `ATLWeakGames.CoalitionAdapters` | Ordinary retained view creation/evaluation, list mapping and dependent CGS cast correspondence |
| [`ATLWeakGames.CoalitionViewCache`](../Lean/ATLWeakGames/CoalitionViewCache.lean) | `ATLWeakGames.CoalitionListViews`, `ATLWeakGames.CoalitionCache` | Build and retain ordinary coalition/move lists from cached tuples; direct stored-list access |
| [`ATLWeakGames.CoalitionViewDirectory`](../Lean/ATLWeakGames/CoalitionViewDirectory.lean) | `ATLWeakGames.CoalitionViewCache`, `ATLWeakGames.CoalitionDirectoryCGS` | Global concrete/view cache preparation, direct state/mask access, correspondence with CGS move lists and aggregate costs |
| [`ATLWeakGames.MaskInput`](../Lean/ATLWeakGames/MaskInput.lean) | `ATLWeakGames.CoalitionListViews`, `ATLWeakGames.InputDecision` | Counted concrete-mask formula conversion, preserved meaning/size and composition with the supplied-interface decision procedure |

## Concrete construction and final composition

[`ConcreteInputDecision.runTimed_cost_separated`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L90) gives the separate costs. [`ConcreteInputDecision.correct_cost`](../Lean/ATLWeakGames/ConcreteInputDecision.lean#L145) ties the bound to the returned Boolean. [All areas](#module-map)

| Module | Direct imports | Role |
| --- | --- | --- |
| [`ATLWeakGames.ConcreteModel`](../Lean/ATLWeakGames/ConcreteModel.lean) | `ATLWeakGames.CoalitionViewDirectory`, `ATLWeakGames.CoalitionTransition` | Joint prepared model, retained tuple backing queries, transition queries and explicit reference-list alignment |
| [`ATLWeakGames.ConcreteChoices`](../Lean/ATLWeakGames/ConcreteChoices.lean) | `ATLWeakGames.ConcreteModel`, `ATLWeakGames.PreparedOrigin` | Move tuples for mask atoms, agreement with the reference ordering and local costs |
| [`ATLWeakGames.ConcreteResponses`](../Lean/ATLWeakGames/ConcreteResponses.lean) | `ATLWeakGames.ConcreteChoices`, `ATLWeakGames.OriginEdgeTargets` | Actual tuple responses, timed transition/state-index composition, exact decoded rows and local costs |
| [`ATLWeakGames.PayloadMap`](../Lean/ATLWeakGames/PayloadMap.lean) | `ATLWeakGames.PreparedOrigin` | Proof-only payload maps preserving compiler allocation, references, acceptance and ordered atom emission |
| [`ATLWeakGames.MaskProgram`](../Lean/ATLWeakGames/MaskProgram.lean) | `ATLWeakGames.PayloadMap`, `ATLWeakGames.MaskInput` | Actual concrete-mask Program compilation and indexed table preparation, erasure, semantics and counters |
| [`ATLWeakGames.MaskEmission`](../Lean/ATLWeakGames/MaskEmission.lean) | `ATLWeakGames.MaskProgram`, `ATLWeakGames.ConcreteChoices` | Actual counted indexed schema/atom emission, complement and reference resolution with exact erasure |
| [`ATLWeakGames.MaskAtom`](../Lean/ATLWeakGames/MaskAtom.lean) | `ATLWeakGames.MaskEmission` | Concrete state/mask atom equality, erasure injectivity and comparison cost |
| [`ATLWeakGames.ListSupports`](../Lean/ATLWeakGames/ListSupports.lean) | `ACGFiniteSupportPreparationCost` | Counted callback membership/subset/minimality scans, ordered pruning and proof-only finite-set erasure |
| [`ATLWeakGames.MaskSupports`](../Lean/ATLWeakGames/MaskSupports.lean) | `ATLWeakGames.MaskAtom`, `ATLWeakGames.ListSupports` | Indexed support preparation, exact ordered erasure and same-result local counter |
| [`ATLWeakGames.CountedUnique`](../Lean/ATLWeakGames/CountedUnique.lean) | `ATLWeakGames.LocalUnique`, `ATLWeakGames.ListSupports` | Counted first-occurrence deduplication and concrete support equality |
| [`ATLWeakGames.MaskCanonical`](../Lean/ATLWeakGames/MaskCanonical.lean) | `ATLWeakGames.CountedUnique`, `ATLWeakGames.MaskSupports`, `ATLWeakGames.OriginCanonical` | Actual canonical concrete support/atom rows and exact ordered erasure |
| [`ATLWeakGames.ConcreteCanonical`](../Lean/ATLWeakGames/ConcreteCanonical.lean) | `ATLWeakGames.MaskCanonical` | Concrete local vertex blocks with tuple choices, exact canonical erasure and source bound |
| [`ATLWeakGames.ConcreteVertices`](../Lean/ATLWeakGames/ConcreteVertices.lean) | `ATLWeakGames.ConcreteCanonical`, `ATLWeakGames.OriginOccurrenceIndex` | Actual complete concrete vertex traversal and numbering, exact canonical erasure, no-duplicates and aggregate source bounds |
| [`ATLWeakGames.ConcreteDirectories`](../Lean/ATLWeakGames/ConcreteDirectories.lean) | `ATLWeakGames.ConcreteVertices`, `ATLWeakGames.OriginParentOffsets` | Actual state-position array and concrete parent records, exact reference erasure, sound queries/parent edges and aggregate source bounds |
| [`ATLWeakGames.ConcreteEdgeTargets`](../Lean/ATLWeakGames/ConcreteEdgeTargets.lean) | `ATLWeakGames.ConcreteDirectories`, `ATLWeakGames.ConcreteResponses` | Actual concrete-directory response traversal and terminal offsets, exact ordered destinations and counted refinement |
| [`ATLWeakGames.ConcreteEdges`](../Lean/ATLWeakGames/ConcreteEdges.lean) | `ATLWeakGames.ConcreteEdgeTargets`, `ATLWeakGames.OriginIndexedEdges` | Complete concrete indexed edge emission, exact reference list/multiplicities, semantic correspondence, endpoint and source bounds |
| [`ATLWeakGames.ConcreteAdjacency`](../Lean/ATLWeakGames/ConcreteAdjacency.lean) | `ATLWeakGames.ConcreteEdges`, `ATLWeakGames.OriginAdjacency` | Actual outgoing arrays, semantic membership, bounded/total rows and source bounds |
| [`ATLWeakGames.ConcreteMetadata`](../Lean/ATLWeakGames/ConcreteMetadata.lean) | `ATLWeakGames.ConcreteAdjacency`, `ATLWeakGames.OriginMetadata` | Native rank preparation and owner/priority arrays, semantic reads, nondecreasing priorities and combined source bounds |
| [`ATLWeakGames.ConcreteCapped`](../Lean/ATLWeakGames/ConcreteCapped.lean) | `ATLWeakGames.ConcreteMetadata`, `ATLWeakGames.CappedOrigin` | Native cap computation shared with metadata, capped graph and bounds |
| [`ATLWeakGames.ConcreteSolverData`](../Lean/ATLWeakGames/ConcreteSolverData.lean) | `ATLWeakGames.ConcreteCapped`, `ATLWeakGames.OriginSolverData`, `ATLWeakGames.PredecessorMass` | Concrete predecessor and degree arrays, exact multiplicities/mass and aggregate source bounds |
| [`ATLWeakGames.ConcreteDecision`](../Lean/ATLWeakGames/ConcreteDecision.lean) | `ATLWeakGames.ConcreteSolverData`, `ATLWeakGames.OriginDecision` | Native solver/initial lookup, exact reference result/counter, ATL Boolean correctness and construction-plus-decision bound |
| [`ATLWeakGames.ConcreteInputPrices`](../Lean/ATLWeakGames/ConcreteInputPrices.lean) | `ATLWeakGames.ConcreteDecision`, `ATLWeakGames.OriginPipeline` | Explicit price bundle, preparation/decision coefficients and unit polynomial identities |
| [`ATLWeakGames.ConcreteInputDecision`](../Lean/ATLWeakGames/ConcreteInputDecision.lean) | `ATLWeakGames.ConcreteInputPrices`, `ATLWeakGames.DenseInputTable`, `ATLWeakGames.InputCompiler` | Actual formula/model/label preparation, same-result original ATL correctness and uniform aggregate source counter |
