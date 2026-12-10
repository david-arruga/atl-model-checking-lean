# Module map

[Home](../README.md) · [Architecture](ARCHITECTURE.md) ·
[Reading guide](READING_GUIDE.md) · [Verification](VERIFY.md)

All 120 proof modules are listed below. The source root is `Lean/`, the library
is `Path2`, and `Lean/Path2.lean` imports every module. The separate inspection
entry `Lean/Verification/M1.lean` checks signatures and 1,356 selected reports.
The six areas organize reading; the imports describe the actual dependencies.

| Area | Modules |
| --- | --- |
| [Semantics, ranks and acceptance](#semantics-ranks-and-acceptance) | 12 |
| [Reference indexed construction](#reference-indexed-construction) | 26 |
| [Attractors and solving](#attractors-and-solving) | 35 |
| [Earlier input interfaces](#earlier-input-interfaces) | 4 |
| [Explicit model representation](#explicit-model-representation) | 20 |
| [Concrete construction and final composition](#concrete-construction-and-final-composition) | 23 |

Import names outside `Path2` belong to the bundled compiler library, Lean or mathlib.

## Semantics, ranks and acceptance

| Module | Direct imports | Role |
| --- | --- | --- |
| [`Path2.Sequences`](../Lean/Path2/Sequences.lean) | `Lean.Elab.Tactic.Omega` | Bounded monotone stabilization and bounded-past recurrence |
| [`Path2.Colouring`](../Lean/Path2/Colouring.lean) | `Path2.Sequences` | Origin tags, priorities, generic playwise recolouring |
| [`Path2.CompilerRank`](../Lean/Path2/CompilerRank.lean) | `ATLCompilation` | Actual formula compiler rank/descent |
| [`Path2.CompilerColouring`](../Lean/Path2/CompilerColouring.lean) | `Path2.CompilerRank`, `Path2.Colouring` | Formula/candidate-index priority specialization |
| [`Path2.ProgramRank`](../Lean/Path2/ProgramRank.lean) | `Path2.CompilerColouring`, `ACGExecutableTransition`, `Lean.Elab.Tactic.Omega` | Occurrence-Program supports, rank and proved compiled cap |
| [`Path2.OriginArena`](../Lean/Path2/OriginArena.lean) | `Path2.ProgramRank`, `ACGFiniteMoves`, `ACGFiniteArena`, `Lean.Elab.Tactic.Omega` | Concrete vertices/validity/edges, totality, bounded rounds and local erasure/lifting |
| [`Path2.OriginGame`](../Lean/Path2/OriginGame.lean) | `Path2.OriginArena` | Origin/shared Büchi games and global Accept winning-region equivalence |
| [`Path2.OriginWeakGame`](../Lean/Path2/OriginWeakGame.lean) | `Path2.OriginGame` | Same-arena weak objective, priority stabilization, both-player strategy and region equivalences, compiled shared-game composition |
| [`Path2.SharedIndexedGame`](../Lean/Path2/SharedIndexedGame.lean) | `Path2.OriginGame`, `ACGFiniteInitialIndex` | Closed-list indexing, explicit Accept strategy transport, shared/indexed and semantic acceptance bridges |
| [`Path2.WeakAcceptance`](../Lean/Path2/WeakAcceptance.lean) | `Path2.SharedIndexedGame`, `Path2.OriginWeakGame` | Initial origin vertex and composition to ACG acceptance, coded input meaning and ATL satisfaction |
| [`Path2.OriginEnumeration`](../Lean/Path2/OriginEnumeration.lean) | `Path2.OriginGame`, `ACGFiniteUsedAtoms` | Support-local vertex and successor lists, exact coverage, finite valid subtype and edge correspondence |
| [`Path2.OriginSize`](../Lean/Path2/OriginSize.lean) | `Path2.OriginEnumeration`, `ACGFiniteEnumerationSize`, `ACGFiniteMoveVolume` | Local block accounting and linear vertex/edge output-volume bounds |

## Reference indexed construction

| Module | Direct imports | Role |
| --- | --- | --- |
| [`Path2.IndexedProgram`](../Lean/Path2/IndexedProgram.lean) | `ATLExecutable`, `Init.Data.Array.Lemmas`, `Lean.Elab.Tactic.Omega` | Counted node-array preparation and exact lookup/node/schema/acceptance correspondence |
| [`Path2.IndexedSupports`](../Lean/Path2/IndexedSupports.lean) | `Path2.IndexedProgram`, `ACGFiniteProgramSupportCost` | Real support preparation from array reads and prepare-once batch counters with explicit primitive prices |
| [`Path2.PreparedOrigin`](../Lean/Path2/PreparedOrigin.lean) | `Path2.IndexedSupports`, `Path2.OriginSize`, `ACGFiniteAtomPreparationCost` | Actual prepared vertex enumeration, weighted counter bounds and exact vertex/successor correspondence |
| [`Path2.OriginOccurrenceIndex`](../Lean/Path2/OriginOccurrenceIndex.lean) | `Path2.PreparedOrigin` | Counted consecutive occurrence addresses, erasure/position laws and composed linear construction counter |
| [`Path2.LocalUnique`](../Lean/Path2/LocalUnique.lean) | `Path2.PreparedOrigin` | Counted local deduplication, membership/nodup/length laws and quadratic local bound |
| [`Path2.OriginCanonical`](../Lean/Path2/OriginCanonical.lean) | `Path2.LocalUnique` | Duplicate-free origin enumeration with exact valid-vertex and semantic-edge coverage |
| [`Path2.CanonicalConstruction`](../Lean/Path2/CanonicalConstruction.lean) | `Path2.OriginCanonical`, `Path2.OriginOccurrenceIndex` | Actual prepared canonical construction with local deduplication charged |
| [`Path2.CanonicalIndex`](../Lean/Path2/CanonicalIndex.lean) | `Path2.CanonicalConstruction` | Unique destination specifications, composed numbering counter and arithmetic directory keys |
| [`Path2.PositionDirectory`](../Lean/Path2/PositionDirectory.lean) | `Path2.CanonicalIndex`, `Init.Data.Array.Lemmas` | Counted array initialization and selected-position scan; no-overwrite lookup proofs |
| [`Path2.OriginStateDirectory`](../Lean/Path2/OriginStateDirectory.lean) | `Path2.PositionDirectory` | Constructed state-block offsets, executable direct state queries and composed linear preparation counter for dense CGSs |
| [`Path2.ParentOffsets`](../Lean/Path2/ParentOffsets.lean) | `Path2.OriginStateDirectory` | Counted three-slot preorder annotation; reference/address soundness and parent-value correspondence |
| [`Path2.OriginParentOffsets`](../Lean/Path2/OriginParentOffsets.lean) | `Path2.ParentOffsets` | Canonical preorder proof, every auxiliary parent link, original-edge correspondence and composed linear preparation counter |
| [`Path2.OriginEdgeMass`](../Lean/Path2/OriginEdgeMass.lean) | `Path2.OriginParentOffsets` | Proof-only successor-volume bound on canonical vertices using local move-pair accounting |
| [`Path2.OriginEdgeTargets`](../Lean/Path2/OriginEdgeTargets.lean) | `Path2.OriginEdgeMass` | Counted terminal positions, direct state-response destinations, semantic split and per-row counters |
| [`Path2.OriginIndexedEdges`](../Lean/Path2/OriginIndexedEdges.lean) | `Path2.OriginEdgeTargets` | Complete numerical edge-list emission, exact edge correspondence, bounded endpoints and composed linear counter |
| [`Path2.IndexedAdjacency`](../Lean/Path2/IndexedAdjacency.lean) | `Path2.PositionDirectory` | Actual array-of-lists allocation and pair scan; exact membership, bounded destinations and direct-query counters |
| [`Path2.OriginAdjacency`](../Lean/Path2/OriginAdjacency.lean) | `Path2.IndexedAdjacency`, `Path2.OriginIndexedEdges` | Composed origin adjacency, cached size, original-edge equivalence, bounded/total rows and linear preparation counter |
| [`Path2.IndexedRank`](../Lean/Path2/IndexedRank.lean) | `Path2.IndexedProgram`, `Path2.ProgramRank` | Actual row-based rank/acceptance array, exact semantic values, linear preparation and direct-query counters |
| [`Path2.OriginMetadata`](../Lean/Path2/OriginMetadata.lean) | `Path2.IndexedRank`, `Path2.OriginAdjacency`, `Path2.OriginWeakGame` | Combined indexed owner/priority preparation, same weak priorities, nondecrease on stored edges and linear counter |
| [`Path2.RankCap`](../Lean/Path2/RankCap.lean) | `Path2.OriginMetadata` | Counted scan of cached ranks, least upper-bound property, sufficient compiled cap |
| [`Path2.CappedOrigin`](../Lean/Path2/CappedOrigin.lean) | `Path2.RankCap` | Single combined construction with computed cap, retained edge/totality certificates and linear counter |
| [`Path2.GameTransport`](../Lean/Path2/GameTransport.lean) | `Path2.OriginWeakGame` | Proof-only two-way positional Accept winning transport through owner/edge/objective-preserving bijections |
| [`Path2.ConstructedWeakGame`](../Lean/Path2/ConstructedWeakGame.lean) | `Path2.CappedOrigin`, `Path2.GameTransport`, `Path2.WeakAcceptance` | Actual array weak game, semantic bijection, direct initial index and winning iff ACG acceptance / ATL satisfaction |
| [`Path2.IndexedRowMass`](../Lean/Path2/IndexedRowMass.lean) | `Path2.IndexedAdjacency` | Proof-only stored occurrence mass, prefix sums and equality with emitted edge-list length |
| [`Path2.IndexedSolverData`](../Lean/Path2/IndexedSolverData.lean) | `Path2.IndexedRowMass` | Actual predecessor/degree arrays, exact multiplicities, boundedness and linear scan counter |
| [`Path2.OriginSolverData`](../Lean/Path2/OriginSolverData.lean) | `Path2.IndexedSolverData`, `Path2.ConstructedWeakGame` | Preparation from the constructed game's actual rows, inherited initial ATL theorem and composed linear counter |

## Attractors and solving

| Module | Direct imports | Role |
| --- | --- | --- |
| [`Path2.WorkQueue`](../Lean/Path2/WorkQueue.lean) | `Path2.IndexedSolverData` | Marked append-only FIFO, no repeated insertion, bounded cursor, exact processed prefix and counted requests/pops |
| [`Path2.RemainingCounters`](../Lean/Path2/RemainingCounters.lean) | `Path2.IndexedSolverData` | Erased residual occurrence specification and executable point-decrement laws |
| [`Path2.CounterPropagation`](../Lean/Path2/CounterPropagation.lean) | `Path2.WorkQueue`, `Path2.RemainingCounters` | Actual predecessor propagation, exact residual invariant, queue exhaustion and linear phase counter |
| [`Path2.PredecessorMass`](../Lean/Path2/PredecessorMass.lean) | `Path2.IndexedSolverData` | Actual transpose preserves total occurrence mass |
| [`Path2.OriginPropagation`](../Lean/Path2/OriginPropagation.lean) | `Path2.CounterPropagation`, `Path2.PredecessorMass`, `Path2.OriginSolverData` | Concrete game-array initialization, seed requests and complete single-player propagation phase |
| [`Path2.PropagationMembership`](../Lean/Path2/PropagationMembership.lean) | `Path2.CounterPropagation` | Exact row/step mark effects, queue monotonicity and finite-index residual consequences |
| [`Path2.AttractorClosure`](../Lean/Path2/AttractorClosure.lean) | `Path2.PropagationMembership` | Independent least controllable-predecessor fixed point; soundness, processed effects and exact exhaustion characterization |
| [`Path2.SeededPropagation`](../Lean/Path2/SeededPropagation.lean) | `Path2.AttractorClosure` | Counted fresh-queue allocation, supplied seed insertion, exact attractor call and direct Boolean mark query |
| [`Path2.OriginAttractor`](../Lean/Path2/OriginAttractor.lean) | `Path2.SeededPropagation`, `Path2.OriginPropagation` | Actual constructed-game attractor equality for either player and complete single-call counter |
| [`Path2.AttractorRanks`](../Lean/Path2/AttractorRanks.lean) | `Path2.AttractorClosure` | Finite-layer characterization of the attractor and least natural ranks with strict predecessor descent |
| [`Path2.AttractorStrategies`](../Lean/Path2/AttractorStrategies.lean) | `Path2.AttractorRanks` | Uniform positional reachability and avoidance, complement totality, and exact forcing characterization |
| [`Path2.OriginAttractorStrategies`](../Lean/Path2/OriginAttractorStrategies.lean) | `Path2.AttractorStrategies`, `Path2.OriginAttractor` | Actual mark iff positional seed reachability for either player; uniform strategies and total unmarked subarena |
| [`Path2.RelativeAttractor`](../Lean/Path2/RelativeAttractor.lean) | `Path2.AttractorClosure` | Guarded active-set least attractor, induced-subtype equivalence and total complement |
| [`Path2.RelativePropagation`](../Lean/Path2/RelativePropagation.lean) | `Path2.RelativeAttractor` | Processed-old-vertex coverage, relative closure/soundness and exact new-mark characterization |
| [`Path2.PropagationAmortized`](../Lean/Path2/PropagationAmortized.lean) | `Path2.PropagationMembership` | Retained vertex/edge work potential and telescoping run inequality |
| [`Path2.PersistentAttractor`](../Lean/Path2/PersistentAttractor.lean) | `Path2.RelativePropagation`, `Path2.PropagationAmortized`, `Path2.SeededPropagation` | Actual persistent seeding/phases, preserved boundary and aggregate supplied-schedule counter |
| [`Path2.OriginPersistentAttractor`](../Lean/Path2/OriginPersistentAttractor.lean) | `Path2.PersistentAttractor`, `Path2.OriginAttractor` | Concrete game-array relative phases and complete one-initialization schedule execution/counter |
| [`Path2.PriorityBuckets`](../Lean/Path2/PriorityBuckets.lean) | `Path2.IndexedRowMass` | Counted vertex-to-colour grouping, exact membership and total seed mass |
| [`Path2.PrioritySchedule`](../Lean/Path2/PrioritySchedule.lean) | `Path2.PriorityBuckets`, `Path2.PersistentAttractor` | Descending parity-selected phases, exact K/B and S/V accounting, generation counter |
| [`Path2.ScheduledPropagation`](../Lean/Path2/ScheduledPropagation.lean) | `Path2.PrioritySchedule` | Decreasing active-priority bound and complete removal by generated phases |
| [`Path2.OriginPrioritySchedule`](../Lean/Path2/OriginPrioritySchedule.lean) | `Path2.ScheduledPropagation`, `Path2.OriginPersistentAttractor` | Actual metadata schedule, persistent execution and aggregate compiled O(NT) source counter |
| [`Path2.PhaseLabels`](../Lean/Path2/PhaseLabels.lean) | `Path2.IndexedSolverData` | Actual optional-player array, exact reads/writes and direct query counter |
| [`Path2.LabelledPropagation`](../Lean/Path2/LabelledPropagation.lean) | `Path2.PhaseLabels`, `Path2.PropagationMembership` | Label on unique pop, exact core erasure, assignment invariant and cursor-based extra counter |
| [`Path2.LabelledAttractor`](../Lean/Path2/LabelledAttractor.lean) | `Path2.LabelledPropagation`, `Path2.PersistentAttractor` | Persistent relative phase attribution, old-label preservation and telescoping schedule cost |
| [`Path2.OriginLabelledSchedule`](../Lean/Path2/OriginLabelledSchedule.lean) | `Path2.LabelledAttractor`, `Path2.OriginPrioritySchedule` | Complete actual generated phase-player table, coverage and compiled O(NT) source counter |
| [`Path2.PhaseRegionSafety`](../Lean/Path2/PhaseRegionSafety.lean) | `Path2.RelativeAttractor`, `Path2.AttractorStrategies` | Exit guard, top-seed stability, cumulative closure, staying strategies and preservation under strategy extension |
| [`Path2.LabelledRegionSafety`](../Lean/Path2/LabelledRegionSafety.lean) | `Path2.PhaseRegionSafety`, `Path2.LabelledAttractor`, `Path2.ScheduledPropagation` | Exact stored-region updates and safety induction through actual descending labelled phases |
| [`Path2.OriginRegionSafety`](../Lean/Path2/OriginRegionSafety.lean) | `Path2.LabelledRegionSafety`, `Path2.OriginLabelledSchedule` | Actual generated-game region safety, unique partition and uniform positional permanence |
| [`Path2.RelativeAttractorRanks`](../Lean/Path2/RelativeAttractorRanks.lean) | `Path2.RelativeAttractor` | Active finite layers, least proof ranks and strict relative descent |
| [`Path2.RelativeProgress`](../Lean/Path2/RelativeProgress.lean) | `Path2.RelativeAttractorRanks`, `Path2.PhaseRegionSafety` | Extend old strategies, force seed reachability on active plays and stabilize top seeds |
| [`Path2.PhaseWinning`](../Lean/Path2/PhaseWinning.lean) | `Path2.RelativeProgress`, `Path2.Sequences` | Both eventual-parity objectives and positional winning composition for a descending phase |
| [`Path2.LabelledWinning`](../Lean/Path2/LabelledWinning.lean) | `Path2.PhaseWinning`, `Path2.LabelledRegionSafety` | Winning invariant through the actual labelled phase-list execution |
| [`Path2.OriginWinning`](../Lean/Path2/OriginWinning.lean) | `Path2.LabelledWinning`, `Path2.OriginRegionSafety`, `Path2.OriginAttractorStrategies` | Exact stored-label/winning-region equivalences and initial ATL truth |
| [`Path2.OriginDecision`](../Lean/Path2/OriginDecision.lean) | `Path2.OriginWinning` | Executable initial Boolean, ATL correctness and solve-and-query source counter |
| [`Path2.OriginPipeline`](../Lean/Path2/OriginPipeline.lean) | `Path2.OriginDecision` | Shared construction and Boolean decision, exact summed counter, symbolic and unit bounds, correctness and cost of one result |

## Earlier input interfaces

| Module | Direct imports | Role |
| --- | --- | --- |
| [`Path2.InputCompiler`](../Lean/Path2/InputCompiler.lean) | `ATLExecutable` | Counted normalization and build returning the actual Program; exact value/cost and linear compiler bound |
| [`Path2.InputDecision`](../Lean/Path2/InputDecision.lean) | `Path2.InputCompiler`, `Path2.OriginPipeline` | Compile once and reuse the result in counted construction/decision; both Boolean outcomes and accumulated source cost |
| [`Path2.DenseInputTable`](../Lean/Path2/DenseInputTable.lean) | `Path2.IndexedProgram` | Row-major input list to actual array; complete cell preservation, valid queries and exact preparation/access counters |
| [`Path2.LabelInputDecision`](../Lean/Path2/LabelInputDecision.lean) | `Path2.DenseInputTable`, `Path2.InputDecision` | Reuse the actual prepared Boolean label reader, install its query price, and prove both Boolean outcomes and same-result total counter |

## Explicit model representation

| Module | Direct imports | Role |
| --- | --- | --- |
| [`Path2.MixedRadix`](../Lean/Path2/MixedRadix.lean) | `Path2.DenseInputTable`, `Mathlib.Logic.Equiv.Fin.Basic`, `Mathlib.Data.List.FinRange` | Concrete radix/digit tuples; inverse arithmetic indexing, exact source counters, complete no-duplicate joint enumeration (uncounted) |
| [`Path2.JointProfile`](../Lean/Path2/JointProfile.lean) | `Path2.MixedRadix`, `ACGFiniteMoveVolume` | Functional-code equivalence, unchanged CGS/combineCodes semantics, exact jointMoveCount cardinality |
| [`Path2.TransitionRow`](../Lean/Path2/TransitionRow.lean) | `Path2.JointProfile` | Actual per-state successor-array preparation and query with computed index, semantic correspondence and same-result source cost |
| [`Path2.TransitionDirectory`](../Lean/Path2/TransitionDirectory.lean) | `Path2.TransitionRow`, `Mathlib.Tactic.Ring` | Actual global descriptor/successor arrays, ordered row preservation, direct state/profile queries and exact aggregate source counters |
| [`Path2.TransitionDirectoryCGS`](../Lean/Path2/TransitionDirectoryCGS.lean) | `Path2.TransitionDirectory` | Exact moveVolume mass, unchanged CGS/combineCodes semantics, same-result prepare/query correctness and aggregate bounds |
| [`Path2.MixedRadixEnumeration`](../Lean/Path2/MixedRadixEnumeration.lean) | `Path2.MixedRadix`, `Mathlib.Tactic.Ring` | Counted actual descending profile generation; length, exact membership, nodup and completeness |
| [`Path2.CoalitionProfile`](../Lean/Path2/CoalitionProfile.lean) | `Path2.MixedRadixEnumeration`, `Path2.JointProfile` | Counted binary/masked radix construction; mask and coalition-code equivalences; positive-volume bounds |
| [`Path2.CoalitionEnumeration`](../Lean/Path2/CoalitionEnumeration.lean) | `Path2.CoalitionProfile` | Actual all-mask/all-move generation, stored-list invariants, exact counters and storage/generation bounds; inherited CGS semantic views |
| [`Path2.CoalitionIndex`](../Lean/Path2/CoalitionIndex.lean) | `Path2.CoalitionEnumeration` | Exact descending enumeration positions, separately counted capacity and direct binary mask encoding |
| [`Path2.CoalitionCache`](../Lean/Path2/CoalitionCache.lean) | `Path2.CoalitionIndex` | Actual per-state mask/list arrays, complete preservation, direct reverse-index lookup and preparation/query counters |
| [`Path2.CoalitionDirectory`](../Lean/Path2/CoalitionDirectory.lean) | `Path2.CoalitionCache`, `Path2.TransitionDirectory` | Actual state-ordered cache descriptors, direct state/mask queries and aggregate counters |
| [`Path2.CoalitionDirectoryCGS`](../Lean/Path2/CoalitionDirectoryCGS.lean) | `Path2.CoalitionDirectory`, `Path2.TransitionDirectoryCGS` | CGS move-list correspondence, exact coalition counts, preparation bound against T and same-result prepare/query bound |
| [`Path2.ProfileAdapters`](../Lean/Path2/ProfileAdapters.lean) | `Path2.JointProfile`, `Mathlib.Tactic.Ring` | Counted tuple access, timed view formation, packing with explicit reader costs and round trip |
| [`Path2.MaskAdapters`](../Lean/Path2/MaskAdapters.lean) | `Path2.ProfileAdapters`, `Path2.CoalitionIndex` | Counted mask access/packing, concrete complement/involution and direct-key equality |
| [`Path2.CoalitionAdapters`](../Lean/Path2/CoalitionAdapters.lean) | `Path2.MaskAdapters` | Selected-move timed views, actual coordinate merge/packing, explicit quadratic bound and CGS combination correspondence |
| [`Path2.CoalitionTransition`](../Lean/Path2/CoalitionTransition.lean) | `Path2.CoalitionAdapters`, `Path2.TransitionDirectoryCGS` | Actual combined tuple through prepared transition query; same-result semantic and source-counter bound |
| [`Path2.CoalitionListViews`](../Lean/Path2/CoalitionListViews.lean) | `Path2.CoalitionAdapters` | Ordinary retained view creation/evaluation, actual list mapping and dependent CGS cast correspondence |
| [`Path2.CoalitionViewCache`](../Lean/Path2/CoalitionViewCache.lean) | `Path2.CoalitionListViews`, `Path2.CoalitionCache` | Build and retain ordinary coalition/move lists from actual source-cache queries; direct stored-list access |
| [`Path2.CoalitionViewDirectory`](../Lean/Path2/CoalitionViewDirectory.lean) | `Path2.CoalitionViewCache`, `Path2.CoalitionDirectoryCGS` | Global concrete/view cache preparation, direct state/mask access, actual inherited CGS move lists and aggregate costs |
| [`Path2.MaskInput`](../Lean/Path2/MaskInput.lean) | `Path2.CoalitionListViews`, `Path2.InputDecision` | Counted concrete-mask formula conversion, preserved meaning/size and actual supplied-interface decision composition |

## Concrete construction and final composition

| Module | Direct imports | Role |
| --- | --- | --- |
| [`Path2.ConcreteModel`](../Lean/Path2/ConcreteModel.lean) | `Path2.CoalitionViewDirectory`, `Path2.CoalitionTransition` | Joint prepared model, retained tuple backing queries, actual transitions and explicit reference-list alignment |
| [`Path2.ConcreteChoices`](../Lean/Path2/ConcreteChoices.lean) | `Path2.ConcreteModel`, `Path2.PreparedOrigin` | Actual concrete-mask atom choices retaining tuples, ordered legacy refinement and local counters |
| [`Path2.ConcreteResponses`](../Lean/Path2/ConcreteResponses.lean) | `Path2.ConcreteChoices`, `Path2.OriginEdgeTargets` | Actual tuple responses, timed transition/state-index composition, exact decoded rows and local costs |
| [`Path2.PayloadMap`](../Lean/Path2/PayloadMap.lean) | `Path2.PreparedOrigin` | Proof-only payload maps preserving compiler allocation, references, acceptance and ordered atom emission |
| [`Path2.MaskProgram`](../Lean/Path2/MaskProgram.lean) | `Path2.PayloadMap`, `Path2.MaskInput` | Actual concrete-mask Program compilation and indexed table preparation, erasure, semantics and counters |
| [`Path2.MaskEmission`](../Lean/Path2/MaskEmission.lean) | `Path2.MaskProgram`, `Path2.ConcreteChoices` | Actual counted indexed schema/atom emission, complement and reference resolution with exact erasure |
| [`Path2.MaskAtom`](../Lean/Path2/MaskAtom.lean) | `Path2.MaskEmission` | Concrete state/mask atom equality, erasure injectivity and actual comparison counter |
| [`Path2.ListSupports`](../Lean/Path2/ListSupports.lean) | `ACGFiniteSupportPreparationCost` | Counted callback membership/subset/minimality scans, ordered pruning and proof-only finite-set erasure |
| [`Path2.MaskSupports`](../Lean/Path2/MaskSupports.lean) | `Path2.MaskAtom`, `Path2.ListSupports` | Actual indexed candidate/support preparation, exact ordered erasure and same-result local counter |
| [`Path2.CountedUnique`](../Lean/Path2/CountedUnique.lean) | `Path2.LocalUnique`, `Path2.ListSupports` | Counted first-occurrence deduplication and concrete support equality |
| [`Path2.MaskCanonical`](../Lean/Path2/MaskCanonical.lean) | `Path2.CountedUnique`, `Path2.MaskSupports`, `Path2.OriginCanonical` | Actual canonical concrete support/atom rows and exact ordered erasure |
| [`Path2.ConcreteCanonical`](../Lean/Path2/ConcreteCanonical.lean) | `Path2.MaskCanonical` | Concrete local vertex blocks with tuple choices, exact canonical erasure and source bound |
| [`Path2.ConcreteVertices`](../Lean/Path2/ConcreteVertices.lean) | `Path2.ConcreteCanonical`, `Path2.OriginOccurrenceIndex` | Actual complete concrete vertex traversal and numbering, exact canonical erasure, no-duplicates and aggregate source bounds |
| [`Path2.ConcreteDirectories`](../Lean/Path2/ConcreteDirectories.lean) | `Path2.ConcreteVertices`, `Path2.OriginParentOffsets` | Actual state-position array and concrete parent records, exact reference erasure, sound queries/parent edges and aggregate source bounds |
| [`Path2.ConcreteEdgeTargets`](../Lean/Path2/ConcreteEdgeTargets.lean) | `Path2.ConcreteDirectories`, `Path2.ConcreteResponses` | Actual concrete-directory response traversal and terminal offsets, exact ordered destinations and counted refinement |
| [`Path2.ConcreteEdges`](../Lean/Path2/ConcreteEdges.lean) | `Path2.ConcreteEdgeTargets`, `Path2.OriginIndexedEdges` | Complete concrete indexed edge emission, exact reference list/multiplicities, semantic correspondence, endpoint and source bounds |
| [`Path2.ConcreteAdjacency`](../Lean/Path2/ConcreteAdjacency.lean) | `Path2.ConcreteEdges`, `Path2.OriginAdjacency` | Actual outgoing arrays, semantic membership, bounded/total rows and source bounds |
| [`Path2.ConcreteMetadata`](../Lean/Path2/ConcreteMetadata.lean) | `Path2.ConcreteAdjacency`, `Path2.OriginMetadata` | Native rank preparation and owner/priority arrays, semantic reads, nondecreasing priorities and combined source bounds |
| [`Path2.ConcreteCapped`](../Lean/Path2/ConcreteCapped.lean) | `Path2.ConcreteMetadata`, `Path2.CappedOrigin` | Native cap computation shared with metadata, capped graph and bounds |
| [`Path2.ConcreteSolverData`](../Lean/Path2/ConcreteSolverData.lean) | `Path2.ConcreteCapped`, `Path2.OriginSolverData`, `Path2.PredecessorMass` | Concrete predecessor and degree arrays, exact multiplicities/mass and aggregate source bounds |
| [`Path2.ConcreteDecision`](../Lean/Path2/ConcreteDecision.lean) | `Path2.ConcreteSolverData`, `Path2.OriginDecision` | Native solver/initial lookup, exact reference result/counter, ATL Boolean correctness and construction-plus-decision bound |
| [`Path2.ConcreteInputPrices`](../Lean/Path2/ConcreteInputPrices.lean) | `Path2.ConcreteDecision`, `Path2.OriginPipeline` | Explicit price bundle, preparation/decision coefficients and unit polynomial identities |
| [`Path2.ConcreteInputDecision`](../Lean/Path2/ConcreteInputDecision.lean) | `Path2.ConcreteInputPrices`, `Path2.DenseInputTable`, `Path2.InputCompiler` | Actual formula/model/label preparation, same-result original ATL correctness and uniform aggregate source counter |

