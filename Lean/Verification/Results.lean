import Path2

/-!
# Model-checking results

Each signature is followed by its axiom dependencies. The verification script checks
the reports against the inventory in `docs/EXPECTED_AXIOMS.json`.
-/

/-! ## Priorities, formula ranks and stabilization -/

#check Path2.rejectionBit_le_one
#print axioms Path2.rejectionBit_le_one

#check Path2.priority_bound
#print axioms Path2.priority_bound

#check Path2.priority_even_iff_mark
#print axioms Path2.priority_even_iff_mark

#check Path2.priority_nondecreasing
#print axioms Path2.priority_nondecreasing

#check Path2.priority_cap_shift
#print axioms Path2.priority_cap_shift

#check Path2.playwise_recolouring
#print axioms Path2.playwise_recolouring

#check Path2.CompilerColouring.acceptingFlag_spec
#print axioms Path2.CompilerColouring.acceptingFlag_spec

#check Path2.CompilerColouring.indexedFlag_spec
#print axioms Path2.CompilerColouring.indexedFlag_spec

#check Path2.CompilerColouring.finite_rankedStep
#print axioms Path2.CompilerColouring.finite_rankedStep

#check Path2.CompilerColouring.compiled_priority_bound
#print axioms Path2.CompilerColouring.compiled_priority_bound

#check Path2.CompilerColouring.compiled_target_priority_nondecreasing
#print axioms Path2.CompilerColouring.compiled_target_priority_nondecreasing

#check Path2.CompilerColouring.compiled_configuration_even
#print axioms Path2.CompilerColouring.compiled_configuration_even

#check Path2.CompilerRank.rank_negate
#print axioms Path2.CompilerRank.rank_negate

#check Path2.CompilerRank.rank_le_nodeCount
#print axioms Path2.CompilerRank.rank_le_nodeCount

#check Path2.CompilerRank.delta_descent
#print axioms Path2.CompilerRank.delta_descent

#check Path2.CompilerRank.silent_strict
#print axioms Path2.CompilerRank.silent_strict

#check Path2.CompilerRank.candidate_rank_bound
#print axioms Path2.CompilerRank.candidate_rank_bound

#check Path2.CompilerRank.compiled_candidate_rank_bound
#print axioms Path2.CompilerRank.compiled_candidate_rank_bound

#check Path2.CompilerRank.occurs_map
#print axioms Path2.CompilerRank.occurs_map

#check Path2.CompilerRank.atomTarget_map
#print axioms Path2.CompilerRank.atomTarget_map

#check Path2.CompilerRank.strategic_map
#print axioms Path2.CompilerRank.strategic_map

#check Path2.CompilerRank.finite_target_descent
#print axioms Path2.CompilerRank.finite_target_descent

#check Path2.le_of_successive
#print axioms Path2.le_of_successive

#check Path2.eventually_constant_of_bounded_monotone
#print axioms Path2.eventually_constant_of_bounded_monotone

#check Path2.eventuallyEven_iff_infinitelyOften_even
#print axioms Path2.eventuallyEven_iff_infinitelyOften_even

#check Path2.infinitelyOften_iff_of_bounded_past
#print axioms Path2.infinitelyOften_iff_of_bounded_past

/-! ## Occurrence ranks and the origin-tagged arena -/

#check Path2.ProgramRank.occurs_iff_mem_atoms
#print axioms Path2.ProgramRank.occurs_iff_mem_atoms

#check Path2.ProgramRank.programFlag_spec
#print axioms Path2.ProgramRank.programFlag_spec

#check Path2.ProgramRank.support_atom_occurs
#print axioms Path2.ProgramRank.support_atom_occurs

#check Path2.ProgramRank.support_atom_occurs_programACG
#print axioms Path2.ProgramRank.support_atom_occurs_programACG

#check Path2.ProgramRank.support_atom_label_descent
#print axioms Path2.ProgramRank.support_atom_label_descent

#check Path2.ProgramRank.program_ranked_step_of_support
#print axioms Path2.ProgramRank.program_ranked_step_of_support

#check Path2.ProgramRank.program_silent_strict
#print axioms Path2.ProgramRank.program_silent_strict

#check Path2.ProgramRank.compiled_program_rank_bound
#print axioms Path2.ProgramRank.compiled_program_rank_bound

#check Path2.OriginArena.edge_source_valid
#print axioms Path2.OriginArena.edge_source_valid

#check Path2.OriginArena.edge_target_valid
#print axioms Path2.OriginArena.edge_target_valid

#check Path2.OriginArena.valid_has_successor
#print axioms Path2.OriginArena.valid_has_successor

#check Path2.OriginArena.edge_ranked
#print axioms Path2.OriginArena.edge_ranked

#check Path2.OriginArena.original_lifted
#print axioms Path2.OriginArena.original_lifted

#check Path2.OriginArena.edge_into_support
#print axioms Path2.OriginArena.edge_into_support

#check Path2.OriginArena.edge_into_atom
#print axioms Path2.OriginArena.edge_into_atom

#check Path2.OriginArena.edge_into_boxChoice
#print axioms Path2.OriginArena.edge_into_boxChoice

#check Path2.OriginArena.edge_into_diaChoice
#print axioms Path2.OriginArena.edge_into_diaChoice

#check Path2.OriginArena.marked_has_bounded_past
#print axioms Path2.OriginArena.marked_has_bounded_past

#check Path2.OriginArena.playwise_recolouring_origin
#print axioms Path2.OriginArena.playwise_recolouring_origin

#check Path2.OriginArena.compiled_playwise_recolouring
#print axioms Path2.OriginArena.compiled_playwise_recolouring

#check Path2.OriginArena.Projection.owner_erase
#print axioms Path2.OriginArena.Projection.owner_erase

#check Path2.OriginArena.Projection.originalMark_erase_buchi
#print axioms Path2.OriginArena.Projection.originalMark_erase_buchi

#check Path2.OriginArena.Projection.edge_erase
#print axioms Path2.OriginArena.Projection.edge_erase

#check Path2.OriginArena.Projection.successor_lift
#print axioms Path2.OriginArena.Projection.successor_lift

/-! ## Strategy transport and weak acceptance -/

#check Path2.OriginGame.eraseValid_owner
#print axioms Path2.OriginGame.eraseValid_owner

#check Path2.OriginGame.eraseValid_rej
#print axioms Path2.OriginGame.eraseValid_rej

#check Path2.OriginGame.eraseValid_edge
#print axioms Path2.OriginGame.eraseValid_edge

#check Path2.OriginGame.eraseValid_buchi
#print axioms Path2.OriginGame.eraseValid_buchi

#check Path2.OriginGame.lift_shared_edge
#print axioms Path2.OriginGame.lift_shared_edge

#check Path2.OriginGame.liftSharedStrategyOf_spec
#print axioms Path2.OriginGame.liftSharedStrategyOf_spec

#check Path2.OriginGame.liftSharedStrategyOf_valid
#print axioms Path2.OriginGame.liftSharedStrategyOf_valid

#check Path2.OriginGame.erase_play_valid
#print axioms Path2.OriginGame.erase_play_valid

#check Path2.OriginGame.erase_play_buchi_iff
#print axioms Path2.OriginGame.erase_play_buchi_iff

#check Path2.OriginGame.shared_win_implies_origin_win
#print axioms Path2.OriginGame.shared_win_implies_origin_win

#check Path2.OriginGame.shared_finitely_branching
#print axioms Path2.OriginGame.shared_finitely_branching

#check Path2.OriginGame.projectChoose_eq
#print axioms Path2.OriginGame.projectChoose_eq

#check Path2.OriginGame.projectChoose_legal
#print axioms Path2.OriginGame.projectChoose_legal

#check Path2.OriginGame.projectStep_acc
#print axioms Path2.OriginGame.projectStep_acc

#check Path2.OriginGame.projectStep_rej_spec
#print axioms Path2.OriginGame.projectStep_rej_spec

#check Path2.OriginGame.projectHistoryStrategy_valid
#print axioms Path2.OriginGame.projectHistoryStrategy_valid

#check Path2.OriginGame.projected_memory_relation
#print axioms Path2.OriginGame.projected_memory_relation

#check Path2.OriginGame.projected_trace_consistent
#print axioms Path2.OriginGame.projected_trace_consistent

#check Path2.OriginGame.origin_win_implies_shared_history
#print axioms Path2.OriginGame.origin_win_implies_shared_history

#check Path2.OriginGame.origin_win_implies_shared_win
#print axioms Path2.OriginGame.origin_win_implies_shared_win

#check Path2.OriginGame.origin_shared_win_iff
#print axioms Path2.OriginGame.origin_shared_win_iff

#check Path2.OriginWeakGame.origin_priority_bound
#print axioms Path2.OriginWeakGame.origin_priority_bound

#check Path2.OriginWeakGame.origin_priority_nondecreasing
#print axioms Path2.OriginWeakGame.origin_priority_nondecreasing

#check Path2.OriginWeakGame.legal_play_priority_stabilizes
#print axioms Path2.OriginWeakGame.legal_play_priority_stabilizes

#check Path2.OriginWeakGame.origin_objective_iff_weak
#print axioms Path2.OriginWeakGame.origin_objective_iff_weak

#check Path2.OriginWeakGame.winningStrategyAcc_iff
#print axioms Path2.OriginWeakGame.winningStrategyAcc_iff

#check Path2.OriginWeakGame.winningStrategyRej_iff
#print axioms Path2.OriginWeakGame.winningStrategyRej_iff

#check Path2.OriginWeakGame.historyWinningStrategyAcc_iff
#print axioms Path2.OriginWeakGame.historyWinningStrategyAcc_iff

#check Path2.OriginWeakGame.historyWinningStrategyRej_iff
#print axioms Path2.OriginWeakGame.historyWinningStrategyRej_iff

#check Path2.OriginWeakGame.origin_buchi_win_iff_weak_win
#print axioms Path2.OriginWeakGame.origin_buchi_win_iff_weak_win

#check Path2.OriginWeakGame.origin_buchi_rej_iff_weak_rej
#print axioms Path2.OriginWeakGame.origin_buchi_rej_iff_weak_rej

#check Path2.OriginWeakGame.compiled_origin_buchi_win_iff_weak_win
#print axioms Path2.OriginWeakGame.compiled_origin_buchi_win_iff_weak_win

#check Path2.OriginWeakGame.compiled_origin_buchi_rej_iff_weak_rej
#print axioms Path2.OriginWeakGame.compiled_origin_buchi_rej_iff_weak_rej

#check Path2.OriginWeakGame.compiled_priority_bound
#print axioms Path2.OriginWeakGame.compiled_priority_bound

#check Path2.OriginWeakGame.compiled_priority_nondecreasing
#print axioms Path2.OriginWeakGame.compiled_priority_nondecreasing

#check Path2.OriginWeakGame.compiled_shared_buchi_win_iff_weak_win
#print axioms Path2.OriginWeakGame.compiled_shared_buchi_win_iff_weak_win

#check Path2.SharedIndexedGame.vertexAt_indexOf
#print axioms Path2.SharedIndexedGame.vertexAt_indexOf

#check Path2.SharedIndexedGame.indexOf_vertexAt
#print axioms Path2.SharedIndexedGame.indexOf_vertexAt

#check Path2.SharedIndexedGame.indexed_owner_iff
#print axioms Path2.SharedIndexedGame.indexed_owner_iff

#check Path2.SharedIndexedGame.indexed_edge_iff
#print axioms Path2.SharedIndexedGame.indexed_edge_iff

#check Path2.SharedIndexedGame.indexed_buchi_iff
#print axioms Path2.SharedIndexedGame.indexed_buchi_iff

#check Path2.SharedIndexedGame.indexed_play_buchi_iff
#print axioms Path2.SharedIndexedGame.indexed_play_buchi_iff

#check Path2.SharedIndexedGame.restrictStrategy_spec
#print axioms Path2.SharedIndexedGame.restrictStrategy_spec

#check Path2.SharedIndexedGame.restrictStrategy_valid
#print axioms Path2.SharedIndexedGame.restrictStrategy_valid

#check Path2.SharedIndexedGame.shared_win_implies_indexed_win
#print axioms Path2.SharedIndexedGame.shared_win_implies_indexed_win

#check Path2.SharedIndexedGame.extendStrategy_valid
#print axioms Path2.SharedIndexedGame.extendStrategy_valid

#check Path2.SharedIndexedGame.shared_play_mem
#print axioms Path2.SharedIndexedGame.shared_play_mem

#check Path2.SharedIndexedGame.indexed_win_implies_shared_win
#print axioms Path2.SharedIndexedGame.indexed_win_implies_shared_win

#check Path2.SharedIndexedGame.indexed_shared_win_iff
#print axioms Path2.SharedIndexedGame.indexed_shared_win_iff

#check Path2.SharedIndexedGame.indexed_win_iff_semantic
#print axioms Path2.SharedIndexedGame.indexed_win_iff_semantic

#check Path2.SharedIndexedGame.shared_initial_win_iff_accepts
#print axioms Path2.SharedIndexedGame.shared_initial_win_iff_accepts

#check Path2.WeakAcceptance.erase_initialOrigin
#print axioms Path2.WeakAcceptance.erase_initialOrigin

#check Path2.WeakAcceptance.compiled_weak_initial_iff_accepts
#print axioms Path2.WeakAcceptance.compiled_weak_initial_iff_accepts

#check Path2.WeakAcceptance.compiled_weak_initial_iff_models
#print axioms Path2.WeakAcceptance.compiled_weak_initial_iff_models

#check Path2.WeakAcceptance.atl_weak_initial_iff_models
#print axioms Path2.WeakAcceptance.atl_weak_initial_iff_models

/-! ## Enumeration and size bounds -/

#check Path2.OriginEnumeration.mem_supportAtoms
#print axioms Path2.OriginEnumeration.mem_supportAtoms

#check Path2.OriginEnumeration.stateBlock_mem_vertices
#print axioms Path2.OriginEnumeration.stateBlock_mem_vertices

#check Path2.OriginEnumeration.supportBlock_mem_vertices
#print axioms Path2.OriginEnumeration.supportBlock_mem_vertices

#check Path2.OriginEnumeration.atomBlock_mem_vertices
#print axioms Path2.OriginEnumeration.atomBlock_mem_vertices

#check Path2.OriginEnumeration.mem_vertices_of_valid
#print axioms Path2.OriginEnumeration.mem_vertices_of_valid

#check Path2.OriginEnumeration.choiceVertices_valid
#print axioms Path2.OriginEnumeration.choiceVertices_valid

#check Path2.OriginEnumeration.valid_of_mem_vertices
#print axioms Path2.OriginEnumeration.valid_of_mem_vertices

#check Path2.OriginEnumeration.mem_vertices_iff_valid
#print axioms Path2.OriginEnumeration.mem_vertices_iff_valid

#check Path2.OriginEnumeration.valid_vertices_finite
#print axioms Path2.OriginEnumeration.valid_vertices_finite

#check Path2.OriginEnumeration.edge_mem_successorList
#print axioms Path2.OriginEnumeration.edge_mem_successorList

#check Path2.OriginEnumeration.successorList_edge
#print axioms Path2.OriginEnumeration.successorList_edge

#check Path2.OriginEnumeration.mem_successorList_iff_edge
#print axioms Path2.OriginEnumeration.mem_successorList_iff_edge

#check Path2.OriginEnumeration.successors_closed
#print axioms Path2.OriginEnumeration.successors_closed

#check Path2.OriginEnumeration.mem_edges_iff
#print axioms Path2.OriginEnumeration.mem_edges_iff

#check Path2.OriginEnumeration.successorList_total
#print axioms Path2.OriginEnumeration.successorList_total

#check Path2.OriginSize.listWeight_one
#print axioms Path2.OriginSize.listWeight_one

#check Path2.OriginSize.listWeight_append
#print axioms Path2.OriginSize.listWeight_append

#check Path2.OriginSize.sum_map_mul
#print axioms Path2.OriginSize.sum_map_mul

#check Path2.OriginSize.listWeight_flatMap_le
#print axioms Path2.OriginSize.listWeight_flatMap_le

#check Path2.OriginSize.listWeight_flatMap_const_le
#print axioms Path2.OriginSize.listWeight_flatMap_const_le

#check Path2.OriginSize.flatMap_length_le
#print axioms Path2.OriginSize.flatMap_length_le

#check Path2.OriginSize.supportAtoms_length_le
#print axioms Path2.OriginSize.supportAtoms_length_le

#check Path2.OriginSize.moves_length_le_joint
#print axioms Path2.OriginSize.moves_length_le_joint

#check Path2.OriginSize.choiceVertices_length_le
#print axioms Path2.OriginSize.choiceVertices_length_le

#check Path2.OriginSize.atomBlock_length_le
#print axioms Path2.OriginSize.atomBlock_length_le

#check Path2.OriginSize.supportBlock_length_le
#print axioms Path2.OriginSize.supportBlock_length_le

#check Path2.OriginSize.stateBlock_length_le
#print axioms Path2.OriginSize.stateBlock_length_le

#check Path2.OriginSize.vertices_weight_bound
#print axioms Path2.OriginSize.vertices_weight_bound

#check Path2.OriginSize.vertices_length_le
#print axioms Path2.OriginSize.vertices_length_le

#check Path2.OriginSize.rowMass_cons
#print axioms Path2.OriginSize.rowMass_cons

#check Path2.OriginSize.atomBlock_mass_le
#print axioms Path2.OriginSize.atomBlock_mass_le

#check Path2.OriginSize.supportBlock_mass_le
#print axioms Path2.OriginSize.supportBlock_mass_le

#check Path2.OriginSize.stateBlock_mass_le
#print axioms Path2.OriginSize.stateBlock_mass_le

#check Path2.OriginSize.edges_length_eq_mass
#print axioms Path2.OriginSize.edges_length_eq_mass

#check Path2.OriginSize.edges_length_le
#print axioms Path2.OriginSize.edges_length_le

#check Path2.OriginSize.compiled_vertices_length_le
#print axioms Path2.OriginSize.compiled_vertices_length_le

#check Path2.OriginSize.compiled_edges_length_le
#print axioms Path2.OriginSize.compiled_edges_length_le

/-! ## Indexed programs and canonical positions -/

#check Path2.IndexedProgram.packRowsTimed_size
#print axioms Path2.IndexedProgram.packRowsTimed_size

#check Path2.IndexedProgram.packRowsTimed_lookup
#print axioms Path2.IndexedProgram.packRowsTimed_lookup

#check Path2.IndexedProgram.packRowsTimed_cost
#print axioms Path2.IndexedProgram.packRowsTimed_cost

#check Path2.IndexedProgram.packRowsTimed_size_le_capacity
#print axioms Path2.IndexedProgram.packRowsTimed_size_le_capacity

#check Path2.IndexedProgram.prepareTimed_cost
#print axioms Path2.IndexedProgram.prepareTimed_cost

#check Path2.IndexedProgram.prepareTimed_compiled_bound
#print axioms Path2.IndexedProgram.prepareTimed_compiled_bound

#check Path2.IndexedProgram.base_eq
#print axioms Path2.IndexedProgram.base_eq

#check Path2.IndexedProgram.node_eq
#print axioms Path2.IndexedProgram.node_eq

#check Path2.IndexedProgram.schema_eq
#print axioms Path2.IndexedProgram.schema_eq

#check Path2.IndexedProgram.accepting_eq
#print axioms Path2.IndexedProgram.accepting_eq

#check Path2.IndexedProgram.nodeTimed_value
#print axioms Path2.IndexedProgram.nodeTimed_value

#check Path2.IndexedProgram.nodeTimed_cost
#print axioms Path2.IndexedProgram.nodeTimed_cost

#check Path2.IndexedProgram.schemaTimed_value
#print axioms Path2.IndexedProgram.schemaTimed_value

#check Path2.IndexedProgram.schemaTimed_cost
#print axioms Path2.IndexedProgram.schemaTimed_cost

#check Path2.IndexedSupports.supportTimed_value
#print axioms Path2.IndexedSupports.supportTimed_value

#check Path2.IndexedSupports.supportTimed_bound
#print axioms Path2.IndexedSupports.supportTimed_bound

#check Path2.IndexedSupports.supportTimed_mem_iff
#print axioms Path2.IndexedSupports.supportTimed_mem_iff

#check Path2.IndexedSupports.queryRowsTimed_value
#print axioms Path2.IndexedSupports.queryRowsTimed_value

#check Path2.IndexedSupports.queryRowsTimed_bound
#print axioms Path2.IndexedSupports.queryRowsTimed_bound

#check Path2.IndexedSupports.prepareAndQueryTimed_value
#print axioms Path2.IndexedSupports.prepareAndQueryTimed_value

#check Path2.IndexedSupports.prepareAndQueryTimed_bound
#print axioms Path2.IndexedSupports.prepareAndQueryTimed_bound

#check Path2.IndexedSupports.compiled_prepareAndQueryTimed_bound
#print axioms Path2.IndexedSupports.compiled_prepareAndQueryTimed_bound

#check Path2.PreparedOrigin.absorb_constant
#print axioms Path2.PreparedOrigin.absorb_constant

#check Path2.PreparedOrigin.flatMap_weighted_cost
#print axioms Path2.PreparedOrigin.flatMap_weighted_cost

#check Path2.PreparedOrigin.flatMap_weighted_length
#print axioms Path2.PreparedOrigin.flatMap_weighted_length

#check Path2.PreparedOrigin.schemaAtomsTimed_value
#print axioms Path2.PreparedOrigin.schemaAtomsTimed_value

#check Path2.PreparedOrigin.schemaAtomsTimed_emit_bound
#print axioms Path2.PreparedOrigin.schemaAtomsTimed_emit_bound

#check Path2.PreparedOrigin.atomsTimed_value
#print axioms Path2.PreparedOrigin.atomsTimed_value

#check Path2.PreparedOrigin.atomsTimed_bound
#print axioms Path2.PreparedOrigin.atomsTimed_bound

#check Path2.PreparedOrigin.atomsTimed_length
#print axioms Path2.PreparedOrigin.atomsTimed_length

#check Path2.PreparedOrigin.choiceTimed_value
#print axioms Path2.PreparedOrigin.choiceTimed_value

#check Path2.PreparedOrigin.choiceTimed_bound
#print axioms Path2.PreparedOrigin.choiceTimed_bound

#check Path2.PreparedOrigin.atomBlockTimed_value
#print axioms Path2.PreparedOrigin.atomBlockTimed_value

#check Path2.PreparedOrigin.atomBlockTimed_bound
#print axioms Path2.PreparedOrigin.atomBlockTimed_bound

#check Path2.PreparedOrigin.supportBlockTimed_value
#print axioms Path2.PreparedOrigin.supportBlockTimed_value

#check Path2.PreparedOrigin.supportBlockTimed_bound
#print axioms Path2.PreparedOrigin.supportBlockTimed_bound

#check Path2.PreparedOrigin.stateBlockTimed_value
#print axioms Path2.PreparedOrigin.stateBlockTimed_value

#check Path2.PreparedOrigin.stateBlockTimed_bound
#print axioms Path2.PreparedOrigin.stateBlockTimed_bound

#check Path2.PreparedOrigin.stateFamilyTimed_length
#print axioms Path2.PreparedOrigin.stateFamilyTimed_length

#check Path2.PreparedOrigin.stateFamilyTimed_bound
#print axioms Path2.PreparedOrigin.stateFamilyTimed_bound

#check Path2.PreparedOrigin.familiesTimed_length
#print axioms Path2.PreparedOrigin.familiesTimed_length

#check Path2.PreparedOrigin.familiesTimed_bound
#print axioms Path2.PreparedOrigin.familiesTimed_bound

#check Path2.PreparedOrigin.verticesTimed_value
#print axioms Path2.PreparedOrigin.verticesTimed_value

#check Path2.PreparedOrigin.verticesTimed_bound
#print axioms Path2.PreparedOrigin.verticesTimed_bound

#check Path2.PreparedOrigin.compiled_verticesTimed_bound
#print axioms Path2.PreparedOrigin.compiled_verticesTimed_bound

#check Path2.PreparedOrigin.mem_verticesTimed_iff_valid
#print axioms Path2.PreparedOrigin.mem_verticesTimed_iff_valid

#check Path2.PreparedOrigin.successorPrepared_value
#print axioms Path2.PreparedOrigin.successorPrepared_value

#check Path2.PreparedOrigin.mem_successorPrepared_iff_edge
#print axioms Path2.PreparedOrigin.mem_successorPrepared_iff_edge

#check Path2.OriginOccurrenceIndex.numberFromTimed_erase
#print axioms Path2.OriginOccurrenceIndex.numberFromTimed_erase

#check Path2.OriginOccurrenceIndex.numberFromTimed_length
#print axioms Path2.OriginOccurrenceIndex.numberFromTimed_length

#check Path2.OriginOccurrenceIndex.numberFromTimed_cost
#print axioms Path2.OriginOccurrenceIndex.numberFromTimed_cost

#check Path2.OriginOccurrenceIndex.numberFromTimed_getElem
#print axioms Path2.OriginOccurrenceIndex.numberFromTimed_getElem

#check Path2.OriginOccurrenceIndex.address_bounds
#print axioms Path2.OriginOccurrenceIndex.address_bounds

#check Path2.OriginOccurrenceIndex.address_injective
#print axioms Path2.OriginOccurrenceIndex.address_injective

#check Path2.OriginOccurrenceIndex.address_disjoint
#print axioms Path2.OriginOccurrenceIndex.address_disjoint

#check Path2.OriginOccurrenceIndex.numberFromTimed_at
#print axioms Path2.OriginOccurrenceIndex.numberFromTimed_at

#check Path2.OriginOccurrenceIndex.numberedVerticesTimed_erase
#print axioms Path2.OriginOccurrenceIndex.numberedVerticesTimed_erase

#check Path2.OriginOccurrenceIndex.numberedVerticesTimed_at
#print axioms Path2.OriginOccurrenceIndex.numberedVerticesTimed_at

#check Path2.OriginOccurrenceIndex.numberedVerticesTimed_bound
#print axioms Path2.OriginOccurrenceIndex.numberedVerticesTimed_bound

#check Path2.OriginOccurrenceIndex.compiled_numberedVerticesTimed_bound
#print axioms Path2.OriginOccurrenceIndex.compiled_numberedVerticesTimed_bound

#check Path2.OriginOccurrenceIndex.one_le_moveVolume
#print axioms Path2.OriginOccurrenceIndex.one_le_moveVolume

#check Path2.OriginOccurrenceIndex.compiled_numberedVerticesTimed_linear
#print axioms Path2.OriginOccurrenceIndex.compiled_numberedVerticesTimed_linear

#check Path2.LocalUnique.mem_unique
#print axioms Path2.LocalUnique.mem_unique

#check Path2.LocalUnique.unique_nodup
#print axioms Path2.LocalUnique.unique_nodup

#check Path2.LocalUnique.unique_length_le
#print axioms Path2.LocalUnique.unique_length_le

#check Path2.LocalUnique.uniqueTimed_value
#print axioms Path2.LocalUnique.uniqueTimed_value

#check Path2.LocalUnique.uniqueTimed_bound
#print axioms Path2.LocalUnique.uniqueTimed_bound

#check Path2.LocalUnique.uniqueTimed_bounded_length
#print axioms Path2.LocalUnique.uniqueTimed_bounded_length

#check Path2.LocalUnique.nodup_map_of_injective
#print axioms Path2.LocalUnique.nodup_map_of_injective

#check Path2.LocalUnique.nodup_flatMap_of_tag
#print axioms Path2.LocalUnique.nodup_flatMap_of_tag

#check Path2.OriginCanonical.supports_length_le
#print axioms Path2.OriginCanonical.supports_length_le

#check Path2.OriginCanonical.atoms_length_le
#print axioms Path2.OriginCanonical.atoms_length_le

#check Path2.OriginCanonical.mem_supportBlock
#print axioms Path2.OriginCanonical.mem_supportBlock

#check Path2.OriginCanonical.mem_stateBlock
#print axioms Path2.OriginCanonical.mem_stateBlock

#check Path2.OriginCanonical.mem_vertices
#print axioms Path2.OriginCanonical.mem_vertices

#check Path2.OriginCanonical.mem_vertices_iff_valid
#print axioms Path2.OriginCanonical.mem_vertices_iff_valid

#check Path2.OriginCanonical.choice_tags
#print axioms Path2.OriginCanonical.choice_tags

#check Path2.OriginCanonical.atomBlock_tags
#print axioms Path2.OriginCanonical.atomBlock_tags

#check Path2.OriginCanonical.supportBlock_tags
#print axioms Path2.OriginCanonical.supportBlock_tags

#check Path2.OriginCanonical.stateBlock_tag
#print axioms Path2.OriginCanonical.stateBlock_tag

#check Path2.OriginCanonical.choiceVertices_nodup
#print axioms Path2.OriginCanonical.choiceVertices_nodup

#check Path2.OriginCanonical.atomBlock_nodup
#print axioms Path2.OriginCanonical.atomBlock_nodup

#check Path2.OriginCanonical.supportBlock_nodup
#print axioms Path2.OriginCanonical.supportBlock_nodup

#check Path2.OriginCanonical.stateBlock_nodup
#print axioms Path2.OriginCanonical.stateBlock_nodup

#check Path2.OriginCanonical.programStateList_nodup
#print axioms Path2.OriginCanonical.programStateList_nodup

#check Path2.OriginCanonical.stateFamily_nodup
#print axioms Path2.OriginCanonical.stateFamily_nodup

#check Path2.OriginCanonical.vertices_nodup
#print axioms Path2.OriginCanonical.vertices_nodup

#check Path2.OriginCanonical.successors_closed
#print axioms Path2.OriginCanonical.successors_closed

#check Path2.OriginCanonical.mem_edges_iff
#print axioms Path2.OriginCanonical.mem_edges_iff

#check Path2.CanonicalConstruction.supportBlockTimed_value
#print axioms Path2.CanonicalConstruction.supportBlockTimed_value

#check Path2.CanonicalConstruction.supportBlockTimed_length
#print axioms Path2.CanonicalConstruction.supportBlockTimed_length

#check Path2.CanonicalConstruction.supportBlockTimed_bound
#print axioms Path2.CanonicalConstruction.supportBlockTimed_bound

#check Path2.CanonicalConstruction.stateBlockTimed_value
#print axioms Path2.CanonicalConstruction.stateBlockTimed_value

#check Path2.CanonicalConstruction.stateBlockTimed_length
#print axioms Path2.CanonicalConstruction.stateBlockTimed_length

#check Path2.CanonicalConstruction.stateBlockTimed_bound
#print axioms Path2.CanonicalConstruction.stateBlockTimed_bound

#check Path2.CanonicalConstruction.familyTimed_length
#print axioms Path2.CanonicalConstruction.familyTimed_length

#check Path2.CanonicalConstruction.familyTimed_bound
#print axioms Path2.CanonicalConstruction.familyTimed_bound

#check Path2.CanonicalConstruction.familiesTimed_length
#print axioms Path2.CanonicalConstruction.familiesTimed_length

#check Path2.CanonicalConstruction.familiesTimed_bound
#print axioms Path2.CanonicalConstruction.familiesTimed_bound

#check Path2.CanonicalConstruction.verticesTimed_value
#print axioms Path2.CanonicalConstruction.verticesTimed_value

#check Path2.CanonicalConstruction.verticesTimed_length
#print axioms Path2.CanonicalConstruction.verticesTimed_length

#check Path2.CanonicalConstruction.verticesTimed_bound
#print axioms Path2.CanonicalConstruction.verticesTimed_bound

#check Path2.CanonicalConstruction.compiled_verticesTimed_linear
#print axioms Path2.CanonicalConstruction.compiled_verticesTimed_linear

#check Path2.CanonicalIndex.decode_injective
#print axioms Path2.CanonicalIndex.decode_injective

#check Path2.CanonicalIndex.decode_surjective
#print axioms Path2.CanonicalIndex.decode_surjective

#check Path2.CanonicalIndex.decode_bijective
#print axioms Path2.CanonicalIndex.decode_bijective

#check Path2.CanonicalIndex.edge_destination_unique
#print axioms Path2.CanonicalIndex.edge_destination_unique

#check Path2.CanonicalIndex.numberedVerticesTimed_erase
#print axioms Path2.CanonicalIndex.numberedVerticesTimed_erase

#check Path2.CanonicalIndex.numberedVerticesTimed_bound
#print axioms Path2.CanonicalIndex.numberedVerticesTimed_bound

#check Path2.CanonicalIndex.compiled_numberedVerticesTimed_linear
#print axioms Path2.CanonicalIndex.compiled_numberedVerticesTimed_linear

#check Path2.CanonicalIndex.programSlot_lt
#print axioms Path2.CanonicalIndex.programSlot_lt

#check Path2.CanonicalIndex.programSlot_injective
#print axioms Path2.CanonicalIndex.programSlot_injective

#check Path2.CanonicalIndex.blockSlot_lt
#print axioms Path2.CanonicalIndex.blockSlot_lt

#check Path2.CanonicalIndex.blockSlot_injective
#print axioms Path2.CanonicalIndex.blockSlot_injective

/-! ## Directories and parent offsets -/

#check Path2.PositionDirectory.read_empty
#print axioms Path2.PositionDirectory.read_empty

#check Path2.PositionDirectory.read_write
#print axioms Path2.PositionDirectory.read_write

#check Path2.PositionDirectory.read_writeOption
#print axioms Path2.PositionDirectory.read_writeOption

#check Path2.PositionDirectory.scanTimed_cost
#print axioms Path2.PositionDirectory.scanTimed_cost

#check Path2.PositionDirectory.scanTimed_read_absent
#print axioms Path2.PositionDirectory.scanTimed_read_absent

#check Path2.PositionDirectory.scanTimed_read_at
#print axioms Path2.PositionDirectory.scanTimed_read_at

#check Path2.PositionDirectory.prepareTimed_cost
#print axioms Path2.PositionDirectory.prepareTimed_cost

#check Path2.PositionDirectory.prepareTimed_read_at
#print axioms Path2.PositionDirectory.prepareTimed_read_at

#check Path2.PositionDirectory.prepareTimed_read_absent
#print axioms Path2.PositionDirectory.prepareTimed_read_absent

#check Path2.OriginStateDirectory.vertexKey_some
#print axioms Path2.OriginStateDirectory.vertexKey_some

#check Path2.OriginStateDirectory.vertexKey_reflects
#print axioms Path2.OriginStateDirectory.vertexKey_reflects

#check Path2.OriginStateDirectory.states_length
#print axioms Path2.OriginStateDirectory.states_length

#check Path2.OriginStateDirectory.state_count_le_volume
#print axioms Path2.OriginStateDirectory.state_count_le_volume

#check Path2.OriginStateDirectory.compiled_directory_cells_bound
#print axioms Path2.OriginStateDirectory.compiled_directory_cells_bound

#check Path2.OriginStateDirectory.directory_lookup_spec
#print axioms Path2.OriginStateDirectory.directory_lookup_spec

#check Path2.OriginStateDirectory.prepareTimed_vertices
#print axioms Path2.OriginStateDirectory.prepareTimed_vertices

#check Path2.OriginStateDirectory.prepareTimed_directory_size
#print axioms Path2.OriginStateDirectory.prepareTimed_directory_size

#check Path2.OriginStateDirectory.stateOffset_spec
#print axioms Path2.OriginStateDirectory.stateOffset_spec

#check Path2.OriginStateDirectory.stateIndex_decode
#print axioms Path2.OriginStateDirectory.stateIndex_decode

#check Path2.OriginStateDirectory.queryTimed_decode
#print axioms Path2.OriginStateDirectory.queryTimed_decode

#check Path2.OriginStateDirectory.queryTimed_cost
#print axioms Path2.OriginStateDirectory.queryTimed_cost

#check Path2.OriginStateDirectory.prepareTimed_bound
#print axioms Path2.OriginStateDirectory.prepareTimed_bound

#check Path2.OriginStateDirectory.compiled_prepareTimed_linear
#print axioms Path2.OriginStateDirectory.compiled_prepareTimed_linear

#check Path2.ParentOffsets.parent_map
#print axioms Path2.ParentOffsets.parent_map

#check Path2.ParentOffsets.enter_map
#print axioms Path2.ParentOffsets.enter_map

#check Path2.ParentOffsets.finish_append
#print axioms Path2.ParentOffsets.finish_append

#check Path2.ParentOffsets.follows_append
#print axioms Path2.ParentOffsets.follows_append

#check Path2.ParentOffsets.follows_flatMap
#print axioms Path2.ParentOffsets.follows_flatMap

#check Path2.ParentOffsets.scanTimed_erase
#print axioms Path2.ParentOffsets.scanTimed_erase

#check Path2.ParentOffsets.scanTimed_length
#print axioms Path2.ParentOffsets.scanTimed_length

#check Path2.ParentOffsets.scanTimed_cost
#print axioms Path2.ParentOffsets.scanTimed_cost

#check Path2.ParentOffsets.scanTimed_parents
#print axioms Path2.ParentOffsets.scanTimed_parents

#check Path2.ParentOffsets.sound_empty
#print axioms Path2.ParentOffsets.sound_empty

#check Path2.ParentOffsets.sound_enter
#print axioms Path2.ParentOffsets.sound_enter

#check Path2.ParentOffsets.scanTimed_sound
#print axioms Path2.ParentOffsets.scanTimed_sound

#check Path2.OriginParentOffsets.choices_follow
#print axioms Path2.OriginParentOffsets.choices_follow

#check Path2.OriginParentOffsets.atomBlock_follows
#print axioms Path2.OriginParentOffsets.atomBlock_follows

#check Path2.OriginParentOffsets.supportBlock_follows
#print axioms Path2.OriginParentOffsets.supportBlock_follows

#check Path2.OriginParentOffsets.stateBlock_follows
#print axioms Path2.OriginParentOffsets.stateBlock_follows

#check Path2.OriginParentOffsets.vertices_follow
#print axioms Path2.OriginParentOffsets.vertices_follow

#check Path2.OriginParentOffsets.parentVertex_edge
#print axioms Path2.OriginParentOffsets.parentVertex_edge

#check Path2.OriginParentOffsets.scan_parent_spec
#print axioms Path2.OriginParentOffsets.scan_parent_spec

#check Path2.OriginParentOffsets.prepareTimed_vertices
#print axioms Path2.OriginParentOffsets.prepareTimed_vertices

#check Path2.OriginParentOffsets.prepareTimed_entries
#print axioms Path2.OriginParentOffsets.prepareTimed_entries

#check Path2.OriginParentOffsets.prepareTimed_erase
#print axioms Path2.OriginParentOffsets.prepareTimed_erase

#check Path2.OriginParentOffsets.prepareTimed_parent_spec
#print axioms Path2.OriginParentOffsets.prepareTimed_parent_spec

#check Path2.OriginParentOffsets.prepareTimed_covers
#print axioms Path2.OriginParentOffsets.prepareTimed_covers

#check Path2.OriginParentOffsets.prepareTimed_auxiliary_complete
#print axioms Path2.OriginParentOffsets.prepareTimed_auxiliary_complete

#check Path2.OriginParentOffsets.prepareTimed_bound
#print axioms Path2.OriginParentOffsets.prepareTimed_bound

#check Path2.OriginParentOffsets.compiled_prepareTimed_linear
#print axioms Path2.OriginParentOffsets.compiled_prepareTimed_linear

/-! ## Edges and adjacency arrays -/

#check Path2.OriginEdgeMass.supportBlock_mass
#print axioms Path2.OriginEdgeMass.supportBlock_mass

#check Path2.OriginEdgeMass.stateBlock_mass
#print axioms Path2.OriginEdgeMass.stateBlock_mass

#check Path2.OriginEdgeMass.vertices_mass
#print axioms Path2.OriginEdgeMass.vertices_mass

#check Path2.OriginEdgeTargets.countTimed_value
#print axioms Path2.OriginEdgeTargets.countTimed_value

#check Path2.OriginEdgeTargets.countTimed_cost
#print axioms Path2.OriginEdgeTargets.countTimed_cost

#check Path2.OriginEdgeTargets.append_two_at
#print axioms Path2.OriginEdgeTargets.append_two_at

#check Path2.OriginEdgeTargets.lookup_unique
#print axioms Path2.OriginEdgeTargets.lookup_unique

#check Path2.OriginEdgeTargets.canonical_terminals
#print axioms Path2.OriginEdgeTargets.canonical_terminals

#check Path2.OriginEdgeTargets.terminalsTimed_cost
#print axioms Path2.OriginEdgeTargets.terminalsTimed_cost

#check Path2.OriginEdgeTargets.remaining_subset
#print axioms Path2.OriginEdgeTargets.remaining_subset

#check Path2.OriginEdgeTargets.edge_split
#print axioms Path2.OriginEdgeTargets.edge_split

#check Path2.OriginEdgeTargets.remaining_length_le
#print axioms Path2.OriginEdgeTargets.remaining_length_le

#check Path2.OriginEdgeTargets.successor_length_pos
#print axioms Path2.OriginEdgeTargets.successor_length_pos

#check Path2.OriginEdgeTargets.query_lookup
#print axioms Path2.OriginEdgeTargets.query_lookup

#check Path2.OriginEdgeTargets.responseTimed_cost
#print axioms Path2.OriginEdgeTargets.responseTimed_cost

#check Path2.OriginEdgeTargets.responseTimed_decode
#print axioms Path2.OriginEdgeTargets.responseTimed_decode

#check Path2.OriginEdgeTargets.remainingTimed_decode
#print axioms Path2.OriginEdgeTargets.remainingTimed_decode

#check Path2.OriginEdgeTargets.remainingTimed_length
#print axioms Path2.OriginEdgeTargets.remainingTimed_length

#check Path2.OriginEdgeTargets.remainingTimed_bound
#print axioms Path2.OriginEdgeTargets.remainingTimed_bound

#check Path2.OriginEdgeTargets.remainingTimed_sound
#print axioms Path2.OriginEdgeTargets.remainingTimed_sound

#check Path2.OriginEdgeTargets.remainingTimed_complete
#print axioms Path2.OriginEdgeTargets.remainingTimed_complete

#check Path2.OriginIndexedEdges.recordTimed_value
#print axioms Path2.OriginIndexedEdges.recordTimed_value

#check Path2.OriginIndexedEdges.recordTimed_bound
#print axioms Path2.OriginIndexedEdges.recordTimed_bound

#check Path2.OriginIndexedEdges.prepared_good
#print axioms Path2.OriginIndexedEdges.prepared_good

#check Path2.OriginIndexedEdges.entry_valid
#print axioms Path2.OriginIndexedEdges.entry_valid

#check Path2.OriginIndexedEdges.entries_cover
#print axioms Path2.OriginIndexedEdges.entries_cover

#check Path2.OriginIndexedEdges.recordTimed_sound
#print axioms Path2.OriginIndexedEdges.recordTimed_sound

#check Path2.OriginIndexedEdges.records_complete
#print axioms Path2.OriginIndexedEdges.records_complete

#check Path2.OriginIndexedEdges.buildTimed_correspondence
#print axioms Path2.OriginIndexedEdges.buildTimed_correspondence

#check Path2.OriginIndexedEdges.buildTimed_bound
#print axioms Path2.OriginIndexedEdges.buildTimed_bound

#check Path2.OriginIndexedEdges.prepareTimed_vertices
#print axioms Path2.OriginIndexedEdges.prepareTimed_vertices

#check Path2.OriginIndexedEdges.prepareTimed_correspondence
#print axioms Path2.OriginIndexedEdges.prepareTimed_correspondence

#check Path2.OriginIndexedEdges.prepareTimed_endpoints
#print axioms Path2.OriginIndexedEdges.prepareTimed_endpoints

#check Path2.OriginIndexedEdges.prepareTimed_bound
#print axioms Path2.OriginIndexedEdges.prepareTimed_bound

#check Path2.OriginIndexedEdges.compiled_prepareTimed_linear
#print axioms Path2.OriginIndexedEdges.compiled_prepareTimed_linear

#check Path2.IndexedAdjacency.read_empty
#print axioms Path2.IndexedAdjacency.read_empty

#check Path2.IndexedAdjacency.read_push
#print axioms Path2.IndexedAdjacency.read_push

#check Path2.IndexedAdjacency.mem_push
#print axioms Path2.IndexedAdjacency.mem_push

#check Path2.IndexedAdjacency.scanTimed_cost
#print axioms Path2.IndexedAdjacency.scanTimed_cost

#check Path2.IndexedAdjacency.scanTimed_mem
#print axioms Path2.IndexedAdjacency.scanTimed_mem

#check Path2.IndexedAdjacency.prepareTimed_cost
#print axioms Path2.IndexedAdjacency.prepareTimed_cost

#check Path2.IndexedAdjacency.prepareTimed_mem
#print axioms Path2.IndexedAdjacency.prepareTimed_mem

#check Path2.IndexedAdjacency.prepareTimed_targets_bounded
#print axioms Path2.IndexedAdjacency.prepareTimed_targets_bounded

#check Path2.IndexedAdjacency.queryTimed_value
#print axioms Path2.IndexedAdjacency.queryTimed_value

#check Path2.IndexedAdjacency.queryTimed_cost
#print axioms Path2.IndexedAdjacency.queryTimed_cost

#check Path2.OriginAdjacency.record_length_le
#print axioms Path2.OriginAdjacency.record_length_le

#check Path2.OriginAdjacency.build_edges_length_le
#print axioms Path2.OriginAdjacency.build_edges_length_le

#check Path2.OriginAdjacency.edges_length_le
#print axioms Path2.OriginAdjacency.edges_length_le

#check Path2.OriginAdjacency.compiled_edges_length_le
#print axioms Path2.OriginAdjacency.compiled_edges_length_le

#check Path2.OriginAdjacency.prepared_edges_fit
#print axioms Path2.OriginAdjacency.prepared_edges_fit

#check Path2.OriginAdjacency.prepareTimed_vertices
#print axioms Path2.OriginAdjacency.prepareTimed_vertices

#check Path2.OriginAdjacency.prepareTimed_vertexCount
#print axioms Path2.OriginAdjacency.prepareTimed_vertexCount

#check Path2.OriginAdjacency.prepareTimed_rows_size
#print axioms Path2.OriginAdjacency.prepareTimed_rows_size

#check Path2.OriginAdjacency.prepareTimed_correspondence
#print axioms Path2.OriginAdjacency.prepareTimed_correspondence

#check Path2.OriginAdjacency.prepareTimed_targets_bounded
#print axioms Path2.OriginAdjacency.prepareTimed_targets_bounded

#check Path2.OriginAdjacency.prepareTimed_total
#print axioms Path2.OriginAdjacency.prepareTimed_total

#check Path2.OriginAdjacency.prepareTimed_query_correspondence
#print axioms Path2.OriginAdjacency.prepareTimed_query_correspondence

#check Path2.OriginAdjacency.prepareTimed_bound
#print axioms Path2.OriginAdjacency.prepareTimed_bound

#check Path2.OriginAdjacency.compiled_prepareTimed_linear
#print axioms Path2.OriginAdjacency.compiled_prepareTimed_linear

/-! ## Ranks, priorities and the constructed game -/

#check Path2.IndexedRank.evalCell_spec
#print axioms Path2.IndexedRank.evalCell_spec

#check Path2.IndexedRank.packTimed_size
#print axioms Path2.IndexedRank.packTimed_size

#check Path2.IndexedRank.packTimed_spec
#print axioms Path2.IndexedRank.packTimed_spec

#check Path2.IndexedRank.packTimed_cost
#print axioms Path2.IndexedRank.packTimed_cost

#check Path2.IndexedRank.prepareTimed_cost
#print axioms Path2.IndexedRank.prepareTimed_cost

#check Path2.IndexedRank.prepareTimed_compiled_bound
#print axioms Path2.IndexedRank.prepareTimed_compiled_bound

#check Path2.IndexedRank.query_spec
#print axioms Path2.IndexedRank.query_spec

#check Path2.IndexedRank.queryTimed_value
#print axioms Path2.IndexedRank.queryTimed_value

#check Path2.IndexedRank.queryTimed_cost
#print axioms Path2.IndexedRank.queryTimed_cost

#check Path2.OriginMetadata.record_spec
#print axioms Path2.OriginMetadata.record_spec

#check Path2.OriginMetadata.prepareTimed_graph
#print axioms Path2.OriginMetadata.prepareTimed_graph

#check Path2.OriginMetadata.prepareTimed_metadata_size
#print axioms Path2.OriginMetadata.prepareTimed_metadata_size

#check Path2.OriginMetadata.read_spec
#print axioms Path2.OriginMetadata.read_spec

#check Path2.OriginMetadata.queryTimed_value
#print axioms Path2.OriginMetadata.queryTimed_value

#check Path2.OriginMetadata.queryTimed_cost
#print axioms Path2.OriginMetadata.queryTimed_cost

#check Path2.OriginMetadata.read_owner
#print axioms Path2.OriginMetadata.read_owner

#check Path2.OriginMetadata.read_weak_priority
#print axioms Path2.OriginMetadata.read_weak_priority

#check Path2.OriginMetadata.read_priority_bound
#print axioms Path2.OriginMetadata.read_priority_bound

#check Path2.OriginMetadata.prepareTimed_nondecreasing
#print axioms Path2.OriginMetadata.prepareTimed_nondecreasing

#check Path2.OriginMetadata.prepareTimed_cost
#print axioms Path2.OriginMetadata.prepareTimed_cost

#check Path2.OriginMetadata.compiled_prepareTimed_additional
#print axioms Path2.OriginMetadata.compiled_prepareTimed_additional

#check Path2.OriginMetadata.compiled_prepareTimed_linear
#print axioms Path2.OriginMetadata.compiled_prepareTimed_linear

#check Path2.OriginMetadata.assembleTimed_cost
#print axioms Path2.OriginMetadata.assembleTimed_cost

#check Path2.RankCap.scanTimed_cost
#print axioms Path2.RankCap.scanTimed_cost

#check Path2.RankCap.scanTimed_covers
#print axioms Path2.RankCap.scanTimed_covers

#check Path2.RankCap.scanTimed_le
#print axioms Path2.RankCap.scanTimed_le

#check Path2.RankCap.cell_rank
#print axioms Path2.RankCap.cell_rank

#check Path2.RankCap.capTimed_covers
#print axioms Path2.RankCap.capTimed_covers

#check Path2.RankCap.capTimed_le
#print axioms Path2.RankCap.capTimed_le

#check Path2.RankCap.capTimed_cost
#print axioms Path2.RankCap.capTimed_cost

#check Path2.RankCap.compiled_capTimed_bound
#print axioms Path2.RankCap.compiled_capTimed_bound

#check Path2.CappedOrigin.prepareTimed_values
#print axioms Path2.CappedOrigin.prepareTimed_values

#check Path2.CappedOrigin.prepareTimed_cost
#print axioms Path2.CappedOrigin.prepareTimed_cost

#check Path2.CappedOrigin.compiled_cap_bound
#print axioms Path2.CappedOrigin.compiled_cap_bound

#check Path2.CappedOrigin.compiled_prepareTimed_linear
#print axioms Path2.CappedOrigin.compiled_prepareTimed_linear

#check Path2.GameTransport.winningAcc_forward
#print axioms Path2.GameTransport.winningAcc_forward

#check Path2.GameTransport.winningAcc_iff
#print axioms Path2.GameTransport.winningAcc_iff

#check Path2.ConstructedWeakGame.decode_lookup
#print axioms Path2.ConstructedWeakGame.decode_lookup

#check Path2.ConstructedWeakGame.decode_injective
#print axioms Path2.ConstructedWeakGame.decode_injective

#check Path2.ConstructedWeakGame.decode_surjective
#print axioms Path2.ConstructedWeakGame.decode_surjective

#check Path2.ConstructedWeakGame.owner_iff
#print axioms Path2.ConstructedWeakGame.owner_iff

#check Path2.ConstructedWeakGame.edge_iff
#print axioms Path2.ConstructedWeakGame.edge_iff

#check Path2.ConstructedWeakGame.colour_eq
#print axioms Path2.ConstructedWeakGame.colour_eq

#check Path2.ConstructedWeakGame.colour_nondecreasing
#print axioms Path2.ConstructedWeakGame.colour_nondecreasing

#check Path2.ConstructedWeakGame.play_win_iff
#print axioms Path2.ConstructedWeakGame.play_win_iff

#check Path2.ConstructedWeakGame.winningRegion_iff
#print axioms Path2.ConstructedWeakGame.winningRegion_iff

#check Path2.ConstructedWeakGame.initial_decode
#print axioms Path2.ConstructedWeakGame.initial_decode

#check Path2.ConstructedWeakGame.initialTimed_cost
#print axioms Path2.ConstructedWeakGame.initialTimed_cost

#check Path2.ConstructedWeakGame.initial_win_iff_accepts
#print axioms Path2.ConstructedWeakGame.initial_win_iff_accepts

#check Path2.ConstructedWeakGame.compiled_initial_win_iff_models
#print axioms Path2.ConstructedWeakGame.compiled_initial_win_iff_models

#check Path2.ConstructedWeakGame.prepared_initial_win_iff_models
#print axioms Path2.ConstructedWeakGame.prepared_initial_win_iff_models

/-! ## Predecessor lists and degrees -/

#check Path2.IndexedRowMass.prefix_zero
#print axioms Path2.IndexedRowMass.prefix_zero

#check Path2.IndexedRowMass.prefix_full
#print axioms Path2.IndexedRowMass.prefix_full

#check Path2.IndexedRowMass.prefix_succ
#print axioms Path2.IndexedRowMass.prefix_succ

#check Path2.IndexedRowMass.mass_empty
#print axioms Path2.IndexedRowMass.mass_empty

#check Path2.IndexedRowMass.mass_push
#print axioms Path2.IndexedRowMass.mass_push

#check Path2.IndexedRowMass.scanTimed_mass
#print axioms Path2.IndexedRowMass.scanTimed_mass

#check Path2.IndexedRowMass.prepareTimed_mass
#print axioms Path2.IndexedRowMass.prepareTimed_mass

#check Path2.IndexedSolverData.degree_zero
#print axioms Path2.IndexedSolverData.degree_zero

#check Path2.IndexedSolverData.degree_set
#print axioms Path2.IndexedSolverData.degree_set

#check Path2.IndexedSolverData.rowTimed_count
#print axioms Path2.IndexedSolverData.rowTimed_count

#check Path2.IndexedSolverData.rowTimed_cost
#print axioms Path2.IndexedSolverData.rowTimed_cost

#check Path2.IndexedSolverData.rowTimed_multiplicity
#print axioms Path2.IndexedSolverData.rowTimed_multiplicity

#check Path2.IndexedSolverData.rowTimed_bounded
#print axioms Path2.IndexedSolverData.rowTimed_bounded

#check Path2.IndexedSolverData.scanTimed_degree
#print axioms Path2.IndexedSolverData.scanTimed_degree

#check Path2.IndexedSolverData.scanTimed_multiplicity
#print axioms Path2.IndexedSolverData.scanTimed_multiplicity

#check Path2.IndexedSolverData.scanTimed_bounded
#print axioms Path2.IndexedSolverData.scanTimed_bounded

#check Path2.IndexedSolverData.scanTimed_cost
#print axioms Path2.IndexedSolverData.scanTimed_cost

#check Path2.IndexedSolverData.prepareTimed_degree
#print axioms Path2.IndexedSolverData.prepareTimed_degree

#check Path2.IndexedSolverData.prepareTimed_multiplicity
#print axioms Path2.IndexedSolverData.prepareTimed_multiplicity

#check Path2.IndexedSolverData.prepareTimed_mem
#print axioms Path2.IndexedSolverData.prepareTimed_mem

#check Path2.IndexedSolverData.prepareTimed_bounded
#print axioms Path2.IndexedSolverData.prepareTimed_bounded

#check Path2.IndexedSolverData.prepareTimed_cost
#print axioms Path2.IndexedSolverData.prepareTimed_cost

#check Path2.IndexedSolverData.degreeTimed_cost
#print axioms Path2.IndexedSolverData.degreeTimed_cost

#check Path2.OriginSolverData.rows_bounded
#print axioms Path2.OriginSolverData.rows_bounded

#check Path2.OriginSolverData.prepareTimed_game
#print axioms Path2.OriginSolverData.prepareTimed_game

#check Path2.OriginSolverData.predecessor_iff
#print axioms Path2.OriginSolverData.predecessor_iff

#check Path2.OriginSolverData.degree_pos
#print axioms Path2.OriginSolverData.degree_pos

#check Path2.OriginSolverData.constructed_mass
#print axioms Path2.OriginSolverData.constructed_mass

#check Path2.OriginSolverData.prepareTimed_cost
#print axioms Path2.OriginSolverData.prepareTimed_cost

#check Path2.OriginSolverData.compiled_prepareTimed_additional
#print axioms Path2.OriginSolverData.compiled_prepareTimed_additional

#check Path2.OriginSolverData.compiled_prepareTimed_linear
#print axioms Path2.OriginSolverData.compiled_prepareTimed_linear

#check Path2.OriginSolverData.prepared_initial_win_iff_models
#print axioms Path2.OriginSolverData.prepared_initial_win_iff_models

/-! ## Queue operations and propagation -/

#check Path2.WorkQueue.emptyTimed_done
#print axioms Path2.WorkQueue.emptyTimed_done

#check Path2.WorkQueue.emptyTimed_cost
#print axioms Path2.WorkQueue.emptyTimed_cost

#check Path2.WorkQueue.requestTimed_cursor
#print axioms Path2.WorkQueue.requestTimed_cursor

#check Path2.WorkQueue.requestTimed_mem
#print axioms Path2.WorkQueue.requestTimed_mem

#check Path2.WorkQueue.requestTimed_done
#print axioms Path2.WorkQueue.requestTimed_done

#check Path2.WorkQueue.requestTimed_cost
#print axioms Path2.WorkQueue.requestTimed_cost

#check Path2.WorkQueue.size_le
#print axioms Path2.WorkQueue.size_le

#check Path2.WorkQueue.cursor_le
#print axioms Path2.WorkQueue.cursor_le

#check Path2.WorkQueue.take_succ_lookup
#print axioms Path2.WorkQueue.take_succ_lookup

#check Path2.WorkQueue.lookup_not_mem_take
#print axioms Path2.WorkQueue.lookup_not_mem_take

#check Path2.WorkQueue.popTimed_none_iff
#print axioms Path2.WorkQueue.popTimed_none_iff

#check Path2.WorkQueue.popTimed_some
#print axioms Path2.WorkQueue.popTimed_some

#check Path2.WorkQueue.popTimed_cost
#print axioms Path2.WorkQueue.popTimed_cost

#check Path2.WorkQueue.popTimed_none_queue
#print axioms Path2.WorkQueue.popTimed_none_queue

#check Path2.RemainingCounters.remaining_nil
#print axioms Path2.RemainingCounters.remaining_nil

#check Path2.RemainingCounters.remaining_cons
#print axioms Path2.RemainingCounters.remaining_cons

#check Path2.RemainingCounters.remaining_zero_iff
#print axioms Path2.RemainingCounters.remaining_zero_iff

#check Path2.RemainingCounters.remaining_perm
#print axioms Path2.RemainingCounters.remaining_perm

#check Path2.RemainingCounters.decrement_read
#print axioms Path2.RemainingCounters.decrement_read

#check Path2.RemainingCounters.decrement_positive
#print axioms Path2.RemainingCounters.decrement_positive

#check Path2.RemainingCounters.decrement_zero_iff
#print axioms Path2.RemainingCounters.decrement_zero_iff

#check Path2.CounterPropagation.visitTimed_counts
#print axioms Path2.CounterPropagation.visitTimed_counts

#check Path2.CounterPropagation.visitTimed_done
#print axioms Path2.CounterPropagation.visitTimed_done

#check Path2.CounterPropagation.visitTimed_cursor
#print axioms Path2.CounterPropagation.visitTimed_cursor

#check Path2.CounterPropagation.visitTimed_mem
#print axioms Path2.CounterPropagation.visitTimed_mem

#check Path2.CounterPropagation.visitTimed_cost
#print axioms Path2.CounterPropagation.visitTimed_cost

#check Path2.CounterPropagation.rowTimed_degree
#print axioms Path2.CounterPropagation.rowTimed_degree

#check Path2.CounterPropagation.rowTimed_done
#print axioms Path2.CounterPropagation.rowTimed_done

#check Path2.CounterPropagation.rowTimed_cursor
#print axioms Path2.CounterPropagation.rowTimed_cursor

#check Path2.CounterPropagation.rowTimed_cost
#print axioms Path2.CounterPropagation.rowTimed_cost

#check Path2.CounterPropagation.stepTimed_tag
#print axioms Path2.CounterPropagation.stepTimed_tag

#check Path2.CounterPropagation.stepTimed_progress
#print axioms Path2.CounterPropagation.stepTimed_progress

#check Path2.CounterPropagation.stepTimed_invariant
#print axioms Path2.CounterPropagation.stepTimed_invariant

#check Path2.CounterPropagation.invariant_zero_iff
#print axioms Path2.CounterPropagation.invariant_zero_iff

#check Path2.CounterPropagation.remainingWork_le
#print axioms Path2.CounterPropagation.remainingWork_le

#check Path2.CounterPropagation.remainingWork_step
#print axioms Path2.CounterPropagation.remainingWork_step

#check Path2.CounterPropagation.stepTimed_cost_some
#print axioms Path2.CounterPropagation.stepTimed_cost_some

#check Path2.CounterPropagation.runTimed_invariant
#print axioms Path2.CounterPropagation.runTimed_invariant

#check Path2.CounterPropagation.runTimed_exhausted
#print axioms Path2.CounterPropagation.runTimed_exhausted

#check Path2.CounterPropagation.runTimed_cost_remaining
#print axioms Path2.CounterPropagation.runTimed_cost_remaining

#check Path2.CounterPropagation.runTimed_cost
#print axioms Path2.CounterPropagation.runTimed_cost

#check Path2.PredecessorMass.row_mass
#print axioms Path2.PredecessorMass.row_mass

#check Path2.PredecessorMass.scan_mass
#print axioms Path2.PredecessorMass.scan_mass

#check Path2.PredecessorMass.prepare_mass
#print axioms Path2.PredecessorMass.prepare_mass

#check Path2.OriginPropagation.initTimed_cost
#print axioms Path2.OriginPropagation.initTimed_cost

#check Path2.OriginPropagation.seedTimed_cost
#print axioms Path2.OriginPropagation.seedTimed_cost

#check Path2.OriginPropagation.runTimed_exhausted
#print axioms Path2.OriginPropagation.runTimed_exhausted

#check Path2.OriginPropagation.runTimed_zero_iff
#print axioms Path2.OriginPropagation.runTimed_zero_iff

#check Path2.OriginPropagation.runTimed_cost
#print axioms Path2.OriginPropagation.runTimed_cost

#check Path2.OriginPropagation.prepared_pred_mass
#print axioms Path2.OriginPropagation.prepared_pred_mass

#check Path2.OriginPropagation.compiled_runTimed_linear
#print axioms Path2.OriginPropagation.compiled_runTimed_linear

#check Path2.PropagationMembership.mem_take_imp_mem
#print axioms Path2.PropagationMembership.mem_take_imp_mem

#check Path2.PropagationMembership.done_mem
#print axioms Path2.PropagationMembership.done_mem

#check Path2.PropagationMembership.done_eq_items
#print axioms Path2.PropagationMembership.done_eq_items

#check Path2.PropagationMembership.popTimed_items
#print axioms Path2.PropagationMembership.popTimed_items

#check Path2.PropagationMembership.popTimed_mem
#print axioms Path2.PropagationMembership.popTimed_mem

#check Path2.PropagationMembership.transpose_edge
#print axioms Path2.PropagationMembership.transpose_edge

#check Path2.PropagationMembership.rowTimed_mem
#print axioms Path2.PropagationMembership.rowTimed_mem

#check Path2.PropagationMembership.stepTimed_none
#print axioms Path2.PropagationMembership.stepTimed_none

#check Path2.PropagationMembership.stepTimed_mem_some
#print axioms Path2.PropagationMembership.stepTimed_mem_some

#check Path2.PropagationMembership.stepTimed_degree_some
#print axioms Path2.PropagationMembership.stepTimed_degree_some

#check Path2.PropagationMembership.stepTimed_mono
#print axioms Path2.PropagationMembership.stepTimed_mono

#check Path2.PropagationMembership.runTimed_mono
#print axioms Path2.PropagationMembership.runTimed_mono

#check Path2.PropagationMembership.invariant_zero_fin
#print axioms Path2.PropagationMembership.invariant_zero_fin

#check Path2.PropagationMembership.invariant_zero_of_fin
#print axioms Path2.PropagationMembership.invariant_zero_of_fin

/-! ## Attractors and positional strategies -/

#check Path2.AttractorClosure.pre_mono
#print axioms Path2.AttractorClosure.pre_mono

#check Path2.AttractorClosure.region_seed
#print axioms Path2.AttractorClosure.region_seed

#check Path2.AttractorClosure.region_least
#print axioms Path2.AttractorClosure.region_least

#check Path2.AttractorClosure.region_closed
#print axioms Path2.AttractorClosure.region_closed

#check Path2.AttractorClosure.region_unfold
#print axioms Path2.AttractorClosure.region_unfold

#check Path2.AttractorClosure.stepTimed_settled
#print axioms Path2.AttractorClosure.stepTimed_settled

#check Path2.AttractorClosure.runTimed_settled
#print axioms Path2.AttractorClosure.runTimed_settled

#check Path2.AttractorClosure.exhausted_closed
#print axioms Path2.AttractorClosure.exhausted_closed

#check Path2.AttractorClosure.stepTimed_sound
#print axioms Path2.AttractorClosure.stepTimed_sound

#check Path2.AttractorClosure.runTimed_sound
#print axioms Path2.AttractorClosure.runTimed_sound

#check Path2.AttractorClosure.runTimed_region_iff
#print axioms Path2.AttractorClosure.runTimed_region_iff

#check Path2.SeededPropagation.seedTimed_mem
#print axioms Path2.SeededPropagation.seedTimed_mem

#check Path2.SeededPropagation.seedTimed_done
#print axioms Path2.SeededPropagation.seedTimed_done

#check Path2.SeededPropagation.seedTimed_cursor
#print axioms Path2.SeededPropagation.seedTimed_cursor

#check Path2.SeededPropagation.seedTimed_cost
#print axioms Path2.SeededPropagation.seedTimed_cost

#check Path2.SeededPropagation.initialTimed_mem
#print axioms Path2.SeededPropagation.initialTimed_mem

#check Path2.SeededPropagation.initialTimed_done
#print axioms Path2.SeededPropagation.initialTimed_done

#check Path2.SeededPropagation.initialTimed_cursor
#print axioms Path2.SeededPropagation.initialTimed_cursor

#check Path2.SeededPropagation.initialTimed_counts
#print axioms Path2.SeededPropagation.initialTimed_counts

#check Path2.SeededPropagation.initialTimed_invariant
#print axioms Path2.SeededPropagation.initialTimed_invariant

#check Path2.SeededPropagation.initialTimed_settled
#print axioms Path2.SeededPropagation.initialTimed_settled

#check Path2.SeededPropagation.initialTimed_cost
#print axioms Path2.SeededPropagation.initialTimed_cost

#check Path2.SeededPropagation.runTimed_invariant
#print axioms Path2.SeededPropagation.runTimed_invariant

#check Path2.SeededPropagation.runTimed_exhausted
#print axioms Path2.SeededPropagation.runTimed_exhausted

#check Path2.SeededPropagation.runTimed_region_iff
#print axioms Path2.SeededPropagation.runTimed_region_iff

#check Path2.SeededPropagation.runTimed_cost
#print axioms Path2.SeededPropagation.runTimed_cost

#check Path2.SeededPropagation.markedTimed_iff
#print axioms Path2.SeededPropagation.markedTimed_iff

#check Path2.SeededPropagation.markedTimed_cost
#print axioms Path2.SeededPropagation.markedTimed_cost

#check Path2.OriginAttractor.runTimed_exhausted
#print axioms Path2.OriginAttractor.runTimed_exhausted

#check Path2.OriginAttractor.runTimed_region_iff
#print axioms Path2.OriginAttractor.runTimed_region_iff

#check Path2.OriginAttractor.runTimed_mark_iff
#print axioms Path2.OriginAttractor.runTimed_mark_iff

#check Path2.OriginAttractor.owner_accept_iff
#print axioms Path2.OriginAttractor.owner_accept_iff

#check Path2.OriginAttractor.owner_reject_iff
#print axioms Path2.OriginAttractor.owner_reject_iff

#check Path2.OriginAttractor.runTimed_cost
#print axioms Path2.OriginAttractor.runTimed_cost

#check Path2.OriginAttractor.compiled_runTimed_linear
#print axioms Path2.OriginAttractor.compiled_runTimed_linear

#check Path2.AttractorRanks.layer_seed
#print axioms Path2.AttractorRanks.layer_seed

#check Path2.AttractorRanks.layer_step
#print axioms Path2.AttractorRanks.layer_step

#check Path2.AttractorRanks.layer_mono
#print axioms Path2.AttractorRanks.layer_mono

#check Path2.AttractorRanks.layer_region
#print axioms Path2.AttractorRanks.layer_region

#check Path2.AttractorRanks.list_layer_bound
#print axioms Path2.AttractorRanks.list_layer_bound

#check Path2.AttractorRanks.region_iff_layer
#print axioms Path2.AttractorRanks.region_iff_layer

#check Path2.AttractorRanks.rank_layer
#print axioms Path2.AttractorRanks.rank_layer

#check Path2.AttractorRanks.rank_le
#print axioms Path2.AttractorRanks.rank_le

#check Path2.AttractorRanks.rank_descent
#print axioms Path2.AttractorRanks.rank_descent

#check Path2.AttractorStrategies.follows_tail
#print axioms Path2.AttractorStrategies.follows_tail

#check Path2.AttractorStrategies.decreasing_strategy
#print axioms Path2.AttractorStrategies.decreasing_strategy

#check Path2.AttractorStrategies.follows_descent
#print axioms Path2.AttractorStrategies.follows_descent

#check Path2.AttractorStrategies.reaches_within_rank
#print axioms Path2.AttractorStrategies.reaches_within_rank

#check Path2.AttractorStrategies.reachability_strategy
#print axioms Path2.AttractorStrategies.reachability_strategy

#check Path2.AttractorStrategies.outside_seed
#print axioms Path2.AttractorStrategies.outside_seed

#check Path2.AttractorStrategies.outside_owned
#print axioms Path2.AttractorStrategies.outside_owned

#check Path2.AttractorStrategies.outside_opponent
#print axioms Path2.AttractorStrategies.outside_opponent

#check Path2.AttractorStrategies.outside_total
#print axioms Path2.AttractorStrategies.outside_total

#check Path2.AttractorStrategies.avoidance_strategy
#print axioms Path2.AttractorStrategies.avoidance_strategy

#check Path2.AttractorStrategies.paired_follows
#print axioms Path2.AttractorStrategies.paired_follows

#check Path2.AttractorStrategies.region_iff_forces
#print axioms Path2.AttractorStrategies.region_iff_forces

#check Path2.OriginAttractorStrategies.follows_accept_iff
#print axioms Path2.OriginAttractorStrategies.follows_accept_iff

#check Path2.OriginAttractorStrategies.follows_reject_iff
#print axioms Path2.OriginAttractorStrategies.follows_reject_iff

#check Path2.OriginAttractorStrategies.mark_iff_forces
#print axioms Path2.OriginAttractorStrategies.mark_iff_forces

#check Path2.OriginAttractorStrategies.mark_accept_iff
#print axioms Path2.OriginAttractorStrategies.mark_accept_iff

#check Path2.OriginAttractorStrategies.mark_reject_iff
#print axioms Path2.OriginAttractorStrategies.mark_reject_iff

#check Path2.OriginAttractorStrategies.uniform_reachability
#print axioms Path2.OriginAttractorStrategies.uniform_reachability

#check Path2.OriginAttractorStrategies.uniform_avoidance
#print axioms Path2.OriginAttractorStrategies.uniform_avoidance

#check Path2.OriginAttractorStrategies.unmarked_subarena
#print axioms Path2.OriginAttractorStrategies.unmarked_subarena

/-! ## Relative attractors and amortization -/

#check Path2.RelativeAttractor.pre_mono
#print axioms Path2.RelativeAttractor.pre_mono

#check Path2.RelativeAttractor.region_active
#print axioms Path2.RelativeAttractor.region_active

#check Path2.RelativeAttractor.region_seed
#print axioms Path2.RelativeAttractor.region_seed

#check Path2.RelativeAttractor.region_closed
#print axioms Path2.RelativeAttractor.region_closed

#check Path2.RelativeAttractor.region_unfold
#print axioms Path2.RelativeAttractor.region_unfold

#check Path2.RelativeAttractor.region_induced_iff
#print axioms Path2.RelativeAttractor.region_induced_iff

#check Path2.RelativeAttractor.outside_total
#print axioms Path2.RelativeAttractor.outside_total

#check Path2.RelativePropagation.stepTimed_covered
#print axioms Path2.RelativePropagation.stepTimed_covered

#check Path2.RelativePropagation.runTimed_covered
#print axioms Path2.RelativePropagation.runTimed_covered

#check Path2.RelativePropagation.stepTimed_settled
#print axioms Path2.RelativePropagation.stepTimed_settled

#check Path2.RelativePropagation.runTimed_settled
#print axioms Path2.RelativePropagation.runTimed_settled

#check Path2.RelativePropagation.exhausted_closed
#print axioms Path2.RelativePropagation.exhausted_closed

#check Path2.RelativePropagation.stepTimed_sound
#print axioms Path2.RelativePropagation.stepTimed_sound

#check Path2.RelativePropagation.runTimed_sound
#print axioms Path2.RelativePropagation.runTimed_sound

#check Path2.RelativePropagation.runTimed_region_iff
#print axioms Path2.RelativePropagation.runTimed_region_iff

#check Path2.PropagationAmortized.potential_le
#print axioms Path2.PropagationAmortized.potential_le

#check Path2.PropagationAmortized.stepTimed_potential
#print axioms Path2.PropagationAmortized.stepTimed_potential

#check Path2.PropagationAmortized.runTimed_potential
#print axioms Path2.PropagationAmortized.runTimed_potential

#check Path2.PersistentAttractor.seedTimed_mem
#print axioms Path2.PersistentAttractor.seedTimed_mem

#check Path2.PersistentAttractor.seedTimed_invariant
#print axioms Path2.PersistentAttractor.seedTimed_invariant

#check Path2.PersistentAttractor.seedTimed_covered
#print axioms Path2.PersistentAttractor.seedTimed_covered

#check Path2.PersistentAttractor.seedTimed_settled
#print axioms Path2.PersistentAttractor.seedTimed_settled

#check Path2.PersistentAttractor.phaseTimed_invariant
#print axioms Path2.PersistentAttractor.phaseTimed_invariant

#check Path2.PersistentAttractor.phaseTimed_exhausted
#print axioms Path2.PersistentAttractor.phaseTimed_exhausted

#check Path2.PersistentAttractor.phaseTimed_mono
#print axioms Path2.PersistentAttractor.phaseTimed_mono

#check Path2.PersistentAttractor.phaseTimed_relative_iff
#print axioms Path2.PersistentAttractor.phaseTimed_relative_iff

#check Path2.PersistentAttractor.phaseTimed_boundary
#print axioms Path2.PersistentAttractor.phaseTimed_boundary

#check Path2.PersistentAttractor.seedTimed_potential
#print axioms Path2.PersistentAttractor.seedTimed_potential

#check Path2.PersistentAttractor.phaseTimed_potential
#print axioms Path2.PersistentAttractor.phaseTimed_potential

#check Path2.PersistentAttractor.phasesTimed_boundary
#print axioms Path2.PersistentAttractor.phasesTimed_boundary

#check Path2.PersistentAttractor.phasesTimed_potential
#print axioms Path2.PersistentAttractor.phasesTimed_potential

#check Path2.PersistentAttractor.phasesTimed_cost
#print axioms Path2.PersistentAttractor.phasesTimed_cost

#check Path2.OriginPersistentAttractor.initial_boundary
#print axioms Path2.OriginPersistentAttractor.initial_boundary

#check Path2.OriginPersistentAttractor.phaseTimed_relative_iff
#print axioms Path2.OriginPersistentAttractor.phaseTimed_relative_iff

#check Path2.OriginPersistentAttractor.phaseTimed_mark_iff
#print axioms Path2.OriginPersistentAttractor.phaseTimed_mark_iff

#check Path2.OriginPersistentAttractor.phaseTimed_potential
#print axioms Path2.OriginPersistentAttractor.phaseTimed_potential

#check Path2.OriginPersistentAttractor.runScheduleTimed_boundary
#print axioms Path2.OriginPersistentAttractor.runScheduleTimed_boundary

#check Path2.OriginPersistentAttractor.runScheduleTimed_cost
#print axioms Path2.OriginPersistentAttractor.runScheduleTimed_cost

#check Path2.OriginPersistentAttractor.compiled_runScheduleTimed_linear
#print axioms Path2.OriginPersistentAttractor.compiled_runScheduleTimed_linear

/-! ## Scheduling and phase labels -/

#check Path2.PriorityBuckets.fillTimed_cost
#print axioms Path2.PriorityBuckets.fillTimed_cost

#check Path2.PriorityBuckets.fillTimed_bounded
#print axioms Path2.PriorityBuckets.fillTimed_bounded

#check Path2.PriorityBuckets.fillTimed_mass
#print axioms Path2.PriorityBuckets.fillTimed_mass

#check Path2.PriorityBuckets.fillTimed_mem
#print axioms Path2.PriorityBuckets.fillTimed_mem

#check Path2.PriorityBuckets.fillTimed_full_mem
#print axioms Path2.PriorityBuckets.fillTimed_full_mem

#check Path2.PrioritySchedule.liftTimed_length
#print axioms Path2.PrioritySchedule.liftTimed_length

#check Path2.PrioritySchedule.liftTimed_mem
#print axioms Path2.PrioritySchedule.liftTimed_mem

#check Path2.PrioritySchedule.liftTimed_cost
#print axioms Path2.PrioritySchedule.liftTimed_cost

#check Path2.PrioritySchedule.collectTimed_length
#print axioms Path2.PrioritySchedule.collectTimed_length

#check Path2.PrioritySchedule.collectTimed_seedCount
#print axioms Path2.PrioritySchedule.collectTimed_seedCount

#check Path2.PrioritySchedule.collectTimed_cost
#print axioms Path2.PrioritySchedule.collectTimed_cost

#check Path2.PrioritySchedule.collectTimed_ordered
#print axioms Path2.PrioritySchedule.collectTimed_ordered

#check Path2.PrioritySchedule.prepareTimed_length
#print axioms Path2.PrioritySchedule.prepareTimed_length

#check Path2.PrioritySchedule.prepareTimed_seedCount
#print axioms Path2.PrioritySchedule.prepareTimed_seedCount

#check Path2.PrioritySchedule.prepareTimed_ordered
#print axioms Path2.PrioritySchedule.prepareTimed_ordered

#check Path2.PrioritySchedule.prepareTimed_cost
#print axioms Path2.PrioritySchedule.prepareTimed_cost

#check Path2.ScheduledPropagation.phaseTimed_seed
#print axioms Path2.ScheduledPropagation.phaseTimed_seed

#check Path2.ScheduledPropagation.phaseTimed_priorityBound
#print axioms Path2.ScheduledPropagation.phaseTimed_priorityBound

#check Path2.ScheduledPropagation.phasesTimed_exhaustive
#print axioms Path2.ScheduledPropagation.phasesTimed_exhaustive

#check Path2.ScheduledPropagation.generated_exhaustive
#print axioms Path2.ScheduledPropagation.generated_exhaustive

#check Path2.OriginPrioritySchedule.scheduleTimed_length
#print axioms Path2.OriginPrioritySchedule.scheduleTimed_length

#check Path2.OriginPrioritySchedule.scheduleTimed_seedCount
#print axioms Path2.OriginPrioritySchedule.scheduleTimed_seedCount

#check Path2.OriginPrioritySchedule.scheduleTimed_ordered
#print axioms Path2.OriginPrioritySchedule.scheduleTimed_ordered

#check Path2.OriginPrioritySchedule.scheduleTimed_cost
#print axioms Path2.OriginPrioritySchedule.scheduleTimed_cost

#check Path2.OriginPrioritySchedule.runTimed_boundary
#print axioms Path2.OriginPrioritySchedule.runTimed_boundary

#check Path2.OriginPrioritySchedule.runTimed_all_marked
#print axioms Path2.OriginPrioritySchedule.runTimed_all_marked

#check Path2.OriginPrioritySchedule.runTimed_cost
#print axioms Path2.OriginPrioritySchedule.runTimed_cost

#check Path2.OriginPrioritySchedule.compiled_bucketCount_bound
#print axioms Path2.OriginPrioritySchedule.compiled_bucketCount_bound

#check Path2.OriginPrioritySchedule.compiled_runTimed_linear
#print axioms Path2.OriginPrioritySchedule.compiled_runTimed_linear

#check Path2.OriginPrioritySchedule.runTimed_unit_cost
#print axioms Path2.OriginPrioritySchedule.runTimed_unit_cost

#check Path2.OriginPrioritySchedule.compiled_runTimed_unit_linear
#print axioms Path2.OriginPrioritySchedule.compiled_runTimed_unit_linear

#check Path2.PhaseLabels.read_empty
#print axioms Path2.PhaseLabels.read_empty

#check Path2.PhaseLabels.read_set
#print axioms Path2.PhaseLabels.read_set

#check Path2.PhaseLabels.assigned_set
#print axioms Path2.PhaseLabels.assigned_set

#check Path2.PhaseLabels.read_none_iff
#print axioms Path2.PhaseLabels.read_none_iff

#check Path2.PhaseLabels.emptyTimed_cost
#print axioms Path2.PhaseLabels.emptyTimed_cost

#check Path2.PhaseLabels.queryTimed_value
#print axioms Path2.PhaseLabels.queryTimed_value

#check Path2.PhaseLabels.queryTimed_cost
#print axioms Path2.PhaseLabels.queryTimed_cost

#check Path2.LabelledPropagation.runTimed_core
#print axioms Path2.LabelledPropagation.runTimed_core

#check Path2.LabelledPropagation.coreRun_cursor_mono
#print axioms Path2.LabelledPropagation.coreRun_cursor_mono

#check Path2.LabelledPropagation.runTimed_cost_difference
#print axioms Path2.LabelledPropagation.runTimed_cost_difference

#check Path2.LabelledPropagation.step_assigned
#print axioms Path2.LabelledPropagation.step_assigned

#check Path2.LabelledPropagation.runTimed_assigned
#print axioms Path2.LabelledPropagation.runTimed_assigned

#check Path2.LabelledPropagation.runTimed_old_read
#print axioms Path2.LabelledPropagation.runTimed_old_read

#check Path2.LabelledPropagation.runTimed_new_read
#print axioms Path2.LabelledPropagation.runTimed_new_read

#check Path2.LabelledAttractor.phaseTimed_core
#print axioms Path2.LabelledAttractor.phaseTimed_core

#check Path2.LabelledAttractor.phaseTimed_exhausted
#print axioms Path2.LabelledAttractor.phaseTimed_exhausted

#check Path2.LabelledAttractor.phaseTimed_cursor_mono
#print axioms Path2.LabelledAttractor.phaseTimed_cursor_mono

#check Path2.LabelledAttractor.phaseTimed_assigned
#print axioms Path2.LabelledAttractor.phaseTimed_assigned

#check Path2.LabelledAttractor.phaseTimed_cost_difference
#print axioms Path2.LabelledAttractor.phaseTimed_cost_difference

#check Path2.LabelledAttractor.phaseTimed_old_read
#print axioms Path2.LabelledAttractor.phaseTimed_old_read

#check Path2.LabelledAttractor.phaseTimed_new_read
#print axioms Path2.LabelledAttractor.phaseTimed_new_read

#check Path2.LabelledAttractor.phaseTimed_relative_label
#print axioms Path2.LabelledAttractor.phaseTimed_relative_label

#check Path2.LabelledAttractor.phasesTimed_core
#print axioms Path2.LabelledAttractor.phasesTimed_core

#check Path2.LabelledAttractor.phasesTimed_cursor_mono
#print axioms Path2.LabelledAttractor.phasesTimed_cursor_mono

#check Path2.LabelledAttractor.phasesTimed_assigned
#print axioms Path2.LabelledAttractor.phasesTimed_assigned

#check Path2.LabelledAttractor.phasesTimed_cost_difference
#print axioms Path2.LabelledAttractor.phasesTimed_cost_difference

#check Path2.LabelledAttractor.phasesTimed_old_read
#print axioms Path2.LabelledAttractor.phasesTimed_old_read

#check Path2.OriginLabelledSchedule.initial_assigned
#print axioms Path2.OriginLabelledSchedule.initial_assigned

#check Path2.OriginLabelledSchedule.runTimed_core
#print axioms Path2.OriginLabelledSchedule.runTimed_core

#check Path2.OriginLabelledSchedule.runTimed_boundary
#print axioms Path2.OriginLabelledSchedule.runTimed_boundary

#check Path2.OriginLabelledSchedule.runTimed_assigned
#print axioms Path2.OriginLabelledSchedule.runTimed_assigned

#check Path2.OriginLabelledSchedule.runTimed_all_assigned
#print axioms Path2.OriginLabelledSchedule.runTimed_all_assigned

#check Path2.OriginLabelledSchedule.query_after_run_some
#print axioms Path2.OriginLabelledSchedule.query_after_run_some

#check Path2.OriginLabelledSchedule.runTimed_cost_difference
#print axioms Path2.OriginLabelledSchedule.runTimed_cost_difference

#check Path2.OriginLabelledSchedule.runTimed_additional
#print axioms Path2.OriginLabelledSchedule.runTimed_additional

#check Path2.OriginLabelledSchedule.runTimed_cost
#print axioms Path2.OriginLabelledSchedule.runTimed_cost

#check Path2.OriginLabelledSchedule.compiled_runTimed_linear
#print axioms Path2.OriginLabelledSchedule.compiled_runTimed_linear

#check Path2.OriginLabelledSchedule.runTimed_unit_cost
#print axioms Path2.OriginLabelledSchedule.runTimed_unit_cost

#check Path2.OriginLabelledSchedule.compiled_runTimed_unit_linear
#print axioms Path2.OriginLabelledSchedule.compiled_runTimed_unit_linear

/-! ## Region safety and winning strategies -/

#check Path2.PhaseRegionSafety.top_seed_stable
#print axioms Path2.PhaseRegionSafety.top_seed_stable

#check Path2.PhaseRegionSafety.guard_after
#print axioms Path2.PhaseRegionSafety.guard_after

#check Path2.PhaseRegionSafety.opponent_exit
#print axioms Path2.PhaseRegionSafety.opponent_exit

#check Path2.PhaseRegionSafety.relative_owned_successor
#print axioms Path2.PhaseRegionSafety.relative_owned_successor

#check Path2.PhaseRegionSafety.relative_opponent_successor
#print axioms Path2.PhaseRegionSafety.relative_opponent_successor

#check Path2.PhaseRegionSafety.expanded_closed
#print axioms Path2.PhaseRegionSafety.expanded_closed

#check Path2.PhaseRegionSafety.follows_stays
#print axioms Path2.PhaseRegionSafety.follows_stays

#check Path2.PhaseRegionSafety.staying_strategy
#print axioms Path2.PhaseRegionSafety.staying_strategy

#check Path2.PhaseRegionSafety.extension_follows
#print axioms Path2.PhaseRegionSafety.extension_follows

#check Path2.PhaseRegionSafety.extension_preserves_objective
#print axioms Path2.PhaseRegionSafety.extension_preserves_objective

#check Path2.LabelledRegionSafety.region_disjoint
#print axioms Path2.LabelledRegionSafety.region_disjoint

#check Path2.LabelledRegionSafety.region_inactive
#print axioms Path2.LabelledRegionSafety.region_inactive

#check Path2.LabelledRegionSafety.inactive_covered
#print axioms Path2.LabelledRegionSafety.inactive_covered

#check Path2.LabelledRegionSafety.phase_region_iff
#print axioms Path2.LabelledRegionSafety.phase_region_iff

#check Path2.LabelledRegionSafety.phase_active_iff
#print axioms Path2.LabelledRegionSafety.phase_active_iff

#check Path2.LabelledRegionSafety.phase_guard
#print axioms Path2.LabelledRegionSafety.phase_guard

#check Path2.LabelledRegionSafety.phase_closed
#print axioms Path2.LabelledRegionSafety.phase_closed

#check Path2.LabelledRegionSafety.phase_safe
#print axioms Path2.LabelledRegionSafety.phase_safe

#check Path2.LabelledRegionSafety.phases_safe
#print axioms Path2.LabelledRegionSafety.phases_safe

#check Path2.OriginRegionSafety.initial_safe
#print axioms Path2.OriginRegionSafety.initial_safe

#check Path2.OriginRegionSafety.runTimed_safe
#print axioms Path2.OriginRegionSafety.runTimed_safe

#check Path2.OriginRegionSafety.runTimed_closed
#print axioms Path2.OriginRegionSafety.runTimed_closed

#check Path2.OriginRegionSafety.runTimed_owned_successor
#print axioms Path2.OriginRegionSafety.runTimed_owned_successor

#check Path2.OriginRegionSafety.runTimed_opponent_successor
#print axioms Path2.OriginRegionSafety.runTimed_opponent_successor

#check Path2.OriginRegionSafety.runTimed_unique_region
#print axioms Path2.OriginRegionSafety.runTimed_unique_region

#check Path2.OriginRegionSafety.runTimed_staying_strategy
#print axioms Path2.OriginRegionSafety.runTimed_staying_strategy

#check Path2.RelativeAttractorRanks.layer_seed
#print axioms Path2.RelativeAttractorRanks.layer_seed

#check Path2.RelativeAttractorRanks.layer_step
#print axioms Path2.RelativeAttractorRanks.layer_step

#check Path2.RelativeAttractorRanks.layer_mono
#print axioms Path2.RelativeAttractorRanks.layer_mono

#check Path2.RelativeAttractorRanks.layer_region
#print axioms Path2.RelativeAttractorRanks.layer_region

#check Path2.RelativeAttractorRanks.list_layer_bound
#print axioms Path2.RelativeAttractorRanks.list_layer_bound

#check Path2.RelativeAttractorRanks.region_iff_layer
#print axioms Path2.RelativeAttractorRanks.region_iff_layer

#check Path2.RelativeAttractorRanks.rank_layer
#print axioms Path2.RelativeAttractorRanks.rank_layer

#check Path2.RelativeAttractorRanks.rank_le
#print axioms Path2.RelativeAttractorRanks.rank_le

#check Path2.RelativeAttractorRanks.rank_descent
#print axioms Path2.RelativeAttractorRanks.rank_descent

#check Path2.RelativeProgress.extension_strategy
#print axioms Path2.RelativeProgress.extension_strategy

#check Path2.RelativeProgress.follows_descent
#print axioms Path2.RelativeProgress.follows_descent

#check Path2.RelativeProgress.reaches_within_rank
#print axioms Path2.RelativeProgress.reaches_within_rank

#check Path2.RelativeProgress.seeds_forever
#print axioms Path2.RelativeProgress.seeds_forever

#check Path2.RelativeProgress.follows_shift
#print axioms Path2.RelativeProgress.follows_shift

#check Path2.PhaseWinning.eventuallyFor_true_iff
#print axioms Path2.PhaseWinning.eventuallyFor_true_iff

#check Path2.PhaseWinning.eventuallyFor_false_not_even
#print axioms Path2.PhaseWinning.eventuallyFor_false_not_even

#check Path2.PhaseWinning.eventuallyFor_of_shift
#print axioms Path2.PhaseWinning.eventuallyFor_of_shift

#check Path2.PhaseWinning.dominion_congr
#print axioms Path2.PhaseWinning.dominion_congr

#check Path2.PhaseWinning.dominion_empty
#print axioms Path2.PhaseWinning.dominion_empty

#check Path2.PhaseWinning.expanded_dominion
#print axioms Path2.PhaseWinning.expanded_dominion

#check Path2.PhaseWinning.phase_dominions
#print axioms Path2.PhaseWinning.phase_dominions

#check Path2.LabelledWinning.phase_winning
#print axioms Path2.LabelledWinning.phase_winning

#check Path2.LabelledWinning.phases_winning
#print axioms Path2.LabelledWinning.phases_winning

#check Path2.OriginWinning.initial_winning
#print axioms Path2.OriginWinning.initial_winning

#check Path2.OriginWinning.runTimed_winning
#print axioms Path2.OriginWinning.runTimed_winning

#check Path2.OriginWinning.label_true_wins
#print axioms Path2.OriginWinning.label_true_wins

#check Path2.OriginWinning.label_false_wins
#print axioms Path2.OriginWinning.label_false_wins

#check Path2.OriginWinning.label_true_iff_wins
#print axioms Path2.OriginWinning.label_true_iff_wins

#check Path2.OriginWinning.label_false_iff_wins
#print axioms Path2.OriginWinning.label_false_iff_wins

#check Path2.OriginWinning.compiled_initial_label_iff_models
#print axioms Path2.OriginWinning.compiled_initial_label_iff_models

#check Path2.OriginWinning.prepared_initial_label_iff_models
#print axioms Path2.OriginWinning.prepared_initial_label_iff_models

/-! ## Decision from a compiled program -/

#check Path2.OriginDecision.option_true_iff
#print axioms Path2.OriginDecision.option_true_iff

#check Path2.OriginDecision.runTimed_value
#print axioms Path2.OriginDecision.runTimed_value

#check Path2.OriginDecision.runTimed_true_iff_wins
#print axioms Path2.OriginDecision.runTimed_true_iff_wins

#check Path2.OriginDecision.compiled_runTimed_iff_models
#print axioms Path2.OriginDecision.compiled_runTimed_iff_models

#check Path2.OriginDecision.prepared_runTimed_iff_models
#print axioms Path2.OriginDecision.prepared_runTimed_iff_models

#check Path2.OriginDecision.runTimed_cost
#print axioms Path2.OriginDecision.runTimed_cost

#check Path2.OriginDecision.runTimed_unit_cost
#print axioms Path2.OriginDecision.runTimed_unit_cost

#check Path2.OriginDecision.compiled_runTimed_unit_linear
#print axioms Path2.OriginDecision.compiled_runTimed_unit_linear

#check Path2.OriginPipeline.unit_constructionConstant
#print axioms Path2.OriginPipeline.unit_constructionConstant

#check Path2.OriginPipeline.unit_constructionCoefficient
#print axioms Path2.OriginPipeline.unit_constructionCoefficient

#check Path2.OriginPipeline.unit_decisionConstant
#print axioms Path2.OriginPipeline.unit_decisionConstant

#check Path2.OriginPipeline.unit_decisionCoefficient
#print axioms Path2.OriginPipeline.unit_decisionCoefficient

#check Path2.OriginPipeline.unit_constant
#print axioms Path2.OriginPipeline.unit_constant

#check Path2.OriginPipeline.unit_coefficient
#print axioms Path2.OriginPipeline.unit_coefficient

#check Path2.OriginPipeline.runTimed_value
#print axioms Path2.OriginPipeline.runTimed_value

#check Path2.OriginPipeline.runTimed_cost
#print axioms Path2.OriginPipeline.runTimed_cost

#check Path2.OriginPipeline.compiled_runTimed_true_iff_models
#print axioms Path2.OriginPipeline.compiled_runTimed_true_iff_models

#check Path2.OriginPipeline.compiled_runTimed_false_iff_not_models
#print axioms Path2.OriginPipeline.compiled_runTimed_false_iff_not_models

#check Path2.OriginPipeline.compiled_construction_linear
#print axioms Path2.OriginPipeline.compiled_construction_linear

#check Path2.OriginPipeline.compiled_decision_linear
#print axioms Path2.OriginPipeline.compiled_decision_linear

#check Path2.OriginPipeline.compiled_runTimed_linear
#print axioms Path2.OriginPipeline.compiled_runTimed_linear

#check Path2.OriginPipeline.compiled_runTimed_unit_linear
#print axioms Path2.OriginPipeline.compiled_runTimed_unit_linear

#check Path2.OriginPipeline.compiled_correct_cost
#print axioms Path2.OriginPipeline.compiled_correct_cost

#check Path2.OriginPipeline.compiled_unit_correct_cost
#print axioms Path2.OriginPipeline.compiled_unit_correct_cost

/-! ## Input compilation and label preparation -/

#check Path2.InputCompiler.compileTimed_value
#print axioms Path2.InputCompiler.compileTimed_value

#check Path2.InputCompiler.compileTimed_cost
#print axioms Path2.InputCompiler.compileTimed_cost

#check Path2.InputCompiler.compileTimed_linear
#print axioms Path2.InputCompiler.compileTimed_linear

#check Path2.InputDecision.runTimed_value
#print axioms Path2.InputDecision.runTimed_value

#check Path2.InputDecision.runTimed_cost
#print axioms Path2.InputDecision.runTimed_cost

#check Path2.InputDecision.runTimed_true_iff_models
#print axioms Path2.InputDecision.runTimed_true_iff_models

#check Path2.InputDecision.runTimed_false_iff_not_models
#print axioms Path2.InputDecision.runTimed_false_iff_not_models

#check Path2.InputDecision.runTimed_cost_separated
#print axioms Path2.InputDecision.runTimed_cost_separated

#check Path2.InputDecision.runTimed_linear
#print axioms Path2.InputDecision.runTimed_linear

#check Path2.InputDecision.runTimed_unit_cost_separated
#print axioms Path2.InputDecision.runTimed_unit_cost_separated

#check Path2.InputDecision.runTimed_unit_linear
#print axioms Path2.InputDecision.runTimed_unit_linear

#check Path2.InputDecision.correct_cost
#print axioms Path2.InputDecision.correct_cost

#check Path2.InputDecision.unit_correct_cost
#print axioms Path2.InputDecision.unit_correct_cost

#check Path2.DenseInputTable.key_lt
#print axioms Path2.DenseInputTable.key_lt

#check Path2.DenseInputTable.fillTimed_toList
#print axioms Path2.DenseInputTable.fillTimed_toList

#check Path2.DenseInputTable.fillTimed_size
#print axioms Path2.DenseInputTable.fillTimed_size

#check Path2.DenseInputTable.fillTimed_cost
#print axioms Path2.DenseInputTable.fillTimed_cost

#check Path2.DenseInputTable.Table.size_eq
#print axioms Path2.DenseInputTable.Table.size_eq

#check Path2.DenseInputTable.prepareTimed_cells
#print axioms Path2.DenseInputTable.prepareTimed_cells

#check Path2.DenseInputTable.prepareTimed_cost
#print axioms Path2.DenseInputTable.prepareTimed_cost

#check Path2.DenseInputTable.read_eq
#print axioms Path2.DenseInputTable.read_eq

#check Path2.DenseInputTable.queryTimed_value
#print axioms Path2.DenseInputTable.queryTimed_value

#check Path2.DenseInputTable.queryTimed_cost
#print axioms Path2.DenseInputTable.queryTimed_cost

#check Path2.DenseInputTable.prepared_query_value
#print axioms Path2.DenseInputTable.prepared_query_value

#check Path2.LabelInputDecision.prices_letter
#print axioms Path2.LabelInputDecision.prices_letter

#check Path2.LabelInputDecision.query_price_paid
#print axioms Path2.LabelInputDecision.query_price_paid

#check Path2.LabelInputDecision.unit_constant
#print axioms Path2.LabelInputDecision.unit_constant

#check Path2.LabelInputDecision.unit_coefficient
#print axioms Path2.LabelInputDecision.unit_coefficient

#check Path2.LabelInputDecision.prepared_letter
#print axioms Path2.LabelInputDecision.prepared_letter

#check Path2.LabelInputDecision.runTimed_value
#print axioms Path2.LabelInputDecision.runTimed_value

#check Path2.LabelInputDecision.runTimed_cost
#print axioms Path2.LabelInputDecision.runTimed_cost

#check Path2.LabelInputDecision.runTimed_true_iff_models
#print axioms Path2.LabelInputDecision.runTimed_true_iff_models

#check Path2.LabelInputDecision.runTimed_false_iff_not_models
#print axioms Path2.LabelInputDecision.runTimed_false_iff_not_models

#check Path2.LabelInputDecision.runTimed_linear
#print axioms Path2.LabelInputDecision.runTimed_linear

#check Path2.LabelInputDecision.runTimed_unit_linear
#print axioms Path2.LabelInputDecision.runTimed_unit_linear

#check Path2.LabelInputDecision.correct_cost
#print axioms Path2.LabelInputDecision.correct_cost

#check Path2.LabelInputDecision.unit_correct_cost
#print axioms Path2.LabelInputDecision.unit_correct_cost

/-! ## Joint profiles and transition tables -/

#check Path2.MixedRadix.volumeTimed_value
#print axioms Path2.MixedRadix.volumeTimed_value

#check Path2.MixedRadix.volumeTimed_cost
#print axioms Path2.MixedRadix.volumeTimed_cost

#check Path2.MixedRadix.encodeTimed_value
#print axioms Path2.MixedRadix.encodeTimed_value

#check Path2.MixedRadix.decodeTimed_value
#print axioms Path2.MixedRadix.decodeTimed_value

#check Path2.MixedRadix.encodeTimed_cost
#print axioms Path2.MixedRadix.encodeTimed_cost

#check Path2.MixedRadix.decodeTimed_cost
#print axioms Path2.MixedRadix.decodeTimed_cost

#check Path2.MixedRadix.decode_encode
#print axioms Path2.MixedRadix.decode_encode

#check Path2.MixedRadix.encode_decode
#print axioms Path2.MixedRadix.encode_decode

#check Path2.MixedRadix.encode_injective
#print axioms Path2.MixedRadix.encode_injective

#check Path2.MixedRadix.decode_injective
#print axioms Path2.MixedRadix.decode_injective

#check Path2.MixedRadix.enumerate_length
#print axioms Path2.MixedRadix.enumerate_length

#check Path2.MixedRadix.enumerate_nodup
#print axioms Path2.MixedRadix.enumerate_nodup

#check Path2.MixedRadix.enumerate_complete
#print axioms Path2.MixedRadix.enumerate_complete

#check Path2.JointProfile.unpack_pack
#print axioms Path2.JointProfile.unpack_pack

#check Path2.JointProfile.pack_unpack
#print axioms Path2.JointProfile.pack_unpack

#check Path2.JointProfile.toJoint_ofJoint
#print axioms Path2.JointProfile.toJoint_ofJoint

#check Path2.JointProfile.ofJoint_toJoint
#print axioms Path2.JointProfile.ofJoint_toJoint

#check Path2.JointProfile.decode_combine
#print axioms Path2.JointProfile.decode_combine

#check Path2.JointProfile.volume_eq_jointMoveCount
#print axioms Path2.JointProfile.volume_eq_jointMoveCount

#check Path2.TransitionRow.Table.size_eq
#print axioms Path2.TransitionRow.Table.size_eq

#check Path2.TransitionRow.prepareTimed_cells
#print axioms Path2.TransitionRow.prepareTimed_cells

#check Path2.TransitionRow.prepareTimed_cost
#print axioms Path2.TransitionRow.prepareTimed_cost

#check Path2.TransitionRow.queryTimed_value
#print axioms Path2.TransitionRow.queryTimed_value

#check Path2.TransitionRow.queryTimed_cost
#print axioms Path2.TransitionRow.queryTimed_cost

#check Path2.TransitionRow.prepareQueryTimed_correct_cost
#print axioms Path2.TransitionRow.prepareQueryTimed_correct_cost

#check Path2.TransitionRow.prepareQueryTimed_unit_correct_cost
#print axioms Path2.TransitionRow.prepareQueryTimed_unit_correct_cost

#check Path2.TransitionRow.query_eq_tau
#print axioms Path2.TransitionRow.query_eq_tau

#check Path2.TransitionRow.query_combine_eq_tau
#print axioms Path2.TransitionRow.query_combine_eq_tau

#check Path2.TransitionDirectory.row_ext
#print axioms Path2.TransitionDirectory.row_ext

#check Path2.TransitionDirectory.read_cast
#print axioms Path2.TransitionDirectory.read_cast

#check Path2.TransitionDirectory.prepareEntryTimed_snapshot
#print axioms Path2.TransitionDirectory.prepareEntryTimed_snapshot

#check Path2.TransitionDirectory.prepareEntryTimed_cost
#print axioms Path2.TransitionDirectory.prepareEntryTimed_cost

#check Path2.TransitionDirectory.fillTimed_snapshot
#print axioms Path2.TransitionDirectory.fillTimed_snapshot

#check Path2.TransitionDirectory.fillTimed_size
#print axioms Path2.TransitionDirectory.fillTimed_size

#check Path2.TransitionDirectory.fillTimed_cost
#print axioms Path2.TransitionDirectory.fillTimed_cost

#check Path2.TransitionDirectory.Raw.rows_eq_map
#print axioms Path2.TransitionDirectory.Raw.rows_eq_map

#check Path2.TransitionDirectory.Table.size_eq
#print axioms Path2.TransitionDirectory.Table.size_eq

#check Path2.TransitionDirectory.prepareTimed_rows
#print axioms Path2.TransitionDirectory.prepareTimed_rows

#check Path2.TransitionDirectory.prepareTimed_cost
#print axioms Path2.TransitionDirectory.prepareTimed_cost

#check Path2.TransitionDirectory.lookup_snapshot
#print axioms Path2.TransitionDirectory.lookup_snapshot

#check Path2.TransitionDirectory.lookupTimed_cost
#print axioms Path2.TransitionDirectory.lookupTimed_cost

#check Path2.TransitionDirectory.Entry.queryTimed_value
#print axioms Path2.TransitionDirectory.Entry.queryTimed_value

#check Path2.TransitionDirectory.Entry.queryTimed_cost
#print axioms Path2.TransitionDirectory.Entry.queryTimed_cost

#check Path2.TransitionDirectory.queryTimed_value
#print axioms Path2.TransitionDirectory.queryTimed_value

#check Path2.TransitionDirectory.queryTimed_cost
#print axioms Path2.TransitionDirectory.queryTimed_cost

#check Path2.TransitionDirectory.prepareQueryTimed_correct_cost
#print axioms Path2.TransitionDirectory.prepareQueryTimed_correct_cost

#check Path2.TransitionDirectory.prepareQueryTimed_unit_correct_cost
#print axioms Path2.TransitionDirectory.prepareQueryTimed_unit_correct_cost

#check Path2.TransitionDirectoryCGS.row_volume
#print axioms Path2.TransitionDirectoryCGS.row_volume

#check Path2.TransitionDirectoryCGS.mass_eq_dense_sum
#print axioms Path2.TransitionDirectoryCGS.mass_eq_dense_sum

#check Path2.TransitionDirectoryCGS.mass_eq_moveVolume
#print axioms Path2.TransitionDirectoryCGS.mass_eq_moveVolume

#check Path2.TransitionDirectoryCGS.state_count_le_mass
#print axioms Path2.TransitionDirectoryCGS.state_count_le_mass

#check Path2.TransitionDirectoryCGS.queryTimed_eq_tau
#print axioms Path2.TransitionDirectoryCGS.queryTimed_eq_tau

#check Path2.TransitionDirectoryCGS.queryTimed_cost
#print axioms Path2.TransitionDirectoryCGS.queryTimed_cost

#check Path2.TransitionDirectoryCGS.queryTimed_combine
#print axioms Path2.TransitionDirectoryCGS.queryTimed_combine

#check Path2.TransitionDirectoryCGS.prepareTimed_cost_volume
#print axioms Path2.TransitionDirectoryCGS.prepareTimed_cost_volume

#check Path2.TransitionDirectoryCGS.prepareTimed_unit_linear
#print axioms Path2.TransitionDirectoryCGS.prepareTimed_unit_linear

#check Path2.TransitionDirectoryCGS.prepareQueryTimed_correct_cost
#print axioms Path2.TransitionDirectoryCGS.prepareQueryTimed_correct_cost

#check Path2.TransitionDirectoryCGS.prepareQueryTimed_unit_correct_bound
#print axioms Path2.TransitionDirectoryCGS.prepareQueryTimed_unit_correct_bound

/-! ## Coalition enumeration and caches -/

#check Path2.MixedRadixEnumeration.loop_length
#print axioms Path2.MixedRadixEnumeration.loop_length

#check Path2.MixedRadixEnumeration.loop_mem
#print axioms Path2.MixedRadixEnumeration.loop_mem

#check Path2.MixedRadixEnumeration.loop_nodup
#print axioms Path2.MixedRadixEnumeration.loop_nodup

#check Path2.MixedRadixEnumeration.loop_cost
#print axioms Path2.MixedRadixEnumeration.loop_cost

#check Path2.MixedRadixEnumeration.enumerateTimed_length
#print axioms Path2.MixedRadixEnumeration.enumerateTimed_length

#check Path2.MixedRadixEnumeration.enumerateTimed_nodup
#print axioms Path2.MixedRadixEnumeration.enumerateTimed_nodup

#check Path2.MixedRadixEnumeration.enumerateTimed_complete
#print axioms Path2.MixedRadixEnumeration.enumerateTimed_complete

#check Path2.MixedRadixEnumeration.enumerateTimed_cost
#print axioms Path2.MixedRadixEnumeration.enumerateTimed_cost

#check Path2.CoalitionProfile.digitBool_boolDigit
#print axioms Path2.CoalitionProfile.digitBool_boolDigit

#check Path2.CoalitionProfile.boolDigit_digitBool
#print axioms Path2.CoalitionProfile.boolDigit_digitBool

#check Path2.CoalitionProfile.maskCode_packMask
#print axioms Path2.CoalitionProfile.maskCode_packMask

#check Path2.CoalitionProfile.packMask_maskCode
#print axioms Path2.CoalitionProfile.packMask_maskCode

#check Path2.CoalitionProfile.binary_volume
#print axioms Path2.CoalitionProfile.binary_volume

#check Path2.CoalitionProfile.binaryTimed_value
#print axioms Path2.CoalitionProfile.binaryTimed_value

#check Path2.CoalitionProfile.binaryTimed_cost
#print axioms Path2.CoalitionProfile.binaryTimed_cost

#check Path2.CoalitionProfile.shapeTimed_value
#print axioms Path2.CoalitionProfile.shapeTimed_value

#check Path2.CoalitionProfile.shapeTimed_cost
#print axioms Path2.CoalitionProfile.shapeTimed_cost

#check Path2.CoalitionProfile.volume_pos
#print axioms Path2.CoalitionProfile.volume_pos

#check Path2.CoalitionProfile.shape_volume_le
#print axioms Path2.CoalitionProfile.shape_volume_le

#check Path2.CoalitionProfile.shape_radices
#print axioms Path2.CoalitionProfile.shape_radices

#check Path2.CoalitionProfile.restrict_extend
#print axioms Path2.CoalitionProfile.restrict_extend

#check Path2.CoalitionProfile.extend_restrict
#print axioms Path2.CoalitionProfile.extend_restrict

#check Path2.CoalitionProfile.cgs_positive
#print axioms Path2.CoalitionProfile.cgs_positive

#check Path2.CoalitionEnumeration.masksTimed_value
#print axioms Path2.CoalitionEnumeration.masksTimed_value

#check Path2.CoalitionEnumeration.masksTimed_length
#print axioms Path2.CoalitionEnumeration.masksTimed_length

#check Path2.CoalitionEnumeration.masksTimed_nodup
#print axioms Path2.CoalitionEnumeration.masksTimed_nodup

#check Path2.CoalitionEnumeration.masksTimed_complete
#print axioms Path2.CoalitionEnumeration.masksTimed_complete

#check Path2.CoalitionEnumeration.masksTimed_cost
#print axioms Path2.CoalitionEnumeration.masksTimed_cost

#check Path2.CoalitionEnumeration.movesTimed_value
#print axioms Path2.CoalitionEnumeration.movesTimed_value

#check Path2.CoalitionEnumeration.movesTimed_length
#print axioms Path2.CoalitionEnumeration.movesTimed_length

#check Path2.CoalitionEnumeration.movesTimed_nodup
#print axioms Path2.CoalitionEnumeration.movesTimed_nodup

#check Path2.CoalitionEnumeration.movesTimed_complete
#print axioms Path2.CoalitionEnumeration.movesTimed_complete

#check Path2.CoalitionEnumeration.movesTimed_cost
#print axioms Path2.CoalitionEnumeration.movesTimed_cost

#check Path2.CoalitionEnumeration.generateTimed_value
#print axioms Path2.CoalitionEnumeration.generateTimed_value

#check Path2.CoalitionEnumeration.generateTimed_masks
#print axioms Path2.CoalitionEnumeration.generateTimed_masks

#check Path2.CoalitionEnumeration.generateTimed_size_bound
#print axioms Path2.CoalitionEnumeration.generateTimed_size_bound

#check Path2.CoalitionEnumeration.generateTimed_unit_bound
#print axioms Path2.CoalitionEnumeration.generateTimed_unit_bound

#check Path2.CoalitionEnumeration.allTimed_masks
#print axioms Path2.CoalitionEnumeration.allTimed_masks

#check Path2.CoalitionEnumeration.allTimed_length
#print axioms Path2.CoalitionEnumeration.allTimed_length

#check Path2.CoalitionEnumeration.allTimed_size_bound
#print axioms Path2.CoalitionEnumeration.allTimed_size_bound

#check Path2.CoalitionEnumeration.allTimed_mask_nodup
#print axioms Path2.CoalitionEnumeration.allTimed_mask_nodup

#check Path2.CoalitionEnumeration.allTimed_mask_complete
#print axioms Path2.CoalitionEnumeration.allTimed_mask_complete

#check Path2.CoalitionEnumeration.allTimed_rows
#print axioms Path2.CoalitionEnumeration.allTimed_rows

#check Path2.CoalitionEnumeration.allTimed_unit_bound
#print axioms Path2.CoalitionEnumeration.allTimed_unit_bound

#check Path2.CoalitionEnumeration.coalitionCodes_nodup
#print axioms Path2.CoalitionEnumeration.coalitionCodes_nodup

#check Path2.CoalitionEnumeration.coalitionCodes_complete
#print axioms Path2.CoalitionEnumeration.coalitionCodes_complete

#check Path2.CoalitionEnumeration.cgsMoves_nodup
#print axioms Path2.CoalitionEnumeration.cgsMoves_nodup

#check Path2.CoalitionEnumeration.cgsMoves_complete
#print axioms Path2.CoalitionEnumeration.cgsMoves_complete

#check Path2.CoalitionEnumeration.cgsMoves_length
#print axioms Path2.CoalitionEnumeration.cgsMoves_length

#check Path2.CoalitionEnumeration.cgs_allTimed_unit_bound
#print axioms Path2.CoalitionEnumeration.cgs_allTimed_unit_bound

#check Path2.CoalitionIndex.capacityTimed_value
#print axioms Path2.CoalitionIndex.capacityTimed_value

#check Path2.CoalitionIndex.capacityTimed_cost
#print axioms Path2.CoalitionIndex.capacityTimed_cost

#check Path2.CoalitionIndex.maskKeyTimed_value
#print axioms Path2.CoalitionIndex.maskKeyTimed_value

#check Path2.CoalitionIndex.maskKeyTimed_cost
#print axioms Path2.CoalitionIndex.maskKeyTimed_cost

#check Path2.CoalitionIndex.loop_encoded_at
#print axioms Path2.CoalitionIndex.loop_encoded_at

#check Path2.CoalitionIndex.enumerate_encoded_at
#print axioms Path2.CoalitionIndex.enumerate_encoded_at

#check Path2.CoalitionIndex.masks_encoded_at
#print axioms Path2.CoalitionIndex.masks_encoded_at

#check Path2.CoalitionCache.Table.size_eq
#print axioms Path2.CoalitionCache.Table.size_eq

#check Path2.CoalitionCache.prepareTimed_rows
#print axioms Path2.CoalitionCache.prepareTimed_rows

#check Path2.CoalitionCache.prepareTimed_cost
#print axioms Path2.CoalitionCache.prepareTimed_cost

#check Path2.CoalitionCache.prepareTimed_unit_bound
#print axioms Path2.CoalitionCache.prepareTimed_unit_bound

#check Path2.CoalitionCache.key_lt
#print axioms Path2.CoalitionCache.key_lt

#check Path2.CoalitionCache.lookup_mask
#print axioms Path2.CoalitionCache.lookup_mask

#check Path2.CoalitionCache.lookup_spec
#print axioms Path2.CoalitionCache.lookup_spec

#check Path2.CoalitionCache.lookupTimed_value
#print axioms Path2.CoalitionCache.lookupTimed_value

#check Path2.CoalitionCache.lookupTimed_cost
#print axioms Path2.CoalitionCache.lookupTimed_cost

#check Path2.CoalitionCache.queryTimed_value
#print axioms Path2.CoalitionCache.queryTimed_value

#check Path2.CoalitionCache.queryTimed_cost
#print axioms Path2.CoalitionCache.queryTimed_cost

#check Path2.CoalitionCache.queryTimed_rows
#print axioms Path2.CoalitionCache.queryTimed_rows

#check Path2.CoalitionDirectory.prepareEntryTimed_shape
#print axioms Path2.CoalitionDirectory.prepareEntryTimed_shape

#check Path2.CoalitionDirectory.fillTimed_shapes
#print axioms Path2.CoalitionDirectory.fillTimed_shapes

#check Path2.CoalitionDirectory.fillTimed_cost
#print axioms Path2.CoalitionDirectory.fillTimed_cost

#check Path2.CoalitionDirectory.Table.size_eq
#print axioms Path2.CoalitionDirectory.Table.size_eq

#check Path2.CoalitionDirectory.prepareTimed_shapes
#print axioms Path2.CoalitionDirectory.prepareTimed_shapes

#check Path2.CoalitionDirectory.prepareTimed_cost
#print axioms Path2.CoalitionDirectory.prepareTimed_cost

#check Path2.CoalitionDirectory.work_unit_bound
#print axioms Path2.CoalitionDirectory.work_unit_bound

#check Path2.CoalitionDirectory.prepareTimed_unit_bound
#print axioms Path2.CoalitionDirectory.prepareTimed_unit_bound

#check Path2.CoalitionDirectory.lookup_shape
#print axioms Path2.CoalitionDirectory.lookup_shape

#check Path2.CoalitionDirectory.lookupTimed_cost
#print axioms Path2.CoalitionDirectory.lookupTimed_cost

#check Path2.CoalitionDirectory.queryTimed_value
#print axioms Path2.CoalitionDirectory.queryTimed_value

#check Path2.CoalitionDirectory.queryTimed_cost
#print axioms Path2.CoalitionDirectory.queryTimed_cost

#check Path2.CoalitionDirectory.queryTimed_rows
#print axioms Path2.CoalitionDirectory.queryTimed_rows

#check Path2.CoalitionDirectory.prepareQueryTimed_unit_correct_bound
#print axioms Path2.CoalitionDirectory.prepareQueryTimed_unit_correct_bound

#check Path2.CoalitionDirectoryCGS.rows_positive
#print axioms Path2.CoalitionDirectoryCGS.rows_positive

#check Path2.CoalitionDirectoryCGS.prepareTimed_unit_linear
#print axioms Path2.CoalitionDirectoryCGS.prepareTimed_unit_linear

#check Path2.CoalitionDirectoryCGS.queryTimed_value
#print axioms Path2.CoalitionDirectoryCGS.queryTimed_value

#check Path2.CoalitionDirectoryCGS.queryTimed_semantic
#print axioms Path2.CoalitionDirectoryCGS.queryTimed_semantic

#check Path2.CoalitionDirectoryCGS.queryTimed_length
#print axioms Path2.CoalitionDirectoryCGS.queryTimed_length

#check Path2.CoalitionDirectoryCGS.queryTimed_cost
#print axioms Path2.CoalitionDirectoryCGS.queryTimed_cost

#check Path2.CoalitionDirectoryCGS.prepareQueryTimed_unit_correct_bound
#print axioms Path2.CoalitionDirectoryCGS.prepareQueryTimed_unit_correct_bound

/-! ## Move interfaces and tuple views -/

#check Path2.ProfileAdapters.getTimed_value
#print axioms Path2.ProfileAdapters.getTimed_value

#check Path2.ProfileAdapters.getTimed_cost
#print axioms Path2.ProfileAdapters.getTimed_cost

#check Path2.ProfileAdapters.getTimed_cost_le
#print axioms Path2.ProfileAdapters.getTimed_cost_le

#check Path2.ProfileAdapters.viewTimed_value
#print axioms Path2.ProfileAdapters.viewTimed_value

#check Path2.ProfileAdapters.viewTimed_cost
#print axioms Path2.ProfileAdapters.viewTimed_cost

#check Path2.ProfileAdapters.packTimed_value
#print axioms Path2.ProfileAdapters.packTimed_value

#check Path2.ProfileAdapters.packTimed_cost_le
#print axioms Path2.ProfileAdapters.packTimed_cost_le

#check Path2.ProfileAdapters.packTimed_roundtrip
#print axioms Path2.ProfileAdapters.packTimed_roundtrip

#check Path2.MaskAdapters.readTimed_value
#print axioms Path2.MaskAdapters.readTimed_value

#check Path2.MaskAdapters.readTimed_cost
#print axioms Path2.MaskAdapters.readTimed_cost

#check Path2.MaskAdapters.viewTimed_value
#print axioms Path2.MaskAdapters.viewTimed_value

#check Path2.MaskAdapters.viewTimed_cost
#print axioms Path2.MaskAdapters.viewTimed_cost

#check Path2.MaskAdapters.packTimed_value
#print axioms Path2.MaskAdapters.packTimed_value

#check Path2.MaskAdapters.packTimed_cost_le
#print axioms Path2.MaskAdapters.packTimed_cost_le

#check Path2.MaskAdapters.flip_code
#print axioms Path2.MaskAdapters.flip_code

#check Path2.MaskAdapters.flip_involution
#print axioms Path2.MaskAdapters.flip_involution

#check Path2.MaskAdapters.flipTimed_cost
#print axioms Path2.MaskAdapters.flipTimed_cost

#check Path2.MaskAdapters.equalTimed_correct
#print axioms Path2.MaskAdapters.equalTimed_correct

#check Path2.MaskAdapters.equalTimed_cost
#print axioms Path2.MaskAdapters.equalTimed_cost

#check Path2.CoalitionAdapters.selectedTimed_value
#print axioms Path2.CoalitionAdapters.selectedTimed_value

#check Path2.CoalitionAdapters.selectedTimed_cost
#print axioms Path2.CoalitionAdapters.selectedTimed_cost

#check Path2.CoalitionAdapters.viewTimed_value
#print axioms Path2.CoalitionAdapters.viewTimed_value

#check Path2.CoalitionAdapters.viewTimed_cost
#print axioms Path2.CoalitionAdapters.viewTimed_cost

#check Path2.CoalitionAdapters.mergeReadTimed_value
#print axioms Path2.CoalitionAdapters.mergeReadTimed_value

#check Path2.CoalitionAdapters.mergeReadTimed_cost
#print axioms Path2.CoalitionAdapters.mergeReadTimed_cost

#check Path2.CoalitionAdapters.combineTimed_value
#print axioms Path2.CoalitionAdapters.combineTimed_value

#check Path2.CoalitionAdapters.combineTimed_cost_le
#print axioms Path2.CoalitionAdapters.combineTimed_cost_le

#check Path2.CoalitionAdapters.mergeValue_eq_merge
#print axioms Path2.CoalitionAdapters.mergeValue_eq_merge

#check Path2.CoalitionAdapters.combineTimed_eq_combine
#print axioms Path2.CoalitionAdapters.combineTimed_eq_combine

#check Path2.CoalitionAdapters.combineTimed_decode
#print axioms Path2.CoalitionAdapters.combineTimed_decode

#check Path2.CoalitionTransition.queryTimed_value
#print axioms Path2.CoalitionTransition.queryTimed_value

#check Path2.CoalitionTransition.queryTimed_cost_le
#print axioms Path2.CoalitionTransition.queryTimed_cost_le

#check Path2.CoalitionTransition.queryTimed_unit_correct_bound
#print axioms Path2.CoalitionTransition.queryTimed_unit_correct_bound

#check Path2.CoalitionListViews.coordinate_radices
#print axioms Path2.CoalitionListViews.coordinate_radices

#check Path2.CoalitionListViews.radices_coordinate
#print axioms Path2.CoalitionListViews.radices_coordinate

#check Path2.CoalitionListViews.evalTimed_value
#print axioms Path2.CoalitionListViews.evalTimed_value

#check Path2.CoalitionListViews.evalTimed_cost
#print axioms Path2.CoalitionListViews.evalTimed_cost

#check Path2.CoalitionListViews.viewTimed_value
#print axioms Path2.CoalitionListViews.viewTimed_value

#check Path2.CoalitionListViews.viewTimed_cost
#print axioms Path2.CoalitionListViews.viewTimed_cost

#check Path2.CoalitionListViews.listTimed_value
#print axioms Path2.CoalitionListViews.listTimed_value

#check Path2.CoalitionListViews.listTimed_cost
#print axioms Path2.CoalitionListViews.listTimed_cost

#check Path2.CoalitionListViews.maskViewTimed_value
#print axioms Path2.CoalitionListViews.maskViewTimed_value

#check Path2.CoalitionListViews.maskViewTimed_cost
#print axioms Path2.CoalitionListViews.maskViewTimed_cost

#check Path2.CoalitionListViews.maskEvalTimed_cost
#print axioms Path2.CoalitionListViews.maskEvalTimed_cost

#check Path2.CoalitionListViews.masksTimed_value
#print axioms Path2.CoalitionListViews.masksTimed_value

#check Path2.CoalitionListViews.masksTimed_cost
#print axioms Path2.CoalitionListViews.masksTimed_cost

#check Path2.CoalitionListViews.equiv_radices
#print axioms Path2.CoalitionListViews.equiv_radices

#check Path2.CoalitionViewCache.values_rows
#print axioms Path2.CoalitionViewCache.values_rows

#check Path2.CoalitionViewCache.rowTimed_value
#print axioms Path2.CoalitionViewCache.rowTimed_value

#check Path2.CoalitionViewCache.rowTimed_cost
#print axioms Path2.CoalitionViewCache.rowTimed_cost

#check Path2.CoalitionViewCache.rowsTimed_value
#print axioms Path2.CoalitionViewCache.rowsTimed_value

#check Path2.CoalitionViewCache.rowsTimed_length
#print axioms Path2.CoalitionViewCache.rowsTimed_length

#check Path2.CoalitionViewCache.rowsTimed_unit_bound
#print axioms Path2.CoalitionViewCache.rowsTimed_unit_bound

#check Path2.CoalitionViewCache.Table.size_eq
#print axioms Path2.CoalitionViewCache.Table.size_eq

#check Path2.CoalitionViewCache.Table.coalitions_rows
#print axioms Path2.CoalitionViewCache.Table.coalitions_rows

#check Path2.CoalitionViewCache.prepareTimed_cost
#print axioms Path2.CoalitionViewCache.prepareTimed_cost

#check Path2.CoalitionViewCache.prepareTimed_unit_bound
#print axioms Path2.CoalitionViewCache.prepareTimed_unit_bound

#check Path2.CoalitionViewCache.key_lt
#print axioms Path2.CoalitionViewCache.key_lt

#check Path2.CoalitionViewCache.lookup_mask
#print axioms Path2.CoalitionViewCache.lookup_mask

#check Path2.CoalitionViewCache.lookup_spec
#print axioms Path2.CoalitionViewCache.lookup_spec

#check Path2.CoalitionViewCache.queryTimed_value
#print axioms Path2.CoalitionViewCache.queryTimed_value

#check Path2.CoalitionViewCache.queryTimed_cost
#print axioms Path2.CoalitionViewCache.queryTimed_cost

#check Path2.CoalitionViewCache.queryTimed_rows
#print axioms Path2.CoalitionViewCache.queryTimed_rows

#check Path2.CoalitionViewCache.values_radices
#print axioms Path2.CoalitionViewCache.values_radices

#check Path2.CoalitionViewCache.values_cast_radices
#print axioms Path2.CoalitionViewCache.values_cast_radices

#check Path2.CoalitionViewDirectory.fillTimed_shapes
#print axioms Path2.CoalitionViewDirectory.fillTimed_shapes

#check Path2.CoalitionViewDirectory.fillTimed_cost
#print axioms Path2.CoalitionViewDirectory.fillTimed_cost

#check Path2.CoalitionViewDirectory.Table.size_eq
#print axioms Path2.CoalitionViewDirectory.Table.size_eq

#check Path2.CoalitionViewDirectory.prepareTimed_cost
#print axioms Path2.CoalitionViewDirectory.prepareTimed_cost

#check Path2.CoalitionViewDirectory.work_unit_bound
#print axioms Path2.CoalitionViewDirectory.work_unit_bound

#check Path2.CoalitionViewDirectory.prepareTimed_unit_bound
#print axioms Path2.CoalitionViewDirectory.prepareTimed_unit_bound

#check Path2.CoalitionViewDirectory.lookup_shape
#print axioms Path2.CoalitionViewDirectory.lookup_shape

#check Path2.CoalitionViewDirectory.queryTimed_value
#print axioms Path2.CoalitionViewDirectory.queryTimed_value

#check Path2.CoalitionViewDirectory.queryTimed_cost
#print axioms Path2.CoalitionViewDirectory.queryTimed_cost

#check Path2.CoalitionViewDirectory.coalitionsTimed_value
#print axioms Path2.CoalitionViewDirectory.coalitionsTimed_value

#check Path2.CoalitionViewDirectory.coalitionsTimed_cost
#print axioms Path2.CoalitionViewDirectory.coalitionsTimed_cost

#check Path2.CoalitionViewDirectoryCGS.queryTimed_value
#print axioms Path2.CoalitionViewDirectoryCGS.queryTimed_value

#check Path2.CoalitionViewDirectoryCGS.queryTimed_rows
#print axioms Path2.CoalitionViewDirectoryCGS.queryTimed_rows

#check Path2.CoalitionViewDirectoryCGS.queryTimed_cost
#print axioms Path2.CoalitionViewDirectoryCGS.queryTimed_cost

#check Path2.CoalitionViewDirectoryCGS.prepareTimed_unit_linear
#print axioms Path2.CoalitionViewDirectoryCGS.prepareTimed_unit_linear

#check Path2.CoalitionViewDirectoryCGS.prepareQueryTimed_unit_correct_bound
#print axioms Path2.CoalitionViewDirectoryCGS.prepareQueryTimed_unit_correct_bound

/-! ## Concrete models and strategic replies -/

#check Path2.MaskInput.mapTimed_value
#print axioms Path2.MaskInput.mapTimed_value

#check Path2.MaskInput.mapped_size
#print axioms Path2.MaskInput.mapped_size

#check Path2.MaskInput.mapped_meaning
#print axioms Path2.MaskInput.mapped_meaning

#check Path2.MaskInput.coalitionCount_le
#print axioms Path2.MaskInput.coalitionCount_le

#check Path2.MaskInput.mapTimed_cost
#print axioms Path2.MaskInput.mapTimed_cost

#check Path2.MaskInput.mapTimed_linear
#print axioms Path2.MaskInput.mapTimed_linear

#check Path2.MaskInput.mapTimed_size
#print axioms Path2.MaskInput.mapTimed_size

#check Path2.MaskInput.mapTimed_meaning
#print axioms Path2.MaskInput.mapTimed_meaning

#check Path2.MaskInput.runTimed_true_iff_models
#print axioms Path2.MaskInput.runTimed_true_iff_models

#check Path2.MaskInput.runTimed_cost_separated
#print axioms Path2.MaskInput.runTimed_cost_separated

#check Path2.MaskInput.runTimed_linear
#print axioms Path2.MaskInput.runTimed_linear

#check Path2.MaskInput.unit_correct_cost
#print axioms Path2.MaskInput.unit_correct_cost

#check Path2.ConcreteModel.prepareTimed_bound
#print axioms Path2.ConcreteModel.prepareTimed_bound

#check Path2.ConcreteModel.movesTimed_value
#print axioms Path2.ConcreteModel.movesTimed_value

#check Path2.ConcreteModel.movesTimed_cost
#print axioms Path2.ConcreteModel.movesTimed_cost

#check Path2.ConcreteModel.movesTimed_rows
#print axioms Path2.ConcreteModel.movesTimed_rows

#check Path2.ConcreteModel.movesTimed_length_le
#print axioms Path2.ConcreteModel.movesTimed_length_le

#check Path2.ConcreteModel.transitionTimed_value
#print axioms Path2.ConcreteModel.transitionTimed_value

#check Path2.ConcreteModel.transitionTimed_bound
#print axioms Path2.ConcreteModel.transitionTimed_bound

#check Path2.ConcreteModel.referenceListing_aligned
#print axioms Path2.ConcreteModel.referenceListing_aligned

#check Path2.ConcreteModel.moves_cast_map
#print axioms Path2.ConcreteModel.moves_cast_map

#check Path2.ConcreteModel.aligned_complement
#print axioms Path2.ConcreteModel.aligned_complement

#check Path2.ConcreteModel.movesTimed_semantic
#print axioms Path2.ConcreteModel.movesTimed_semantic

#check Path2.ConcreteModel.movesTimed_complement
#print axioms Path2.ConcreteModel.movesTimed_complement

#check Path2.ConcreteChoices.choiceTimed_erase
#print axioms Path2.ConcreteChoices.choiceTimed_erase

#check Path2.ConcreteChoices.choiceTimed_refines
#print axioms Path2.ConcreteChoices.choiceTimed_refines

#check Path2.ConcreteChoices.choiceTimed_length_le
#print axioms Path2.ConcreteChoices.choiceTimed_length_le

#check Path2.ConcreteChoices.choiceTimed_box_cost
#print axioms Path2.ConcreteChoices.choiceTimed_box_cost

#check Path2.ConcreteChoices.choiceTimed_diamond_cost
#print axioms Path2.ConcreteChoices.choiceTimed_diamond_cost

#check Path2.ConcreteChoices.choiceTimed_bound
#print axioms Path2.ConcreteChoices.choiceTimed_bound

#check Path2.ConcreteChoices.choiceTimed_correct_cost
#print axioms Path2.ConcreteChoices.choiceTimed_correct_cost

#check Path2.ConcreteResponses.query_lookup
#print axioms Path2.ConcreteResponses.query_lookup

#check Path2.ConcreteResponses.responseTimed_decode
#print axioms Path2.ConcreteResponses.responseTimed_decode

#check Path2.ConcreteResponses.responseTimed_length
#print axioms Path2.ConcreteResponses.responseTimed_length

#check Path2.ConcreteResponses.responseTimed_bound
#print axioms Path2.ConcreteResponses.responseTimed_bound

#check Path2.ConcreteResponses.remainingTimed_decode
#print axioms Path2.ConcreteResponses.remainingTimed_decode

#check Path2.ConcreteResponses.remainingTimed_length
#print axioms Path2.ConcreteResponses.remainingTimed_length

#check Path2.ConcreteResponses.remainingTimed_bound
#print axioms Path2.ConcreteResponses.remainingTimed_bound

#check Path2.ConcreteResponses.remainingTimed_sound
#print axioms Path2.ConcreteResponses.remainingTimed_sound

#check Path2.ConcreteResponses.remainingTimed_complete
#print axioms Path2.ConcreteResponses.remainingTimed_complete

#check Path2.ConcreteResponses.remainingTimed_correct_cost
#print axioms Path2.ConcreteResponses.remainingTimed_correct_cost

/-! ## Coalition masks and symbolic compilation -/

#check Path2.PayloadMap.node_refsBelow
#print axioms Path2.PayloadMap.node_refsBelow

#check Path2.PayloadMap.built_store
#print axioms Path2.PayloadMap.built_store

#check Path2.PayloadMap.built_root
#print axioms Path2.PayloadMap.built_root

#check Path2.PayloadMap.store_empty
#print axioms Path2.PayloadMap.store_empty

#check Path2.PayloadMap.push_map
#print axioms Path2.PayloadMap.push_map

#check Path2.PayloadMap.rebase_map
#print axioms Path2.PayloadMap.rebase_map

#check Path2.PayloadMap.auxiliary_map
#print axioms Path2.PayloadMap.auxiliary_map

#check Path2.PayloadMap.build_map
#print axioms Path2.PayloadMap.build_map

#check Path2.PayloadMap.rowsWellFormed_map
#print axioms Path2.PayloadMap.rowsWellFormed_map

#check Path2.PayloadMap.compileProgram_map
#print axioms Path2.PayloadMap.compileProgram_map

#check Path2.PayloadMap.normalize_map
#print axioms Path2.PayloadMap.normalize_map

#check Path2.PayloadMap.compileInput_map
#print axioms Path2.PayloadMap.compileInput_map

#check Path2.PayloadMap.program_size
#print axioms Path2.PayloadMap.program_size

#check Path2.PayloadMap.program_root
#print axioms Path2.PayloadMap.program_root

#check Path2.PayloadMap.program_rows
#print axioms Path2.PayloadMap.program_rows

#check Path2.PayloadMap.initial_map
#print axioms Path2.PayloadMap.initial_map

#check Path2.PayloadMap.resolve_map
#print axioms Path2.PayloadMap.resolve_map

#check Path2.PayloadMap.lookup_map
#print axioms Path2.PayloadMap.lookup_map

#check Path2.PayloadMap.base_map
#print axioms Path2.PayloadMap.base_map

#check Path2.PayloadMap.dual_map
#print axioms Path2.PayloadMap.dual_map

#check Path2.PayloadMap.programNode_map
#print axioms Path2.PayloadMap.programNode_map

#check Path2.PayloadMap.accepting_map
#print axioms Path2.PayloadMap.accepting_map

#check Path2.PayloadMap.emit_map
#print axioms Path2.PayloadMap.emit_map

#check Path2.PayloadMap.programSchema_map
#print axioms Path2.PayloadMap.programSchema_map

#check Path2.PayloadMap.atoms_map
#print axioms Path2.PayloadMap.atoms_map

#check Path2.MaskProgram.input_map
#print axioms Path2.MaskProgram.input_map

#check Path2.MaskProgram.compiled_erasure
#print axioms Path2.MaskProgram.compiled_erasure

#check Path2.MaskProgram.prepareTimed_program
#print axioms Path2.MaskProgram.prepareTimed_program

#check Path2.MaskProgram.prepareTimed_erasure
#print axioms Path2.MaskProgram.prepareTimed_erasure

#check Path2.MaskProgram.prepareTimed_root
#print axioms Path2.MaskProgram.prepareTimed_root

#check Path2.MaskProgram.prepareTimed_rows
#print axioms Path2.MaskProgram.prepareTimed_rows

#check Path2.MaskProgram.prepareTimed_states
#print axioms Path2.MaskProgram.prepareTimed_states

#check Path2.MaskProgram.prepareTimed_bound
#print axioms Path2.MaskProgram.prepareTimed_bound

#check Path2.MaskProgram.mask_flip_correct
#print axioms Path2.MaskProgram.mask_flip_correct

#check Path2.MaskProgram.prepareTimed_accepts_iff
#print axioms Path2.MaskProgram.prepareTimed_accepts_iff

#check Path2.MaskEmission.emitTimed_value
#print axioms Path2.MaskEmission.emitTimed_value

#check Path2.MaskEmission.emitTimed_bound
#print axioms Path2.MaskEmission.emitTimed_bound

#check Path2.MaskEmission.schemaTimed_value
#print axioms Path2.MaskEmission.schemaTimed_value

#check Path2.MaskEmission.schemaTimed_bound
#print axioms Path2.MaskEmission.schemaTimed_bound

#check Path2.MaskEmission.schemaTimed_erasure
#print axioms Path2.MaskEmission.schemaTimed_erasure

#check Path2.MaskEmission.resolveTimed_value
#print axioms Path2.MaskEmission.resolveTimed_value

#check Path2.MaskEmission.resolveTimed_cost
#print axioms Path2.MaskEmission.resolveTimed_cost

#check Path2.MaskEmission.collectTimed_eq
#print axioms Path2.MaskEmission.collectTimed_eq

#check Path2.MaskEmission.collectTimed_value
#print axioms Path2.MaskEmission.collectTimed_value

#check Path2.MaskEmission.collectTimed_emit_bound
#print axioms Path2.MaskEmission.collectTimed_emit_bound

#check Path2.MaskEmission.atomsTimed_value
#print axioms Path2.MaskEmission.atomsTimed_value

#check Path2.MaskEmission.atomsTimed_erasure
#print axioms Path2.MaskEmission.atomsTimed_erasure

#check Path2.MaskEmission.atomsTimed_length
#print axioms Path2.MaskEmission.atomsTimed_length

#check Path2.MaskEmission.atomsTimed_bound
#print axioms Path2.MaskEmission.atomsTimed_bound

#check Path2.MaskEmission.atomsTimed_correct_cost
#print axioms Path2.MaskEmission.atomsTimed_correct_cost

/-! ## Support pruning and canonical vertices -/

#check Path2.MaskAtom.stateEqualTimed_correct
#print axioms Path2.MaskAtom.stateEqualTimed_correct

#check Path2.MaskAtom.equalTimed_correct
#print axioms Path2.MaskAtom.equalTimed_correct

#check Path2.MaskAtom.equalTimed_bound
#print axioms Path2.MaskAtom.equalTimed_bound

#check Path2.MaskAtom.erase_injective
#print axioms Path2.MaskAtom.erase_injective

#check Path2.MaskAtom.equalTimed_erasure
#print axioms Path2.MaskAtom.equalTimed_erasure

#check Path2.ListSupports.mem_erase
#print axioms Path2.ListSupports.mem_erase

#check Path2.ListSupports.erase_append
#print axioms Path2.ListSupports.erase_append

#check Path2.ListSupports.allWithTimed_value
#print axioms Path2.ListSupports.allWithTimed_value

#check Path2.ListSupports.allWithTimed_bound
#print axioms Path2.ListSupports.allWithTimed_bound

#check Path2.ListSupports.memberTimed_correct
#print axioms Path2.ListSupports.memberTimed_correct

#check Path2.ListSupports.memberTimed_bound
#print axioms Path2.ListSupports.memberTimed_bound

#check Path2.ListSupports.subsetTimed_correct
#print axioms Path2.ListSupports.subsetTimed_correct

#check Path2.ListSupports.subsetTimed_bound
#print axioms Path2.ListSupports.subsetTimed_bound

#check Path2.ListSupports.subsetTimed_small_bound
#print axioms Path2.ListSupports.subsetTimed_small_bound

#check Path2.ListSupports.implicationTimed_correct
#print axioms Path2.ListSupports.implicationTimed_correct

#check Path2.ListSupports.minimalTestTimed_correct
#print axioms Path2.ListSupports.minimalTestTimed_correct

#check Path2.ListSupports.map_filter
#print axioms Path2.ListSupports.map_filter

#check Path2.ListSupports.pruneTimed_erasure
#print axioms Path2.ListSupports.pruneTimed_erasure

#check Path2.ListSupports.pruneTimed_length
#print axioms Path2.ListSupports.pruneTimed_length

#check Path2.ListSupports.pruneTimed_support_length
#print axioms Path2.ListSupports.pruneTimed_support_length

#check Path2.ListSupports.pruneTimed_small_bound
#print axioms Path2.ListSupports.pruneTimed_small_bound

#check Path2.MaskSupports.crossTimed_value
#print axioms Path2.MaskSupports.crossTimed_value

#check Path2.MaskSupports.crossTimed_erasure
#print axioms Path2.MaskSupports.crossTimed_erasure

#check Path2.MaskSupports.candidateTimed_erasure
#print axioms Path2.MaskSupports.candidateTimed_erasure

#check Path2.MaskSupports.candidateTimed_emit_shape
#print axioms Path2.MaskSupports.candidateTimed_emit_shape

#check Path2.MaskSupports.candidateTimed_emit_bound
#print axioms Path2.MaskSupports.candidateTimed_emit_bound

#check Path2.MaskSupports.supportsTimed_erasure
#print axioms Path2.MaskSupports.supportsTimed_erasure

#check Path2.MaskSupports.supportsTimed_shape
#print axioms Path2.MaskSupports.supportsTimed_shape

#check Path2.MaskSupports.supportsTimed_bound
#print axioms Path2.MaskSupports.supportsTimed_bound

#check Path2.MaskSupports.supportsTimed_correct_cost
#print axioms Path2.MaskSupports.supportsTimed_correct_cost

#check Path2.CountedUnique.differentTimed_value
#print axioms Path2.CountedUnique.differentTimed_value

#check Path2.CountedUnique.uniqueTimed_mem
#print axioms Path2.CountedUnique.uniqueTimed_mem

#check Path2.CountedUnique.uniqueTimed_length
#print axioms Path2.CountedUnique.uniqueTimed_length

#check Path2.CountedUnique.uniqueTimed_erasure
#print axioms Path2.CountedUnique.uniqueTimed_erasure

#check Path2.CountedUnique.uniqueTimed_erased_nodup
#print axioms Path2.CountedUnique.uniqueTimed_erased_nodup

#check Path2.CountedUnique.uniqueTimed_bound
#print axioms Path2.CountedUnique.uniqueTimed_bound

#check Path2.CountedUnique.uniqueTimed_bounded_length
#print axioms Path2.CountedUnique.uniqueTimed_bounded_length

#check Path2.CountedUnique.supportEqualTimed_correct
#print axioms Path2.CountedUnique.supportEqualTimed_correct

#check Path2.CountedUnique.supportEqualTimed_small_bound
#print axioms Path2.CountedUnique.supportEqualTimed_small_bound

#check Path2.CountedUnique.traverseTimed_uniform_bound
#print axioms Path2.CountedUnique.traverseTimed_uniform_bound

#check Path2.CountedUnique.flatMap_length_bound
#print axioms Path2.CountedUnique.flatMap_length_bound

#check Path2.MaskCanonical.atomErase_eq_choice
#print axioms Path2.MaskCanonical.atomErase_eq_choice

#check Path2.MaskCanonical.supportsTimed_erasure
#print axioms Path2.MaskCanonical.supportsTimed_erasure

#check Path2.MaskCanonical.supportsTimed_shape
#print axioms Path2.MaskCanonical.supportsTimed_shape

#check Path2.MaskCanonical.supportsTimed_bound
#print axioms Path2.MaskCanonical.supportsTimed_bound

#check Path2.MaskCanonical.atomsTimed_erasure
#print axioms Path2.MaskCanonical.atomsTimed_erasure

#check Path2.MaskCanonical.atomsTimed_reference
#print axioms Path2.MaskCanonical.atomsTimed_reference

#check Path2.MaskCanonical.atomsTimed_length
#print axioms Path2.MaskCanonical.atomsTimed_length

#check Path2.MaskCanonical.atomsTimed_erased_nodup
#print axioms Path2.MaskCanonical.atomsTimed_erased_nodup

#check Path2.MaskCanonical.atomsTimed_bound
#print axioms Path2.MaskCanonical.atomsTimed_bound

#check Path2.MaskCanonical.rowsTimed_value
#print axioms Path2.MaskCanonical.rowsTimed_value

#check Path2.MaskCanonical.rowsTimed_erasure
#print axioms Path2.MaskCanonical.rowsTimed_erasure

#check Path2.MaskCanonical.rowsTimed_shape
#print axioms Path2.MaskCanonical.rowsTimed_shape

#check Path2.MaskCanonical.rowsTimed_bound
#print axioms Path2.MaskCanonical.rowsTimed_bound

#check Path2.MaskCanonical.rowsTimed_correct_cost
#print axioms Path2.MaskCanonical.rowsTimed_correct_cost

#check Path2.ConcreteCanonical.atomBlockTimed_erasure
#print axioms Path2.ConcreteCanonical.atomBlockTimed_erasure

#check Path2.ConcreteCanonical.atomBlockTimed_length
#print axioms Path2.ConcreteCanonical.atomBlockTimed_length

#check Path2.ConcreteCanonical.atomBlockTimed_bound
#print axioms Path2.ConcreteCanonical.atomBlockTimed_bound

#check Path2.ConcreteCanonical.supportBlockTimed_erasure
#print axioms Path2.ConcreteCanonical.supportBlockTimed_erasure

#check Path2.ConcreteCanonical.supportBlockTimed_length
#print axioms Path2.ConcreteCanonical.supportBlockTimed_length

#check Path2.ConcreteCanonical.supportBlockTimed_bound
#print axioms Path2.ConcreteCanonical.supportBlockTimed_bound

#check Path2.ConcreteCanonical.stateBlockTimed_erasure
#print axioms Path2.ConcreteCanonical.stateBlockTimed_erasure

#check Path2.ConcreteCanonical.stateBlockTimed_length
#print axioms Path2.ConcreteCanonical.stateBlockTimed_length

#check Path2.ConcreteCanonical.stateBlockTimed_bound
#print axioms Path2.ConcreteCanonical.stateBlockTimed_bound

#check Path2.ConcreteCanonical.stateBlockTimed_erased_nodup
#print axioms Path2.ConcreteCanonical.stateBlockTimed_erased_nodup

#check Path2.ConcreteCanonical.stateBlockTimed_correct_cost
#print axioms Path2.ConcreteCanonical.stateBlockTimed_correct_cost

#check Path2.ConcreteVertices.erase_sourceTag
#print axioms Path2.ConcreteVertices.erase_sourceTag

#check Path2.ConcreteVertices.programStatesTimed_value
#print axioms Path2.ConcreteVertices.programStatesTimed_value

#check Path2.ConcreteVertices.programStatesTimed_erasure
#print axioms Path2.ConcreteVertices.programStatesTimed_erasure

#check Path2.ConcreteVertices.programStatesTimed_length
#print axioms Path2.ConcreteVertices.programStatesTimed_length

#check Path2.ConcreteVertices.programStatesTimed_bound
#print axioms Path2.ConcreteVertices.programStatesTimed_bound

#check Path2.ConcreteVertices.volume_eq
#print axioms Path2.ConcreteVertices.volume_eq

#check Path2.ConcreteVertices.states_le_volume
#print axioms Path2.ConcreteVertices.states_le_volume

#check Path2.ConcreteVertices.one_le_volume
#print axioms Path2.ConcreteVertices.one_le_volume

#check Path2.ConcreteVertices.stateBlockTimed_erasure
#print axioms Path2.ConcreteVertices.stateBlockTimed_erasure

#check Path2.ConcreteVertices.stateBlockTimed_length
#print axioms Path2.ConcreteVertices.stateBlockTimed_length

#check Path2.ConcreteVertices.stateBlockTimed_bound
#print axioms Path2.ConcreteVertices.stateBlockTimed_bound

#check Path2.ConcreteVertices.familyTimed_erasure
#print axioms Path2.ConcreteVertices.familyTimed_erasure

#check Path2.ConcreteVertices.familyTimed_length
#print axioms Path2.ConcreteVertices.familyTimed_length

#check Path2.ConcreteVertices.familyTimed_bound
#print axioms Path2.ConcreteVertices.familyTimed_bound

#check Path2.ConcreteVertices.familiesTimed_erasure
#print axioms Path2.ConcreteVertices.familiesTimed_erasure

#check Path2.ConcreteVertices.familiesTimed_length
#print axioms Path2.ConcreteVertices.familiesTimed_length

#check Path2.ConcreteVertices.familiesTimed_bound
#print axioms Path2.ConcreteVertices.familiesTimed_bound

#check Path2.ConcreteVertices.verticesTimed_erasure
#print axioms Path2.ConcreteVertices.verticesTimed_erasure

#check Path2.ConcreteVertices.verticesTimed_erased_nodup
#print axioms Path2.ConcreteVertices.verticesTimed_erased_nodup

#check Path2.ConcreteVertices.nodup_of_map
#print axioms Path2.ConcreteVertices.nodup_of_map

#check Path2.ConcreteVertices.verticesTimed_nodup
#print axioms Path2.ConcreteVertices.verticesTimed_nodup

#check Path2.ConcreteVertices.verticesTimed_complete
#print axioms Path2.ConcreteVertices.verticesTimed_complete

#check Path2.ConcreteVertices.verticesTimed_length
#print axioms Path2.ConcreteVertices.verticesTimed_length

#check Path2.ConcreteVertices.verticesTimed_bound
#print axioms Path2.ConcreteVertices.verticesTimed_bound

#check Path2.ConcreteVertices.verticesTimed_correct_cost
#print axioms Path2.ConcreteVertices.verticesTimed_correct_cost

#check Path2.ConcreteVertices.numberedTimed_erase
#print axioms Path2.ConcreteVertices.numberedTimed_erase

#check Path2.ConcreteVertices.numberedTimed_at
#print axioms Path2.ConcreteVertices.numberedTimed_at

#check Path2.ConcreteVertices.numberedTimed_length
#print axioms Path2.ConcreteVertices.numberedTimed_length

#check Path2.ConcreteVertices.numberedTimed_bound
#print axioms Path2.ConcreteVertices.numberedTimed_bound

#check Path2.ConcreteVertices.compiled_verticesTimed_length
#print axioms Path2.ConcreteVertices.compiled_verticesTimed_length

#check Path2.ConcreteVertices.compiled_numberedTimed_bound
#print axioms Path2.ConcreteVertices.compiled_numberedTimed_bound

/-! ## Position directories and edge destinations -/

#check Path2.ConcreteDirectories.position_scan_map
#print axioms Path2.ConcreteDirectories.position_scan_map

#check Path2.ConcreteDirectories.position_prepare_map
#print axioms Path2.ConcreteDirectories.position_prepare_map

#check Path2.ConcreteDirectories.parent_scan_map
#print axioms Path2.ConcreteDirectories.parent_scan_map

#check Path2.ConcreteDirectories.slot_erasure
#print axioms Path2.ConcreteDirectories.slot_erasure

#check Path2.ConcreteDirectories.vertexKey_erasure
#print axioms Path2.ConcreteDirectories.vertexKey_erasure

#check Path2.ConcreteDirectories.erase_state_eq
#print axioms Path2.ConcreteDirectories.erase_state_eq

#check Path2.ConcreteDirectories.directory_erasure
#print axioms Path2.ConcreteDirectories.directory_erasure

#check Path2.ConcreteDirectories.directory_lookup_spec
#print axioms Path2.ConcreteDirectories.directory_lookup_spec

#check Path2.ConcreteDirectories.stateOffset_spec
#print axioms Path2.ConcreteDirectories.stateOffset_spec

#check Path2.ConcreteDirectories.queryTimed_value
#print axioms Path2.ConcreteDirectories.queryTimed_value

#check Path2.ConcreteDirectories.queryTimed_cost
#print axioms Path2.ConcreteDirectories.queryTimed_cost

#check Path2.ConcreteDirectories.kind_erasure
#print axioms Path2.ConcreteDirectories.kind_erasure

#check Path2.ConcreteDirectories.parents_erasure
#print axioms Path2.ConcreteDirectories.parents_erasure

#check Path2.ConcreteDirectories.parents_sound
#print axioms Path2.ConcreteDirectories.parents_sound

#check Path2.ConcreteDirectories.parents_semantic_spec
#print axioms Path2.ConcreteDirectories.parents_semantic_spec

#check Path2.ConcreteDirectories.stateTimed_vertices
#print axioms Path2.ConcreteDirectories.stateTimed_vertices

#check Path2.ConcreteDirectories.stateTimed_directory_size
#print axioms Path2.ConcreteDirectories.stateTimed_directory_size

#check Path2.ConcreteDirectories.prepareTimed_vertices
#print axioms Path2.ConcreteDirectories.prepareTimed_vertices

#check Path2.ConcreteDirectories.prepareTimed_erase
#print axioms Path2.ConcreteDirectories.prepareTimed_erase

#check Path2.ConcreteDirectories.prepareTimed_entries_erasure
#print axioms Path2.ConcreteDirectories.prepareTimed_entries_erasure

#check Path2.ConcreteDirectories.prepareTimed_parent_spec
#print axioms Path2.ConcreteDirectories.prepareTimed_parent_spec

#check Path2.ConcreteDirectories.prepareTimed_covers
#print axioms Path2.ConcreteDirectories.prepareTimed_covers

#check Path2.ConcreteDirectories.prepareTimed_length
#print axioms Path2.ConcreteDirectories.prepareTimed_length

#check Path2.ConcreteDirectories.prepareTimed_bound
#print axioms Path2.ConcreteDirectories.prepareTimed_bound

#check Path2.ConcreteDirectories.compiled_prepareTimed_bound
#print axioms Path2.ConcreteDirectories.compiled_prepareTimed_bound

#check Path2.ConcreteEdgeTargets.query_refines
#print axioms Path2.ConcreteEdgeTargets.query_refines

#check Path2.ConcreteEdgeTargets.query_lookup
#print axioms Path2.ConcreteEdgeTargets.query_lookup

#check Path2.ConcreteEdgeTargets.countTimed_map
#print axioms Path2.ConcreteEdgeTargets.countTimed_map

#check Path2.ConcreteEdgeTargets.terminalsTimed_refines
#print axioms Path2.ConcreteEdgeTargets.terminalsTimed_refines

#check Path2.ConcreteEdgeTargets.terminalsTimed_cost
#print axioms Path2.ConcreteEdgeTargets.terminalsTimed_cost

#check Path2.ConcreteEdgeTargets.responseTimed_refines
#print axioms Path2.ConcreteEdgeTargets.responseTimed_refines

#check Path2.ConcreteEdgeTargets.choiceTimed_refines
#print axioms Path2.ConcreteEdgeTargets.choiceTimed_refines

#check Path2.ConcreteEdgeTargets.remainingTimed_decode
#print axioms Path2.ConcreteEdgeTargets.remainingTimed_decode

#check Path2.ConcreteEdgeTargets.remainingTimed_length
#print axioms Path2.ConcreteEdgeTargets.remainingTimed_length

#check Path2.ConcreteEdgeTargets.remainingTimed_bound
#print axioms Path2.ConcreteEdgeTargets.remainingTimed_bound

#check Path2.ConcreteEdgeTargets.indices_eq_of_decode
#print axioms Path2.ConcreteEdgeTargets.indices_eq_of_decode

#check Path2.ConcreteEdgeTargets.remainingTimed_refines
#print axioms Path2.ConcreteEdgeTargets.remainingTimed_refines

#check Path2.ConcreteEdges.bundle_mass
#print axioms Path2.ConcreteEdges.bundle_mass

#check Path2.ConcreteEdges.entries_mass
#print axioms Path2.ConcreteEdges.entries_mass

#check Path2.ConcreteEdges.recordTimed_value
#print axioms Path2.ConcreteEdges.recordTimed_value

#check Path2.ConcreteEdges.recordTimed_refines
#print axioms Path2.ConcreteEdges.recordTimed_refines

#check Path2.ConcreteEdges.recordTimed_length
#print axioms Path2.ConcreteEdges.recordTimed_length

#check Path2.ConcreteEdges.recordTimed_bound
#print axioms Path2.ConcreteEdges.recordTimed_bound

#check Path2.ConcreteEdges.buildTimed_refines
#print axioms Path2.ConcreteEdges.buildTimed_refines

#check Path2.ConcreteEdges.buildTimed_correspondence
#print axioms Path2.ConcreteEdges.buildTimed_correspondence

#check Path2.ConcreteEdges.buildTimed_length
#print axioms Path2.ConcreteEdges.buildTimed_length

#check Path2.ConcreteEdges.buildTimed_bound
#print axioms Path2.ConcreteEdges.buildTimed_bound

#check Path2.ConcreteEdges.prepared_good
#print axioms Path2.ConcreteEdges.prepared_good

#check Path2.ConcreteEdges.prepareTimed_vertices
#print axioms Path2.ConcreteEdges.prepareTimed_vertices

#check Path2.ConcreteEdges.prepareTimed_correspondence
#print axioms Path2.ConcreteEdges.prepareTimed_correspondence

#check Path2.ConcreteEdges.prepareTimed_endpoints
#print axioms Path2.ConcreteEdges.prepareTimed_endpoints

#check Path2.ConcreteEdges.prepareTimed_length
#print axioms Path2.ConcreteEdges.prepareTimed_length

#check Path2.ConcreteEdges.prepareTimed_bound
#print axioms Path2.ConcreteEdges.prepareTimed_bound

#check Path2.ConcreteEdges.compiled_prepareTimed_length
#print axioms Path2.ConcreteEdges.compiled_prepareTimed_length

#check Path2.ConcreteEdges.compiled_prepareTimed_bound
#print axioms Path2.ConcreteEdges.compiled_prepareTimed_bound

/-! ## Concrete adjacency and priorities -/

#check Path2.ConcreteAdjacency.prepared_edges_fit
#print axioms Path2.ConcreteAdjacency.prepared_edges_fit

#check Path2.ConcreteAdjacency.prepareTimed_vertices
#print axioms Path2.ConcreteAdjacency.prepareTimed_vertices

#check Path2.ConcreteAdjacency.prepareTimed_erasure
#print axioms Path2.ConcreteAdjacency.prepareTimed_erasure

#check Path2.ConcreteAdjacency.prepareTimed_vertexCount
#print axioms Path2.ConcreteAdjacency.prepareTimed_vertexCount

#check Path2.ConcreteAdjacency.prepareTimed_vertexCount_bound
#print axioms Path2.ConcreteAdjacency.prepareTimed_vertexCount_bound

#check Path2.ConcreteAdjacency.prepareTimed_rows_size
#print axioms Path2.ConcreteAdjacency.prepareTimed_rows_size

#check Path2.ConcreteAdjacency.prepareTimed_correspondence
#print axioms Path2.ConcreteAdjacency.prepareTimed_correspondence

#check Path2.ConcreteAdjacency.prepareTimed_targets_bounded
#print axioms Path2.ConcreteAdjacency.prepareTimed_targets_bounded

#check Path2.ConcreteAdjacency.prepareTimed_total
#print axioms Path2.ConcreteAdjacency.prepareTimed_total

#check Path2.ConcreteAdjacency.prepareTimed_query_correspondence
#print axioms Path2.ConcreteAdjacency.prepareTimed_query_correspondence

#check Path2.ConcreteAdjacency.prepareTimed_bound
#print axioms Path2.ConcreteAdjacency.prepareTimed_bound

#check Path2.ConcreteAdjacency.compiled_prepareTimed_bound
#print axioms Path2.ConcreteAdjacency.compiled_prepareTimed_bound

#check Path2.ConcreteMetadata.evalCell_map
#print axioms Path2.ConcreteMetadata.evalCell_map

#check Path2.ConcreteMetadata.packTimed_map
#print axioms Path2.ConcreteMetadata.packTimed_map

#check Path2.ConcreteMetadata.rankTimed_refines
#print axioms Path2.ConcreteMetadata.rankTimed_refines

#check Path2.ConcreteMetadata.rankTimed_cost
#print axioms Path2.ConcreteMetadata.rankTimed_cost

#check Path2.ConcreteMetadata.owner_erasure
#print axioms Path2.ConcreteMetadata.owner_erasure

#check Path2.ConcreteMetadata.record_refines
#print axioms Path2.ConcreteMetadata.record_refines

#check Path2.ConcreteMetadata.record_spec
#print axioms Path2.ConcreteMetadata.record_spec

#check Path2.ConcreteMetadata.assembleTimed_cost
#print axioms Path2.ConcreteMetadata.assembleTimed_cost

#check Path2.ConcreteMetadata.read_spec
#print axioms Path2.ConcreteMetadata.read_spec

#check Path2.ConcreteMetadata.read_erased
#print axioms Path2.ConcreteMetadata.read_erased

#check Path2.ConcreteMetadata.queryTimed_value
#print axioms Path2.ConcreteMetadata.queryTimed_value

#check Path2.ConcreteMetadata.queryTimed_cost
#print axioms Path2.ConcreteMetadata.queryTimed_cost

#check Path2.ConcreteMetadata.read_owner
#print axioms Path2.ConcreteMetadata.read_owner

#check Path2.ConcreteMetadata.read_priority_bound
#print axioms Path2.ConcreteMetadata.read_priority_bound

#check Path2.ConcreteMetadata.prepareTimed_graph
#print axioms Path2.ConcreteMetadata.prepareTimed_graph

#check Path2.ConcreteMetadata.prepareTimed_metadata_size
#print axioms Path2.ConcreteMetadata.prepareTimed_metadata_size

#check Path2.ConcreteMetadata.prepareTimed_nondecreasing
#print axioms Path2.ConcreteMetadata.prepareTimed_nondecreasing

#check Path2.ConcreteMetadata.prepareTimed_cost
#print axioms Path2.ConcreteMetadata.prepareTimed_cost

#check Path2.ConcreteMetadata.compiled_prepareTimed_additional
#print axioms Path2.ConcreteMetadata.compiled_prepareTimed_additional

#check Path2.ConcreteMetadata.compiled_prepareTimed_bound
#print axioms Path2.ConcreteMetadata.compiled_prepareTimed_bound

/-! ## Solver data and the initial decision -/

#check Path2.ConcreteCapped.compiled_rank_bound
#print axioms Path2.ConcreteCapped.compiled_rank_bound

#check Path2.ConcreteCapped.prepareTimed_values
#print axioms Path2.ConcreteCapped.prepareTimed_values

#check Path2.ConcreteCapped.prepareTimed_graph
#print axioms Path2.ConcreteCapped.prepareTimed_graph

#check Path2.ConcreteCapped.prepareTimed_cap
#print axioms Path2.ConcreteCapped.prepareTimed_cap

#check Path2.ConcreteCapped.prepareTimed_cost
#print axioms Path2.ConcreteCapped.prepareTimed_cost

#check Path2.ConcreteCapped.compiled_cap_bound
#print axioms Path2.ConcreteCapped.compiled_cap_bound

#check Path2.ConcreteCapped.compiled_vertexCount_bound
#print axioms Path2.ConcreteCapped.compiled_vertexCount_bound

#check Path2.ConcreteCapped.compiled_prepareTimed_bound
#print axioms Path2.ConcreteCapped.compiled_prepareTimed_bound

#check Path2.ConcreteSolverData.rows_bounded
#print axioms Path2.ConcreteSolverData.rows_bounded

#check Path2.ConcreteSolverData.predecessor_iff
#print axioms Path2.ConcreteSolverData.predecessor_iff

#check Path2.ConcreteSolverData.degree_pos
#print axioms Path2.ConcreteSolverData.degree_pos

#check Path2.ConcreteSolverData.prepareTimed_game
#print axioms Path2.ConcreteSolverData.prepareTimed_game

#check Path2.ConcreteSolverData.constructed_mass
#print axioms Path2.ConcreteSolverData.constructed_mass

#check Path2.ConcreteSolverData.prepared_pred_mass
#print axioms Path2.ConcreteSolverData.prepared_pred_mass

#check Path2.ConcreteSolverData.prepareTimed_cost
#print axioms Path2.ConcreteSolverData.prepareTimed_cost

#check Path2.ConcreteSolverData.compiled_prepareTimed_additional
#print axioms Path2.ConcreteSolverData.compiled_prepareTimed_additional

#check Path2.ConcreteSolverData.compiled_prepareTimed_bound
#print axioms Path2.ConcreteSolverData.compiled_prepareTimed_bound

#check Path2.ConcreteDecision.scheduleTimed_refines
#print axioms Path2.ConcreteDecision.scheduleTimed_refines

#check Path2.ConcreteDecision.labelledTimed_refines
#print axioms Path2.ConcreteDecision.labelledTimed_refines

#check Path2.ConcreteDecision.labelledTimed_all_assigned
#print axioms Path2.ConcreteDecision.labelledTimed_all_assigned

#check Path2.ConcreteDecision.label_true_iff_wins
#print axioms Path2.ConcreteDecision.label_true_iff_wins

#check Path2.ConcreteDecision.label_false_iff_wins
#print axioms Path2.ConcreteDecision.label_false_iff_wins

#check Path2.ConcreteDecision.initial_refines
#print axioms Path2.ConcreteDecision.initial_refines

#check Path2.ConcreteDecision.runTimed_refines
#print axioms Path2.ConcreteDecision.runTimed_refines

#check Path2.ConcreteDecision.compiled_runTimed_true_iff_models
#print axioms Path2.ConcreteDecision.compiled_runTimed_true_iff_models

#check Path2.ConcreteDecision.compiled_runTimed_false_iff_not_models
#print axioms Path2.ConcreteDecision.compiled_runTimed_false_iff_not_models

#check Path2.ConcreteDecision.runTimed_cost
#print axioms Path2.ConcreteDecision.runTimed_cost

#check Path2.ConcreteDecision.compiled_runTimed_bound
#print axioms Path2.ConcreteDecision.compiled_runTimed_bound

#check Path2.ConcreteDecision.prepared_true_iff_models
#print axioms Path2.ConcreteDecision.prepared_true_iff_models

#check Path2.ConcreteDecision.prepared_bound
#print axioms Path2.ConcreteDecision.prepared_bound

/-! ## Correctness and cost of the full procedure -/

#check Path2.ConcreteInputPrices.unit_labelCoefficient
#print axioms Path2.ConcreteInputPrices.unit_labelCoefficient

#check Path2.ConcreteInputPrices.unit_preparedConstant
#print axioms Path2.ConcreteInputPrices.unit_preparedConstant

#check Path2.ConcreteInputPrices.unit_preparedCoefficient
#print axioms Path2.ConcreteInputPrices.unit_preparedCoefficient

#check Path2.ConcreteInputPrices.unit_constant
#print axioms Path2.ConcreteInputPrices.unit_constant

#check Path2.ConcreteInputPrices.unit_coefficient
#print axioms Path2.ConcreteInputPrices.unit_coefficient

#check Path2.ConcreteInputDecision.prepared_true_iff_models
#print axioms Path2.ConcreteInputDecision.prepared_true_iff_models

#check Path2.ConcreteInputDecision.prepared_bound
#print axioms Path2.ConcreteInputDecision.prepared_bound

#check Path2.ConcreteInputDecision.runTimed_value
#print axioms Path2.ConcreteInputDecision.runTimed_value

#check Path2.ConcreteInputDecision.runTimed_cost
#print axioms Path2.ConcreteInputDecision.runTimed_cost

#check Path2.ConcreteInputDecision.runTimed_true_iff_models
#print axioms Path2.ConcreteInputDecision.runTimed_true_iff_models

#check Path2.ConcreteInputDecision.runTimed_false_iff_not_models
#print axioms Path2.ConcreteInputDecision.runTimed_false_iff_not_models

#check Path2.ConcreteInputDecision.runTimed_cost_separated
#print axioms Path2.ConcreteInputDecision.runTimed_cost_separated

#check Path2.ConcreteInputDecision.runTimed_linear
#print axioms Path2.ConcreteInputDecision.runTimed_linear

#check Path2.ConcreteInputDecision.volume_eq_input_mass
#print axioms Path2.ConcreteInputDecision.volume_eq_input_mass

#check Path2.ConcreteInputDecision.runTimed_input_linear
#print axioms Path2.ConcreteInputDecision.runTimed_input_linear

#check Path2.ConcreteInputDecision.runTimed_uniform
#print axioms Path2.ConcreteInputDecision.runTimed_uniform

#check Path2.ConcreteInputDecision.correct_cost
#print axioms Path2.ConcreteInputDecision.correct_cost

#check Path2.ConcreteInputDecision.unit_correct_cost
#print axioms Path2.ConcreteInputDecision.unit_correct_cost
