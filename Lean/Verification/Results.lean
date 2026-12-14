import ATLWeakGames

/-!
# Model-checking results

Each signature is followed by its axiom dependencies. The verification script checks
the reports against the inventory in `docs/EXPECTED_AXIOMS.json`.
-/

/-! ## Priorities, formula ranks and stabilization -/

#check ATLWeakGames.rejectionBit_le_one
#print axioms ATLWeakGames.rejectionBit_le_one

#check ATLWeakGames.priority_bound
#print axioms ATLWeakGames.priority_bound

#check ATLWeakGames.priority_even_iff_mark
#print axioms ATLWeakGames.priority_even_iff_mark

#check ATLWeakGames.priority_nondecreasing
#print axioms ATLWeakGames.priority_nondecreasing

#check ATLWeakGames.priority_cap_shift
#print axioms ATLWeakGames.priority_cap_shift

#check ATLWeakGames.playwise_recolouring
#print axioms ATLWeakGames.playwise_recolouring

#check ATLWeakGames.CompilerColouring.acceptingFlag_spec
#print axioms ATLWeakGames.CompilerColouring.acceptingFlag_spec

#check ATLWeakGames.CompilerColouring.indexedFlag_spec
#print axioms ATLWeakGames.CompilerColouring.indexedFlag_spec

#check ATLWeakGames.CompilerColouring.finite_rankedStep
#print axioms ATLWeakGames.CompilerColouring.finite_rankedStep

#check ATLWeakGames.CompilerColouring.compiled_priority_bound
#print axioms ATLWeakGames.CompilerColouring.compiled_priority_bound

#check ATLWeakGames.CompilerColouring.compiled_target_priority_nondecreasing
#print axioms ATLWeakGames.CompilerColouring.compiled_target_priority_nondecreasing

#check ATLWeakGames.CompilerColouring.compiled_configuration_even
#print axioms ATLWeakGames.CompilerColouring.compiled_configuration_even

#check ATLWeakGames.CompilerRank.rank_negate
#print axioms ATLWeakGames.CompilerRank.rank_negate

#check ATLWeakGames.CompilerRank.rank_le_nodeCount
#print axioms ATLWeakGames.CompilerRank.rank_le_nodeCount

#check ATLWeakGames.CompilerRank.delta_descent
#print axioms ATLWeakGames.CompilerRank.delta_descent

#check ATLWeakGames.CompilerRank.silent_strict
#print axioms ATLWeakGames.CompilerRank.silent_strict

#check ATLWeakGames.CompilerRank.candidate_rank_bound
#print axioms ATLWeakGames.CompilerRank.candidate_rank_bound

#check ATLWeakGames.CompilerRank.compiled_candidate_rank_bound
#print axioms ATLWeakGames.CompilerRank.compiled_candidate_rank_bound

#check ATLWeakGames.CompilerRank.occurs_map
#print axioms ATLWeakGames.CompilerRank.occurs_map

#check ATLWeakGames.CompilerRank.atomTarget_map
#print axioms ATLWeakGames.CompilerRank.atomTarget_map

#check ATLWeakGames.CompilerRank.strategic_map
#print axioms ATLWeakGames.CompilerRank.strategic_map

#check ATLWeakGames.CompilerRank.finite_target_descent
#print axioms ATLWeakGames.CompilerRank.finite_target_descent

#check ATLWeakGames.le_of_successive
#print axioms ATLWeakGames.le_of_successive

#check ATLWeakGames.eventually_constant_of_bounded_monotone
#print axioms ATLWeakGames.eventually_constant_of_bounded_monotone

#check ATLWeakGames.eventuallyEven_iff_infinitelyOften_even
#print axioms ATLWeakGames.eventuallyEven_iff_infinitelyOften_even

#check ATLWeakGames.infinitelyOften_iff_of_bounded_past
#print axioms ATLWeakGames.infinitelyOften_iff_of_bounded_past

/-! ## Occurrence ranks and the origin-tagged arena -/

#check ATLWeakGames.ProgramRank.occurs_iff_mem_atoms
#print axioms ATLWeakGames.ProgramRank.occurs_iff_mem_atoms

#check ATLWeakGames.ProgramRank.programFlag_spec
#print axioms ATLWeakGames.ProgramRank.programFlag_spec

#check ATLWeakGames.ProgramRank.support_atom_occurs
#print axioms ATLWeakGames.ProgramRank.support_atom_occurs

#check ATLWeakGames.ProgramRank.support_atom_occurs_programACG
#print axioms ATLWeakGames.ProgramRank.support_atom_occurs_programACG

#check ATLWeakGames.ProgramRank.support_atom_label_descent
#print axioms ATLWeakGames.ProgramRank.support_atom_label_descent

#check ATLWeakGames.ProgramRank.program_ranked_step_of_support
#print axioms ATLWeakGames.ProgramRank.program_ranked_step_of_support

#check ATLWeakGames.ProgramRank.program_silent_strict
#print axioms ATLWeakGames.ProgramRank.program_silent_strict

#check ATLWeakGames.ProgramRank.compiled_program_rank_bound
#print axioms ATLWeakGames.ProgramRank.compiled_program_rank_bound

#check ATLWeakGames.OriginArena.edge_source_valid
#print axioms ATLWeakGames.OriginArena.edge_source_valid

#check ATLWeakGames.OriginArena.edge_target_valid
#print axioms ATLWeakGames.OriginArena.edge_target_valid

#check ATLWeakGames.OriginArena.valid_has_successor
#print axioms ATLWeakGames.OriginArena.valid_has_successor

#check ATLWeakGames.OriginArena.edge_ranked
#print axioms ATLWeakGames.OriginArena.edge_ranked

#check ATLWeakGames.OriginArena.original_lifted
#print axioms ATLWeakGames.OriginArena.original_lifted

#check ATLWeakGames.OriginArena.edge_into_support
#print axioms ATLWeakGames.OriginArena.edge_into_support

#check ATLWeakGames.OriginArena.edge_into_atom
#print axioms ATLWeakGames.OriginArena.edge_into_atom

#check ATLWeakGames.OriginArena.edge_into_boxChoice
#print axioms ATLWeakGames.OriginArena.edge_into_boxChoice

#check ATLWeakGames.OriginArena.edge_into_diaChoice
#print axioms ATLWeakGames.OriginArena.edge_into_diaChoice

#check ATLWeakGames.OriginArena.marked_has_bounded_past
#print axioms ATLWeakGames.OriginArena.marked_has_bounded_past

#check ATLWeakGames.OriginArena.playwise_recolouring_origin
#print axioms ATLWeakGames.OriginArena.playwise_recolouring_origin

#check ATLWeakGames.OriginArena.compiled_playwise_recolouring
#print axioms ATLWeakGames.OriginArena.compiled_playwise_recolouring

#check ATLWeakGames.OriginArena.Projection.owner_erase
#print axioms ATLWeakGames.OriginArena.Projection.owner_erase

#check ATLWeakGames.OriginArena.Projection.originalMark_erase_buchi
#print axioms ATLWeakGames.OriginArena.Projection.originalMark_erase_buchi

#check ATLWeakGames.OriginArena.Projection.edge_erase
#print axioms ATLWeakGames.OriginArena.Projection.edge_erase

#check ATLWeakGames.OriginArena.Projection.successor_lift
#print axioms ATLWeakGames.OriginArena.Projection.successor_lift

/-! ## Strategy transport and weak acceptance -/

#check ATLWeakGames.OriginGame.eraseValid_owner
#print axioms ATLWeakGames.OriginGame.eraseValid_owner

#check ATLWeakGames.OriginGame.eraseValid_rej
#print axioms ATLWeakGames.OriginGame.eraseValid_rej

#check ATLWeakGames.OriginGame.eraseValid_edge
#print axioms ATLWeakGames.OriginGame.eraseValid_edge

#check ATLWeakGames.OriginGame.eraseValid_buchi
#print axioms ATLWeakGames.OriginGame.eraseValid_buchi

#check ATLWeakGames.OriginGame.lift_shared_edge
#print axioms ATLWeakGames.OriginGame.lift_shared_edge

#check ATLWeakGames.OriginGame.liftSharedStrategyOf_spec
#print axioms ATLWeakGames.OriginGame.liftSharedStrategyOf_spec

#check ATLWeakGames.OriginGame.liftSharedStrategyOf_valid
#print axioms ATLWeakGames.OriginGame.liftSharedStrategyOf_valid

#check ATLWeakGames.OriginGame.erase_play_valid
#print axioms ATLWeakGames.OriginGame.erase_play_valid

#check ATLWeakGames.OriginGame.erase_play_buchi_iff
#print axioms ATLWeakGames.OriginGame.erase_play_buchi_iff

#check ATLWeakGames.OriginGame.shared_win_implies_origin_win
#print axioms ATLWeakGames.OriginGame.shared_win_implies_origin_win

#check ATLWeakGames.OriginGame.shared_finitely_branching
#print axioms ATLWeakGames.OriginGame.shared_finitely_branching

#check ATLWeakGames.OriginGame.projectChoose_eq
#print axioms ATLWeakGames.OriginGame.projectChoose_eq

#check ATLWeakGames.OriginGame.projectChoose_legal
#print axioms ATLWeakGames.OriginGame.projectChoose_legal

#check ATLWeakGames.OriginGame.projectStep_acc
#print axioms ATLWeakGames.OriginGame.projectStep_acc

#check ATLWeakGames.OriginGame.projectStep_rej_spec
#print axioms ATLWeakGames.OriginGame.projectStep_rej_spec

#check ATLWeakGames.OriginGame.projectHistoryStrategy_valid
#print axioms ATLWeakGames.OriginGame.projectHistoryStrategy_valid

#check ATLWeakGames.OriginGame.projected_memory_relation
#print axioms ATLWeakGames.OriginGame.projected_memory_relation

#check ATLWeakGames.OriginGame.projected_trace_consistent
#print axioms ATLWeakGames.OriginGame.projected_trace_consistent

#check ATLWeakGames.OriginGame.origin_win_implies_shared_history
#print axioms ATLWeakGames.OriginGame.origin_win_implies_shared_history

#check ATLWeakGames.OriginGame.origin_win_implies_shared_win
#print axioms ATLWeakGames.OriginGame.origin_win_implies_shared_win

#check ATLWeakGames.OriginGame.origin_shared_win_iff
#print axioms ATLWeakGames.OriginGame.origin_shared_win_iff

#check ATLWeakGames.OriginWeakGame.origin_priority_bound
#print axioms ATLWeakGames.OriginWeakGame.origin_priority_bound

#check ATLWeakGames.OriginWeakGame.origin_priority_nondecreasing
#print axioms ATLWeakGames.OriginWeakGame.origin_priority_nondecreasing

#check ATLWeakGames.OriginWeakGame.legal_play_priority_stabilizes
#print axioms ATLWeakGames.OriginWeakGame.legal_play_priority_stabilizes

#check ATLWeakGames.OriginWeakGame.origin_objective_iff_weak
#print axioms ATLWeakGames.OriginWeakGame.origin_objective_iff_weak

#check ATLWeakGames.OriginWeakGame.winningStrategyAcc_iff
#print axioms ATLWeakGames.OriginWeakGame.winningStrategyAcc_iff

#check ATLWeakGames.OriginWeakGame.winningStrategyRej_iff
#print axioms ATLWeakGames.OriginWeakGame.winningStrategyRej_iff

#check ATLWeakGames.OriginWeakGame.historyWinningStrategyAcc_iff
#print axioms ATLWeakGames.OriginWeakGame.historyWinningStrategyAcc_iff

#check ATLWeakGames.OriginWeakGame.historyWinningStrategyRej_iff
#print axioms ATLWeakGames.OriginWeakGame.historyWinningStrategyRej_iff

#check ATLWeakGames.OriginWeakGame.origin_buchi_win_iff_weak_win
#print axioms ATLWeakGames.OriginWeakGame.origin_buchi_win_iff_weak_win

#check ATLWeakGames.OriginWeakGame.origin_buchi_rej_iff_weak_rej
#print axioms ATLWeakGames.OriginWeakGame.origin_buchi_rej_iff_weak_rej

#check ATLWeakGames.OriginWeakGame.compiled_origin_buchi_win_iff_weak_win
#print axioms ATLWeakGames.OriginWeakGame.compiled_origin_buchi_win_iff_weak_win

#check ATLWeakGames.OriginWeakGame.compiled_origin_buchi_rej_iff_weak_rej
#print axioms ATLWeakGames.OriginWeakGame.compiled_origin_buchi_rej_iff_weak_rej

#check ATLWeakGames.OriginWeakGame.compiled_priority_bound
#print axioms ATLWeakGames.OriginWeakGame.compiled_priority_bound

#check ATLWeakGames.OriginWeakGame.compiled_priority_nondecreasing
#print axioms ATLWeakGames.OriginWeakGame.compiled_priority_nondecreasing

#check ATLWeakGames.OriginWeakGame.compiled_shared_buchi_win_iff_weak_win
#print axioms ATLWeakGames.OriginWeakGame.compiled_shared_buchi_win_iff_weak_win

#check ATLWeakGames.SharedIndexedGame.vertexAt_indexOf
#print axioms ATLWeakGames.SharedIndexedGame.vertexAt_indexOf

#check ATLWeakGames.SharedIndexedGame.indexOf_vertexAt
#print axioms ATLWeakGames.SharedIndexedGame.indexOf_vertexAt

#check ATLWeakGames.SharedIndexedGame.indexed_owner_iff
#print axioms ATLWeakGames.SharedIndexedGame.indexed_owner_iff

#check ATLWeakGames.SharedIndexedGame.indexed_edge_iff
#print axioms ATLWeakGames.SharedIndexedGame.indexed_edge_iff

#check ATLWeakGames.SharedIndexedGame.indexed_buchi_iff
#print axioms ATLWeakGames.SharedIndexedGame.indexed_buchi_iff

#check ATLWeakGames.SharedIndexedGame.indexed_play_buchi_iff
#print axioms ATLWeakGames.SharedIndexedGame.indexed_play_buchi_iff

#check ATLWeakGames.SharedIndexedGame.restrictStrategy_spec
#print axioms ATLWeakGames.SharedIndexedGame.restrictStrategy_spec

#check ATLWeakGames.SharedIndexedGame.restrictStrategy_valid
#print axioms ATLWeakGames.SharedIndexedGame.restrictStrategy_valid

#check ATLWeakGames.SharedIndexedGame.shared_win_implies_indexed_win
#print axioms ATLWeakGames.SharedIndexedGame.shared_win_implies_indexed_win

#check ATLWeakGames.SharedIndexedGame.extendStrategy_valid
#print axioms ATLWeakGames.SharedIndexedGame.extendStrategy_valid

#check ATLWeakGames.SharedIndexedGame.shared_play_mem
#print axioms ATLWeakGames.SharedIndexedGame.shared_play_mem

#check ATLWeakGames.SharedIndexedGame.indexed_win_implies_shared_win
#print axioms ATLWeakGames.SharedIndexedGame.indexed_win_implies_shared_win

#check ATLWeakGames.SharedIndexedGame.indexed_shared_win_iff
#print axioms ATLWeakGames.SharedIndexedGame.indexed_shared_win_iff

#check ATLWeakGames.SharedIndexedGame.indexed_win_iff_semantic
#print axioms ATLWeakGames.SharedIndexedGame.indexed_win_iff_semantic

#check ATLWeakGames.SharedIndexedGame.shared_initial_win_iff_accepts
#print axioms ATLWeakGames.SharedIndexedGame.shared_initial_win_iff_accepts

#check ATLWeakGames.WeakAcceptance.erase_initialOrigin
#print axioms ATLWeakGames.WeakAcceptance.erase_initialOrigin

#check ATLWeakGames.WeakAcceptance.compiled_weak_initial_iff_accepts
#print axioms ATLWeakGames.WeakAcceptance.compiled_weak_initial_iff_accepts

#check ATLWeakGames.WeakAcceptance.compiled_weak_initial_iff_models
#print axioms ATLWeakGames.WeakAcceptance.compiled_weak_initial_iff_models

#check ATLWeakGames.WeakAcceptance.atl_weak_initial_iff_models
#print axioms ATLWeakGames.WeakAcceptance.atl_weak_initial_iff_models

/-! ## Enumeration and size bounds -/

#check ATLWeakGames.OriginEnumeration.mem_supportAtoms
#print axioms ATLWeakGames.OriginEnumeration.mem_supportAtoms

#check ATLWeakGames.OriginEnumeration.stateBlock_mem_vertices
#print axioms ATLWeakGames.OriginEnumeration.stateBlock_mem_vertices

#check ATLWeakGames.OriginEnumeration.supportBlock_mem_vertices
#print axioms ATLWeakGames.OriginEnumeration.supportBlock_mem_vertices

#check ATLWeakGames.OriginEnumeration.atomBlock_mem_vertices
#print axioms ATLWeakGames.OriginEnumeration.atomBlock_mem_vertices

#check ATLWeakGames.OriginEnumeration.mem_vertices_of_valid
#print axioms ATLWeakGames.OriginEnumeration.mem_vertices_of_valid

#check ATLWeakGames.OriginEnumeration.choiceVertices_valid
#print axioms ATLWeakGames.OriginEnumeration.choiceVertices_valid

#check ATLWeakGames.OriginEnumeration.valid_of_mem_vertices
#print axioms ATLWeakGames.OriginEnumeration.valid_of_mem_vertices

#check ATLWeakGames.OriginEnumeration.mem_vertices_iff_valid
#print axioms ATLWeakGames.OriginEnumeration.mem_vertices_iff_valid

#check ATLWeakGames.OriginEnumeration.valid_vertices_finite
#print axioms ATLWeakGames.OriginEnumeration.valid_vertices_finite

#check ATLWeakGames.OriginEnumeration.edge_mem_successorList
#print axioms ATLWeakGames.OriginEnumeration.edge_mem_successorList

#check ATLWeakGames.OriginEnumeration.successorList_edge
#print axioms ATLWeakGames.OriginEnumeration.successorList_edge

#check ATLWeakGames.OriginEnumeration.mem_successorList_iff_edge
#print axioms ATLWeakGames.OriginEnumeration.mem_successorList_iff_edge

#check ATLWeakGames.OriginEnumeration.successors_closed
#print axioms ATLWeakGames.OriginEnumeration.successors_closed

#check ATLWeakGames.OriginEnumeration.mem_edges_iff
#print axioms ATLWeakGames.OriginEnumeration.mem_edges_iff

#check ATLWeakGames.OriginEnumeration.successorList_total
#print axioms ATLWeakGames.OriginEnumeration.successorList_total

#check ATLWeakGames.OriginSize.listWeight_one
#print axioms ATLWeakGames.OriginSize.listWeight_one

#check ATLWeakGames.OriginSize.listWeight_append
#print axioms ATLWeakGames.OriginSize.listWeight_append

#check ATLWeakGames.OriginSize.sum_map_mul
#print axioms ATLWeakGames.OriginSize.sum_map_mul

#check ATLWeakGames.OriginSize.listWeight_flatMap_le
#print axioms ATLWeakGames.OriginSize.listWeight_flatMap_le

#check ATLWeakGames.OriginSize.listWeight_flatMap_const_le
#print axioms ATLWeakGames.OriginSize.listWeight_flatMap_const_le

#check ATLWeakGames.OriginSize.flatMap_length_le
#print axioms ATLWeakGames.OriginSize.flatMap_length_le

#check ATLWeakGames.OriginSize.supportAtoms_length_le
#print axioms ATLWeakGames.OriginSize.supportAtoms_length_le

#check ATLWeakGames.OriginSize.moves_length_le_joint
#print axioms ATLWeakGames.OriginSize.moves_length_le_joint

#check ATLWeakGames.OriginSize.choiceVertices_length_le
#print axioms ATLWeakGames.OriginSize.choiceVertices_length_le

#check ATLWeakGames.OriginSize.atomBlock_length_le
#print axioms ATLWeakGames.OriginSize.atomBlock_length_le

#check ATLWeakGames.OriginSize.supportBlock_length_le
#print axioms ATLWeakGames.OriginSize.supportBlock_length_le

#check ATLWeakGames.OriginSize.stateBlock_length_le
#print axioms ATLWeakGames.OriginSize.stateBlock_length_le

#check ATLWeakGames.OriginSize.vertices_weight_bound
#print axioms ATLWeakGames.OriginSize.vertices_weight_bound

#check ATLWeakGames.OriginSize.vertices_length_le
#print axioms ATLWeakGames.OriginSize.vertices_length_le

#check ATLWeakGames.OriginSize.rowMass_cons
#print axioms ATLWeakGames.OriginSize.rowMass_cons

#check ATLWeakGames.OriginSize.atomBlock_mass_le
#print axioms ATLWeakGames.OriginSize.atomBlock_mass_le

#check ATLWeakGames.OriginSize.supportBlock_mass_le
#print axioms ATLWeakGames.OriginSize.supportBlock_mass_le

#check ATLWeakGames.OriginSize.stateBlock_mass_le
#print axioms ATLWeakGames.OriginSize.stateBlock_mass_le

#check ATLWeakGames.OriginSize.edges_length_eq_mass
#print axioms ATLWeakGames.OriginSize.edges_length_eq_mass

#check ATLWeakGames.OriginSize.edges_length_le
#print axioms ATLWeakGames.OriginSize.edges_length_le

#check ATLWeakGames.OriginSize.compiled_vertices_length_le
#print axioms ATLWeakGames.OriginSize.compiled_vertices_length_le

#check ATLWeakGames.OriginSize.compiled_edges_length_le
#print axioms ATLWeakGames.OriginSize.compiled_edges_length_le

/-! ## Indexed programs and canonical positions -/

#check ATLWeakGames.IndexedProgram.packRowsTimed_size
#print axioms ATLWeakGames.IndexedProgram.packRowsTimed_size

#check ATLWeakGames.IndexedProgram.packRowsTimed_lookup
#print axioms ATLWeakGames.IndexedProgram.packRowsTimed_lookup

#check ATLWeakGames.IndexedProgram.packRowsTimed_cost
#print axioms ATLWeakGames.IndexedProgram.packRowsTimed_cost

#check ATLWeakGames.IndexedProgram.packRowsTimed_size_le_capacity
#print axioms ATLWeakGames.IndexedProgram.packRowsTimed_size_le_capacity

#check ATLWeakGames.IndexedProgram.prepareTimed_cost
#print axioms ATLWeakGames.IndexedProgram.prepareTimed_cost

#check ATLWeakGames.IndexedProgram.prepareTimed_compiled_bound
#print axioms ATLWeakGames.IndexedProgram.prepareTimed_compiled_bound

#check ATLWeakGames.IndexedProgram.base_eq
#print axioms ATLWeakGames.IndexedProgram.base_eq

#check ATLWeakGames.IndexedProgram.node_eq
#print axioms ATLWeakGames.IndexedProgram.node_eq

#check ATLWeakGames.IndexedProgram.schema_eq
#print axioms ATLWeakGames.IndexedProgram.schema_eq

#check ATLWeakGames.IndexedProgram.accepting_eq
#print axioms ATLWeakGames.IndexedProgram.accepting_eq

#check ATLWeakGames.IndexedProgram.nodeTimed_value
#print axioms ATLWeakGames.IndexedProgram.nodeTimed_value

#check ATLWeakGames.IndexedProgram.nodeTimed_cost
#print axioms ATLWeakGames.IndexedProgram.nodeTimed_cost

#check ATLWeakGames.IndexedProgram.schemaTimed_value
#print axioms ATLWeakGames.IndexedProgram.schemaTimed_value

#check ATLWeakGames.IndexedProgram.schemaTimed_cost
#print axioms ATLWeakGames.IndexedProgram.schemaTimed_cost

#check ATLWeakGames.IndexedSupports.supportTimed_value
#print axioms ATLWeakGames.IndexedSupports.supportTimed_value

#check ATLWeakGames.IndexedSupports.supportTimed_bound
#print axioms ATLWeakGames.IndexedSupports.supportTimed_bound

#check ATLWeakGames.IndexedSupports.supportTimed_mem_iff
#print axioms ATLWeakGames.IndexedSupports.supportTimed_mem_iff

#check ATLWeakGames.IndexedSupports.queryRowsTimed_value
#print axioms ATLWeakGames.IndexedSupports.queryRowsTimed_value

#check ATLWeakGames.IndexedSupports.queryRowsTimed_bound
#print axioms ATLWeakGames.IndexedSupports.queryRowsTimed_bound

#check ATLWeakGames.IndexedSupports.prepareAndQueryTimed_value
#print axioms ATLWeakGames.IndexedSupports.prepareAndQueryTimed_value

#check ATLWeakGames.IndexedSupports.prepareAndQueryTimed_bound
#print axioms ATLWeakGames.IndexedSupports.prepareAndQueryTimed_bound

#check ATLWeakGames.IndexedSupports.compiled_prepareAndQueryTimed_bound
#print axioms ATLWeakGames.IndexedSupports.compiled_prepareAndQueryTimed_bound

#check ATLWeakGames.PreparedOrigin.absorb_constant
#print axioms ATLWeakGames.PreparedOrigin.absorb_constant

#check ATLWeakGames.PreparedOrigin.flatMap_weighted_cost
#print axioms ATLWeakGames.PreparedOrigin.flatMap_weighted_cost

#check ATLWeakGames.PreparedOrigin.flatMap_weighted_length
#print axioms ATLWeakGames.PreparedOrigin.flatMap_weighted_length

#check ATLWeakGames.PreparedOrigin.schemaAtomsTimed_value
#print axioms ATLWeakGames.PreparedOrigin.schemaAtomsTimed_value

#check ATLWeakGames.PreparedOrigin.schemaAtomsTimed_emit_bound
#print axioms ATLWeakGames.PreparedOrigin.schemaAtomsTimed_emit_bound

#check ATLWeakGames.PreparedOrigin.atomsTimed_value
#print axioms ATLWeakGames.PreparedOrigin.atomsTimed_value

#check ATLWeakGames.PreparedOrigin.atomsTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.atomsTimed_bound

#check ATLWeakGames.PreparedOrigin.atomsTimed_length
#print axioms ATLWeakGames.PreparedOrigin.atomsTimed_length

#check ATLWeakGames.PreparedOrigin.choiceTimed_value
#print axioms ATLWeakGames.PreparedOrigin.choiceTimed_value

#check ATLWeakGames.PreparedOrigin.choiceTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.choiceTimed_bound

#check ATLWeakGames.PreparedOrigin.atomBlockTimed_value
#print axioms ATLWeakGames.PreparedOrigin.atomBlockTimed_value

#check ATLWeakGames.PreparedOrigin.atomBlockTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.atomBlockTimed_bound

#check ATLWeakGames.PreparedOrigin.supportBlockTimed_value
#print axioms ATLWeakGames.PreparedOrigin.supportBlockTimed_value

#check ATLWeakGames.PreparedOrigin.supportBlockTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.supportBlockTimed_bound

#check ATLWeakGames.PreparedOrigin.stateBlockTimed_value
#print axioms ATLWeakGames.PreparedOrigin.stateBlockTimed_value

#check ATLWeakGames.PreparedOrigin.stateBlockTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.stateBlockTimed_bound

#check ATLWeakGames.PreparedOrigin.stateFamilyTimed_length
#print axioms ATLWeakGames.PreparedOrigin.stateFamilyTimed_length

#check ATLWeakGames.PreparedOrigin.stateFamilyTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.stateFamilyTimed_bound

#check ATLWeakGames.PreparedOrigin.familiesTimed_length
#print axioms ATLWeakGames.PreparedOrigin.familiesTimed_length

#check ATLWeakGames.PreparedOrigin.familiesTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.familiesTimed_bound

#check ATLWeakGames.PreparedOrigin.verticesTimed_value
#print axioms ATLWeakGames.PreparedOrigin.verticesTimed_value

#check ATLWeakGames.PreparedOrigin.verticesTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.verticesTimed_bound

#check ATLWeakGames.PreparedOrigin.compiled_verticesTimed_bound
#print axioms ATLWeakGames.PreparedOrigin.compiled_verticesTimed_bound

#check ATLWeakGames.PreparedOrigin.mem_verticesTimed_iff_valid
#print axioms ATLWeakGames.PreparedOrigin.mem_verticesTimed_iff_valid

#check ATLWeakGames.PreparedOrigin.successorPrepared_value
#print axioms ATLWeakGames.PreparedOrigin.successorPrepared_value

#check ATLWeakGames.PreparedOrigin.mem_successorPrepared_iff_edge
#print axioms ATLWeakGames.PreparedOrigin.mem_successorPrepared_iff_edge

#check ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_erase
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_erase

#check ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_length
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_length

#check ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_cost
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_cost

#check ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_getElem
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_getElem

#check ATLWeakGames.OriginOccurrenceIndex.address_bounds
#print axioms ATLWeakGames.OriginOccurrenceIndex.address_bounds

#check ATLWeakGames.OriginOccurrenceIndex.address_injective
#print axioms ATLWeakGames.OriginOccurrenceIndex.address_injective

#check ATLWeakGames.OriginOccurrenceIndex.address_disjoint
#print axioms ATLWeakGames.OriginOccurrenceIndex.address_disjoint

#check ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_at
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberFromTimed_at

#check ATLWeakGames.OriginOccurrenceIndex.numberedVerticesTimed_erase
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberedVerticesTimed_erase

#check ATLWeakGames.OriginOccurrenceIndex.numberedVerticesTimed_at
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberedVerticesTimed_at

#check ATLWeakGames.OriginOccurrenceIndex.numberedVerticesTimed_bound
#print axioms ATLWeakGames.OriginOccurrenceIndex.numberedVerticesTimed_bound

#check ATLWeakGames.OriginOccurrenceIndex.compiled_numberedVerticesTimed_bound
#print axioms ATLWeakGames.OriginOccurrenceIndex.compiled_numberedVerticesTimed_bound

#check ATLWeakGames.OriginOccurrenceIndex.one_le_moveVolume
#print axioms ATLWeakGames.OriginOccurrenceIndex.one_le_moveVolume

#check ATLWeakGames.OriginOccurrenceIndex.compiled_numberedVerticesTimed_linear
#print axioms ATLWeakGames.OriginOccurrenceIndex.compiled_numberedVerticesTimed_linear

#check ATLWeakGames.LocalUnique.mem_unique
#print axioms ATLWeakGames.LocalUnique.mem_unique

#check ATLWeakGames.LocalUnique.unique_nodup
#print axioms ATLWeakGames.LocalUnique.unique_nodup

#check ATLWeakGames.LocalUnique.unique_length_le
#print axioms ATLWeakGames.LocalUnique.unique_length_le

#check ATLWeakGames.LocalUnique.uniqueTimed_value
#print axioms ATLWeakGames.LocalUnique.uniqueTimed_value

#check ATLWeakGames.LocalUnique.uniqueTimed_bound
#print axioms ATLWeakGames.LocalUnique.uniqueTimed_bound

#check ATLWeakGames.LocalUnique.uniqueTimed_bounded_length
#print axioms ATLWeakGames.LocalUnique.uniqueTimed_bounded_length

#check ATLWeakGames.LocalUnique.nodup_map_of_injective
#print axioms ATLWeakGames.LocalUnique.nodup_map_of_injective

#check ATLWeakGames.LocalUnique.nodup_flatMap_of_tag
#print axioms ATLWeakGames.LocalUnique.nodup_flatMap_of_tag

#check ATLWeakGames.OriginCanonical.supports_length_le
#print axioms ATLWeakGames.OriginCanonical.supports_length_le

#check ATLWeakGames.OriginCanonical.atoms_length_le
#print axioms ATLWeakGames.OriginCanonical.atoms_length_le

#check ATLWeakGames.OriginCanonical.mem_supportBlock
#print axioms ATLWeakGames.OriginCanonical.mem_supportBlock

#check ATLWeakGames.OriginCanonical.mem_stateBlock
#print axioms ATLWeakGames.OriginCanonical.mem_stateBlock

#check ATLWeakGames.OriginCanonical.mem_vertices
#print axioms ATLWeakGames.OriginCanonical.mem_vertices

#check ATLWeakGames.OriginCanonical.mem_vertices_iff_valid
#print axioms ATLWeakGames.OriginCanonical.mem_vertices_iff_valid

#check ATLWeakGames.OriginCanonical.choice_tags
#print axioms ATLWeakGames.OriginCanonical.choice_tags

#check ATLWeakGames.OriginCanonical.atomBlock_tags
#print axioms ATLWeakGames.OriginCanonical.atomBlock_tags

#check ATLWeakGames.OriginCanonical.supportBlock_tags
#print axioms ATLWeakGames.OriginCanonical.supportBlock_tags

#check ATLWeakGames.OriginCanonical.stateBlock_tag
#print axioms ATLWeakGames.OriginCanonical.stateBlock_tag

#check ATLWeakGames.OriginCanonical.choiceVertices_nodup
#print axioms ATLWeakGames.OriginCanonical.choiceVertices_nodup

#check ATLWeakGames.OriginCanonical.atomBlock_nodup
#print axioms ATLWeakGames.OriginCanonical.atomBlock_nodup

#check ATLWeakGames.OriginCanonical.supportBlock_nodup
#print axioms ATLWeakGames.OriginCanonical.supportBlock_nodup

#check ATLWeakGames.OriginCanonical.stateBlock_nodup
#print axioms ATLWeakGames.OriginCanonical.stateBlock_nodup

#check ATLWeakGames.OriginCanonical.programStateList_nodup
#print axioms ATLWeakGames.OriginCanonical.programStateList_nodup

#check ATLWeakGames.OriginCanonical.stateFamily_nodup
#print axioms ATLWeakGames.OriginCanonical.stateFamily_nodup

#check ATLWeakGames.OriginCanonical.vertices_nodup
#print axioms ATLWeakGames.OriginCanonical.vertices_nodup

#check ATLWeakGames.OriginCanonical.successors_closed
#print axioms ATLWeakGames.OriginCanonical.successors_closed

#check ATLWeakGames.OriginCanonical.mem_edges_iff
#print axioms ATLWeakGames.OriginCanonical.mem_edges_iff

#check ATLWeakGames.CanonicalConstruction.supportBlockTimed_value
#print axioms ATLWeakGames.CanonicalConstruction.supportBlockTimed_value

#check ATLWeakGames.CanonicalConstruction.supportBlockTimed_length
#print axioms ATLWeakGames.CanonicalConstruction.supportBlockTimed_length

#check ATLWeakGames.CanonicalConstruction.supportBlockTimed_bound
#print axioms ATLWeakGames.CanonicalConstruction.supportBlockTimed_bound

#check ATLWeakGames.CanonicalConstruction.stateBlockTimed_value
#print axioms ATLWeakGames.CanonicalConstruction.stateBlockTimed_value

#check ATLWeakGames.CanonicalConstruction.stateBlockTimed_length
#print axioms ATLWeakGames.CanonicalConstruction.stateBlockTimed_length

#check ATLWeakGames.CanonicalConstruction.stateBlockTimed_bound
#print axioms ATLWeakGames.CanonicalConstruction.stateBlockTimed_bound

#check ATLWeakGames.CanonicalConstruction.familyTimed_length
#print axioms ATLWeakGames.CanonicalConstruction.familyTimed_length

#check ATLWeakGames.CanonicalConstruction.familyTimed_bound
#print axioms ATLWeakGames.CanonicalConstruction.familyTimed_bound

#check ATLWeakGames.CanonicalConstruction.familiesTimed_length
#print axioms ATLWeakGames.CanonicalConstruction.familiesTimed_length

#check ATLWeakGames.CanonicalConstruction.familiesTimed_bound
#print axioms ATLWeakGames.CanonicalConstruction.familiesTimed_bound

#check ATLWeakGames.CanonicalConstruction.verticesTimed_value
#print axioms ATLWeakGames.CanonicalConstruction.verticesTimed_value

#check ATLWeakGames.CanonicalConstruction.verticesTimed_length
#print axioms ATLWeakGames.CanonicalConstruction.verticesTimed_length

#check ATLWeakGames.CanonicalConstruction.verticesTimed_bound
#print axioms ATLWeakGames.CanonicalConstruction.verticesTimed_bound

#check ATLWeakGames.CanonicalConstruction.compiled_verticesTimed_linear
#print axioms ATLWeakGames.CanonicalConstruction.compiled_verticesTimed_linear

#check ATLWeakGames.CanonicalIndex.decode_injective
#print axioms ATLWeakGames.CanonicalIndex.decode_injective

#check ATLWeakGames.CanonicalIndex.decode_surjective
#print axioms ATLWeakGames.CanonicalIndex.decode_surjective

#check ATLWeakGames.CanonicalIndex.decode_bijective
#print axioms ATLWeakGames.CanonicalIndex.decode_bijective

#check ATLWeakGames.CanonicalIndex.edge_destination_unique
#print axioms ATLWeakGames.CanonicalIndex.edge_destination_unique

#check ATLWeakGames.CanonicalIndex.numberedVerticesTimed_erase
#print axioms ATLWeakGames.CanonicalIndex.numberedVerticesTimed_erase

#check ATLWeakGames.CanonicalIndex.numberedVerticesTimed_bound
#print axioms ATLWeakGames.CanonicalIndex.numberedVerticesTimed_bound

#check ATLWeakGames.CanonicalIndex.compiled_numberedVerticesTimed_linear
#print axioms ATLWeakGames.CanonicalIndex.compiled_numberedVerticesTimed_linear

#check ATLWeakGames.CanonicalIndex.programSlot_lt
#print axioms ATLWeakGames.CanonicalIndex.programSlot_lt

#check ATLWeakGames.CanonicalIndex.programSlot_injective
#print axioms ATLWeakGames.CanonicalIndex.programSlot_injective

#check ATLWeakGames.CanonicalIndex.blockSlot_lt
#print axioms ATLWeakGames.CanonicalIndex.blockSlot_lt

#check ATLWeakGames.CanonicalIndex.blockSlot_injective
#print axioms ATLWeakGames.CanonicalIndex.blockSlot_injective

/-! ## Directories and parent offsets -/

#check ATLWeakGames.PositionDirectory.read_empty
#print axioms ATLWeakGames.PositionDirectory.read_empty

#check ATLWeakGames.PositionDirectory.read_write
#print axioms ATLWeakGames.PositionDirectory.read_write

#check ATLWeakGames.PositionDirectory.read_writeOption
#print axioms ATLWeakGames.PositionDirectory.read_writeOption

#check ATLWeakGames.PositionDirectory.scanTimed_cost
#print axioms ATLWeakGames.PositionDirectory.scanTimed_cost

#check ATLWeakGames.PositionDirectory.scanTimed_read_absent
#print axioms ATLWeakGames.PositionDirectory.scanTimed_read_absent

#check ATLWeakGames.PositionDirectory.scanTimed_read_at
#print axioms ATLWeakGames.PositionDirectory.scanTimed_read_at

#check ATLWeakGames.PositionDirectory.prepareTimed_cost
#print axioms ATLWeakGames.PositionDirectory.prepareTimed_cost

#check ATLWeakGames.PositionDirectory.prepareTimed_read_at
#print axioms ATLWeakGames.PositionDirectory.prepareTimed_read_at

#check ATLWeakGames.PositionDirectory.prepareTimed_read_absent
#print axioms ATLWeakGames.PositionDirectory.prepareTimed_read_absent

#check ATLWeakGames.OriginStateDirectory.vertexKey_some
#print axioms ATLWeakGames.OriginStateDirectory.vertexKey_some

#check ATLWeakGames.OriginStateDirectory.vertexKey_reflects
#print axioms ATLWeakGames.OriginStateDirectory.vertexKey_reflects

#check ATLWeakGames.OriginStateDirectory.states_length
#print axioms ATLWeakGames.OriginStateDirectory.states_length

#check ATLWeakGames.OriginStateDirectory.state_count_le_volume
#print axioms ATLWeakGames.OriginStateDirectory.state_count_le_volume

#check ATLWeakGames.OriginStateDirectory.compiled_directory_cells_bound
#print axioms ATLWeakGames.OriginStateDirectory.compiled_directory_cells_bound

#check ATLWeakGames.OriginStateDirectory.directory_lookup_spec
#print axioms ATLWeakGames.OriginStateDirectory.directory_lookup_spec

#check ATLWeakGames.OriginStateDirectory.prepareTimed_vertices
#print axioms ATLWeakGames.OriginStateDirectory.prepareTimed_vertices

#check ATLWeakGames.OriginStateDirectory.prepareTimed_directory_size
#print axioms ATLWeakGames.OriginStateDirectory.prepareTimed_directory_size

#check ATLWeakGames.OriginStateDirectory.stateOffset_spec
#print axioms ATLWeakGames.OriginStateDirectory.stateOffset_spec

#check ATLWeakGames.OriginStateDirectory.stateIndex_decode
#print axioms ATLWeakGames.OriginStateDirectory.stateIndex_decode

#check ATLWeakGames.OriginStateDirectory.queryTimed_decode
#print axioms ATLWeakGames.OriginStateDirectory.queryTimed_decode

#check ATLWeakGames.OriginStateDirectory.queryTimed_cost
#print axioms ATLWeakGames.OriginStateDirectory.queryTimed_cost

#check ATLWeakGames.OriginStateDirectory.prepareTimed_bound
#print axioms ATLWeakGames.OriginStateDirectory.prepareTimed_bound

#check ATLWeakGames.OriginStateDirectory.compiled_prepareTimed_linear
#print axioms ATLWeakGames.OriginStateDirectory.compiled_prepareTimed_linear

#check ATLWeakGames.ParentOffsets.parent_map
#print axioms ATLWeakGames.ParentOffsets.parent_map

#check ATLWeakGames.ParentOffsets.enter_map
#print axioms ATLWeakGames.ParentOffsets.enter_map

#check ATLWeakGames.ParentOffsets.finish_append
#print axioms ATLWeakGames.ParentOffsets.finish_append

#check ATLWeakGames.ParentOffsets.follows_append
#print axioms ATLWeakGames.ParentOffsets.follows_append

#check ATLWeakGames.ParentOffsets.follows_flatMap
#print axioms ATLWeakGames.ParentOffsets.follows_flatMap

#check ATLWeakGames.ParentOffsets.scanTimed_erase
#print axioms ATLWeakGames.ParentOffsets.scanTimed_erase

#check ATLWeakGames.ParentOffsets.scanTimed_length
#print axioms ATLWeakGames.ParentOffsets.scanTimed_length

#check ATLWeakGames.ParentOffsets.scanTimed_cost
#print axioms ATLWeakGames.ParentOffsets.scanTimed_cost

#check ATLWeakGames.ParentOffsets.scanTimed_parents
#print axioms ATLWeakGames.ParentOffsets.scanTimed_parents

#check ATLWeakGames.ParentOffsets.sound_empty
#print axioms ATLWeakGames.ParentOffsets.sound_empty

#check ATLWeakGames.ParentOffsets.sound_enter
#print axioms ATLWeakGames.ParentOffsets.sound_enter

#check ATLWeakGames.ParentOffsets.scanTimed_sound
#print axioms ATLWeakGames.ParentOffsets.scanTimed_sound

#check ATLWeakGames.OriginParentOffsets.choices_follow
#print axioms ATLWeakGames.OriginParentOffsets.choices_follow

#check ATLWeakGames.OriginParentOffsets.atomBlock_follows
#print axioms ATLWeakGames.OriginParentOffsets.atomBlock_follows

#check ATLWeakGames.OriginParentOffsets.supportBlock_follows
#print axioms ATLWeakGames.OriginParentOffsets.supportBlock_follows

#check ATLWeakGames.OriginParentOffsets.stateBlock_follows
#print axioms ATLWeakGames.OriginParentOffsets.stateBlock_follows

#check ATLWeakGames.OriginParentOffsets.vertices_follow
#print axioms ATLWeakGames.OriginParentOffsets.vertices_follow

#check ATLWeakGames.OriginParentOffsets.parentVertex_edge
#print axioms ATLWeakGames.OriginParentOffsets.parentVertex_edge

#check ATLWeakGames.OriginParentOffsets.scan_parent_spec
#print axioms ATLWeakGames.OriginParentOffsets.scan_parent_spec

#check ATLWeakGames.OriginParentOffsets.prepareTimed_vertices
#print axioms ATLWeakGames.OriginParentOffsets.prepareTimed_vertices

#check ATLWeakGames.OriginParentOffsets.prepareTimed_entries
#print axioms ATLWeakGames.OriginParentOffsets.prepareTimed_entries

#check ATLWeakGames.OriginParentOffsets.prepareTimed_erase
#print axioms ATLWeakGames.OriginParentOffsets.prepareTimed_erase

#check ATLWeakGames.OriginParentOffsets.prepareTimed_parent_spec
#print axioms ATLWeakGames.OriginParentOffsets.prepareTimed_parent_spec

#check ATLWeakGames.OriginParentOffsets.prepareTimed_covers
#print axioms ATLWeakGames.OriginParentOffsets.prepareTimed_covers

#check ATLWeakGames.OriginParentOffsets.prepareTimed_auxiliary_complete
#print axioms ATLWeakGames.OriginParentOffsets.prepareTimed_auxiliary_complete

#check ATLWeakGames.OriginParentOffsets.prepareTimed_bound
#print axioms ATLWeakGames.OriginParentOffsets.prepareTimed_bound

#check ATLWeakGames.OriginParentOffsets.compiled_prepareTimed_linear
#print axioms ATLWeakGames.OriginParentOffsets.compiled_prepareTimed_linear

/-! ## Edges and adjacency arrays -/

#check ATLWeakGames.OriginEdgeMass.supportBlock_mass
#print axioms ATLWeakGames.OriginEdgeMass.supportBlock_mass

#check ATLWeakGames.OriginEdgeMass.stateBlock_mass
#print axioms ATLWeakGames.OriginEdgeMass.stateBlock_mass

#check ATLWeakGames.OriginEdgeMass.vertices_mass
#print axioms ATLWeakGames.OriginEdgeMass.vertices_mass

#check ATLWeakGames.OriginEdgeTargets.countTimed_value
#print axioms ATLWeakGames.OriginEdgeTargets.countTimed_value

#check ATLWeakGames.OriginEdgeTargets.countTimed_cost
#print axioms ATLWeakGames.OriginEdgeTargets.countTimed_cost

#check ATLWeakGames.OriginEdgeTargets.append_two_at
#print axioms ATLWeakGames.OriginEdgeTargets.append_two_at

#check ATLWeakGames.OriginEdgeTargets.lookup_unique
#print axioms ATLWeakGames.OriginEdgeTargets.lookup_unique

#check ATLWeakGames.OriginEdgeTargets.canonical_terminals
#print axioms ATLWeakGames.OriginEdgeTargets.canonical_terminals

#check ATLWeakGames.OriginEdgeTargets.terminalsTimed_cost
#print axioms ATLWeakGames.OriginEdgeTargets.terminalsTimed_cost

#check ATLWeakGames.OriginEdgeTargets.remaining_subset
#print axioms ATLWeakGames.OriginEdgeTargets.remaining_subset

#check ATLWeakGames.OriginEdgeTargets.edge_split
#print axioms ATLWeakGames.OriginEdgeTargets.edge_split

#check ATLWeakGames.OriginEdgeTargets.remaining_length_le
#print axioms ATLWeakGames.OriginEdgeTargets.remaining_length_le

#check ATLWeakGames.OriginEdgeTargets.successor_length_pos
#print axioms ATLWeakGames.OriginEdgeTargets.successor_length_pos

#check ATLWeakGames.OriginEdgeTargets.query_lookup
#print axioms ATLWeakGames.OriginEdgeTargets.query_lookup

#check ATLWeakGames.OriginEdgeTargets.responseTimed_cost
#print axioms ATLWeakGames.OriginEdgeTargets.responseTimed_cost

#check ATLWeakGames.OriginEdgeTargets.responseTimed_decode
#print axioms ATLWeakGames.OriginEdgeTargets.responseTimed_decode

#check ATLWeakGames.OriginEdgeTargets.remainingTimed_decode
#print axioms ATLWeakGames.OriginEdgeTargets.remainingTimed_decode

#check ATLWeakGames.OriginEdgeTargets.remainingTimed_length
#print axioms ATLWeakGames.OriginEdgeTargets.remainingTimed_length

#check ATLWeakGames.OriginEdgeTargets.remainingTimed_bound
#print axioms ATLWeakGames.OriginEdgeTargets.remainingTimed_bound

#check ATLWeakGames.OriginEdgeTargets.remainingTimed_sound
#print axioms ATLWeakGames.OriginEdgeTargets.remainingTimed_sound

#check ATLWeakGames.OriginEdgeTargets.remainingTimed_complete
#print axioms ATLWeakGames.OriginEdgeTargets.remainingTimed_complete

#check ATLWeakGames.OriginIndexedEdges.recordTimed_value
#print axioms ATLWeakGames.OriginIndexedEdges.recordTimed_value

#check ATLWeakGames.OriginIndexedEdges.recordTimed_bound
#print axioms ATLWeakGames.OriginIndexedEdges.recordTimed_bound

#check ATLWeakGames.OriginIndexedEdges.prepared_good
#print axioms ATLWeakGames.OriginIndexedEdges.prepared_good

#check ATLWeakGames.OriginIndexedEdges.entry_valid
#print axioms ATLWeakGames.OriginIndexedEdges.entry_valid

#check ATLWeakGames.OriginIndexedEdges.entries_cover
#print axioms ATLWeakGames.OriginIndexedEdges.entries_cover

#check ATLWeakGames.OriginIndexedEdges.recordTimed_sound
#print axioms ATLWeakGames.OriginIndexedEdges.recordTimed_sound

#check ATLWeakGames.OriginIndexedEdges.records_complete
#print axioms ATLWeakGames.OriginIndexedEdges.records_complete

#check ATLWeakGames.OriginIndexedEdges.buildTimed_correspondence
#print axioms ATLWeakGames.OriginIndexedEdges.buildTimed_correspondence

#check ATLWeakGames.OriginIndexedEdges.buildTimed_bound
#print axioms ATLWeakGames.OriginIndexedEdges.buildTimed_bound

#check ATLWeakGames.OriginIndexedEdges.prepareTimed_vertices
#print axioms ATLWeakGames.OriginIndexedEdges.prepareTimed_vertices

#check ATLWeakGames.OriginIndexedEdges.prepareTimed_correspondence
#print axioms ATLWeakGames.OriginIndexedEdges.prepareTimed_correspondence

#check ATLWeakGames.OriginIndexedEdges.prepareTimed_endpoints
#print axioms ATLWeakGames.OriginIndexedEdges.prepareTimed_endpoints

#check ATLWeakGames.OriginIndexedEdges.prepareTimed_bound
#print axioms ATLWeakGames.OriginIndexedEdges.prepareTimed_bound

#check ATLWeakGames.OriginIndexedEdges.compiled_prepareTimed_linear
#print axioms ATLWeakGames.OriginIndexedEdges.compiled_prepareTimed_linear

#check ATLWeakGames.IndexedAdjacency.read_empty
#print axioms ATLWeakGames.IndexedAdjacency.read_empty

#check ATLWeakGames.IndexedAdjacency.read_push
#print axioms ATLWeakGames.IndexedAdjacency.read_push

#check ATLWeakGames.IndexedAdjacency.mem_push
#print axioms ATLWeakGames.IndexedAdjacency.mem_push

#check ATLWeakGames.IndexedAdjacency.scanTimed_cost
#print axioms ATLWeakGames.IndexedAdjacency.scanTimed_cost

#check ATLWeakGames.IndexedAdjacency.scanTimed_mem
#print axioms ATLWeakGames.IndexedAdjacency.scanTimed_mem

#check ATLWeakGames.IndexedAdjacency.prepareTimed_cost
#print axioms ATLWeakGames.IndexedAdjacency.prepareTimed_cost

#check ATLWeakGames.IndexedAdjacency.prepareTimed_mem
#print axioms ATLWeakGames.IndexedAdjacency.prepareTimed_mem

#check ATLWeakGames.IndexedAdjacency.prepareTimed_targets_bounded
#print axioms ATLWeakGames.IndexedAdjacency.prepareTimed_targets_bounded

#check ATLWeakGames.IndexedAdjacency.queryTimed_value
#print axioms ATLWeakGames.IndexedAdjacency.queryTimed_value

#check ATLWeakGames.IndexedAdjacency.queryTimed_cost
#print axioms ATLWeakGames.IndexedAdjacency.queryTimed_cost

#check ATLWeakGames.OriginAdjacency.record_length_le
#print axioms ATLWeakGames.OriginAdjacency.record_length_le

#check ATLWeakGames.OriginAdjacency.build_edges_length_le
#print axioms ATLWeakGames.OriginAdjacency.build_edges_length_le

#check ATLWeakGames.OriginAdjacency.edges_length_le
#print axioms ATLWeakGames.OriginAdjacency.edges_length_le

#check ATLWeakGames.OriginAdjacency.compiled_edges_length_le
#print axioms ATLWeakGames.OriginAdjacency.compiled_edges_length_le

#check ATLWeakGames.OriginAdjacency.prepared_edges_fit
#print axioms ATLWeakGames.OriginAdjacency.prepared_edges_fit

#check ATLWeakGames.OriginAdjacency.prepareTimed_vertices
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_vertices

#check ATLWeakGames.OriginAdjacency.prepareTimed_vertexCount
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_vertexCount

#check ATLWeakGames.OriginAdjacency.prepareTimed_rows_size
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_rows_size

#check ATLWeakGames.OriginAdjacency.prepareTimed_correspondence
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_correspondence

#check ATLWeakGames.OriginAdjacency.prepareTimed_targets_bounded
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_targets_bounded

#check ATLWeakGames.OriginAdjacency.prepareTimed_total
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_total

#check ATLWeakGames.OriginAdjacency.prepareTimed_query_correspondence
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_query_correspondence

#check ATLWeakGames.OriginAdjacency.prepareTimed_bound
#print axioms ATLWeakGames.OriginAdjacency.prepareTimed_bound

#check ATLWeakGames.OriginAdjacency.compiled_prepareTimed_linear
#print axioms ATLWeakGames.OriginAdjacency.compiled_prepareTimed_linear

/-! ## Ranks, priorities and the constructed game -/

#check ATLWeakGames.IndexedRank.evalCell_spec
#print axioms ATLWeakGames.IndexedRank.evalCell_spec

#check ATLWeakGames.IndexedRank.packTimed_size
#print axioms ATLWeakGames.IndexedRank.packTimed_size

#check ATLWeakGames.IndexedRank.packTimed_spec
#print axioms ATLWeakGames.IndexedRank.packTimed_spec

#check ATLWeakGames.IndexedRank.packTimed_cost
#print axioms ATLWeakGames.IndexedRank.packTimed_cost

#check ATLWeakGames.IndexedRank.prepareTimed_cost
#print axioms ATLWeakGames.IndexedRank.prepareTimed_cost

#check ATLWeakGames.IndexedRank.prepareTimed_compiled_bound
#print axioms ATLWeakGames.IndexedRank.prepareTimed_compiled_bound

#check ATLWeakGames.IndexedRank.query_spec
#print axioms ATLWeakGames.IndexedRank.query_spec

#check ATLWeakGames.IndexedRank.queryTimed_value
#print axioms ATLWeakGames.IndexedRank.queryTimed_value

#check ATLWeakGames.IndexedRank.queryTimed_cost
#print axioms ATLWeakGames.IndexedRank.queryTimed_cost

#check ATLWeakGames.OriginMetadata.record_spec
#print axioms ATLWeakGames.OriginMetadata.record_spec

#check ATLWeakGames.OriginMetadata.prepareTimed_graph
#print axioms ATLWeakGames.OriginMetadata.prepareTimed_graph

#check ATLWeakGames.OriginMetadata.prepareTimed_metadata_size
#print axioms ATLWeakGames.OriginMetadata.prepareTimed_metadata_size

#check ATLWeakGames.OriginMetadata.read_spec
#print axioms ATLWeakGames.OriginMetadata.read_spec

#check ATLWeakGames.OriginMetadata.queryTimed_value
#print axioms ATLWeakGames.OriginMetadata.queryTimed_value

#check ATLWeakGames.OriginMetadata.queryTimed_cost
#print axioms ATLWeakGames.OriginMetadata.queryTimed_cost

#check ATLWeakGames.OriginMetadata.read_owner
#print axioms ATLWeakGames.OriginMetadata.read_owner

#check ATLWeakGames.OriginMetadata.read_weak_priority
#print axioms ATLWeakGames.OriginMetadata.read_weak_priority

#check ATLWeakGames.OriginMetadata.read_priority_bound
#print axioms ATLWeakGames.OriginMetadata.read_priority_bound

#check ATLWeakGames.OriginMetadata.prepareTimed_nondecreasing
#print axioms ATLWeakGames.OriginMetadata.prepareTimed_nondecreasing

#check ATLWeakGames.OriginMetadata.prepareTimed_cost
#print axioms ATLWeakGames.OriginMetadata.prepareTimed_cost

#check ATLWeakGames.OriginMetadata.compiled_prepareTimed_additional
#print axioms ATLWeakGames.OriginMetadata.compiled_prepareTimed_additional

#check ATLWeakGames.OriginMetadata.compiled_prepareTimed_linear
#print axioms ATLWeakGames.OriginMetadata.compiled_prepareTimed_linear

#check ATLWeakGames.OriginMetadata.assembleTimed_cost
#print axioms ATLWeakGames.OriginMetadata.assembleTimed_cost

#check ATLWeakGames.RankCap.scanTimed_cost
#print axioms ATLWeakGames.RankCap.scanTimed_cost

#check ATLWeakGames.RankCap.scanTimed_covers
#print axioms ATLWeakGames.RankCap.scanTimed_covers

#check ATLWeakGames.RankCap.scanTimed_le
#print axioms ATLWeakGames.RankCap.scanTimed_le

#check ATLWeakGames.RankCap.cell_rank
#print axioms ATLWeakGames.RankCap.cell_rank

#check ATLWeakGames.RankCap.capTimed_covers
#print axioms ATLWeakGames.RankCap.capTimed_covers

#check ATLWeakGames.RankCap.capTimed_le
#print axioms ATLWeakGames.RankCap.capTimed_le

#check ATLWeakGames.RankCap.capTimed_cost
#print axioms ATLWeakGames.RankCap.capTimed_cost

#check ATLWeakGames.RankCap.compiled_capTimed_bound
#print axioms ATLWeakGames.RankCap.compiled_capTimed_bound

#check ATLWeakGames.CappedOrigin.prepareTimed_values
#print axioms ATLWeakGames.CappedOrigin.prepareTimed_values

#check ATLWeakGames.CappedOrigin.prepareTimed_cost
#print axioms ATLWeakGames.CappedOrigin.prepareTimed_cost

#check ATLWeakGames.CappedOrigin.compiled_cap_bound
#print axioms ATLWeakGames.CappedOrigin.compiled_cap_bound

#check ATLWeakGames.CappedOrigin.compiled_prepareTimed_linear
#print axioms ATLWeakGames.CappedOrigin.compiled_prepareTimed_linear

#check ATLWeakGames.GameTransport.winningAcc_forward
#print axioms ATLWeakGames.GameTransport.winningAcc_forward

#check ATLWeakGames.GameTransport.winningAcc_iff
#print axioms ATLWeakGames.GameTransport.winningAcc_iff

#check ATLWeakGames.ConstructedWeakGame.decode_lookup
#print axioms ATLWeakGames.ConstructedWeakGame.decode_lookup

#check ATLWeakGames.ConstructedWeakGame.decode_injective
#print axioms ATLWeakGames.ConstructedWeakGame.decode_injective

#check ATLWeakGames.ConstructedWeakGame.decode_surjective
#print axioms ATLWeakGames.ConstructedWeakGame.decode_surjective

#check ATLWeakGames.ConstructedWeakGame.owner_iff
#print axioms ATLWeakGames.ConstructedWeakGame.owner_iff

#check ATLWeakGames.ConstructedWeakGame.edge_iff
#print axioms ATLWeakGames.ConstructedWeakGame.edge_iff

#check ATLWeakGames.ConstructedWeakGame.colour_eq
#print axioms ATLWeakGames.ConstructedWeakGame.colour_eq

#check ATLWeakGames.ConstructedWeakGame.colour_nondecreasing
#print axioms ATLWeakGames.ConstructedWeakGame.colour_nondecreasing

#check ATLWeakGames.ConstructedWeakGame.play_win_iff
#print axioms ATLWeakGames.ConstructedWeakGame.play_win_iff

#check ATLWeakGames.ConstructedWeakGame.winningRegion_iff
#print axioms ATLWeakGames.ConstructedWeakGame.winningRegion_iff

#check ATLWeakGames.ConstructedWeakGame.initial_decode
#print axioms ATLWeakGames.ConstructedWeakGame.initial_decode

#check ATLWeakGames.ConstructedWeakGame.initialTimed_cost
#print axioms ATLWeakGames.ConstructedWeakGame.initialTimed_cost

#check ATLWeakGames.ConstructedWeakGame.initial_win_iff_accepts
#print axioms ATLWeakGames.ConstructedWeakGame.initial_win_iff_accepts

#check ATLWeakGames.ConstructedWeakGame.compiled_initial_win_iff_models
#print axioms ATLWeakGames.ConstructedWeakGame.compiled_initial_win_iff_models

#check ATLWeakGames.ConstructedWeakGame.prepared_initial_win_iff_models
#print axioms ATLWeakGames.ConstructedWeakGame.prepared_initial_win_iff_models

/-! ## Predecessor lists and degrees -/

#check ATLWeakGames.IndexedRowMass.prefix_zero
#print axioms ATLWeakGames.IndexedRowMass.prefix_zero

#check ATLWeakGames.IndexedRowMass.prefix_full
#print axioms ATLWeakGames.IndexedRowMass.prefix_full

#check ATLWeakGames.IndexedRowMass.prefix_succ
#print axioms ATLWeakGames.IndexedRowMass.prefix_succ

#check ATLWeakGames.IndexedRowMass.mass_empty
#print axioms ATLWeakGames.IndexedRowMass.mass_empty

#check ATLWeakGames.IndexedRowMass.mass_push
#print axioms ATLWeakGames.IndexedRowMass.mass_push

#check ATLWeakGames.IndexedRowMass.scanTimed_mass
#print axioms ATLWeakGames.IndexedRowMass.scanTimed_mass

#check ATLWeakGames.IndexedRowMass.prepareTimed_mass
#print axioms ATLWeakGames.IndexedRowMass.prepareTimed_mass

#check ATLWeakGames.IndexedSolverData.degree_zero
#print axioms ATLWeakGames.IndexedSolverData.degree_zero

#check ATLWeakGames.IndexedSolverData.degree_set
#print axioms ATLWeakGames.IndexedSolverData.degree_set

#check ATLWeakGames.IndexedSolverData.rowTimed_count
#print axioms ATLWeakGames.IndexedSolverData.rowTimed_count

#check ATLWeakGames.IndexedSolverData.rowTimed_cost
#print axioms ATLWeakGames.IndexedSolverData.rowTimed_cost

#check ATLWeakGames.IndexedSolverData.rowTimed_multiplicity
#print axioms ATLWeakGames.IndexedSolverData.rowTimed_multiplicity

#check ATLWeakGames.IndexedSolverData.rowTimed_bounded
#print axioms ATLWeakGames.IndexedSolverData.rowTimed_bounded

#check ATLWeakGames.IndexedSolverData.scanTimed_degree
#print axioms ATLWeakGames.IndexedSolverData.scanTimed_degree

#check ATLWeakGames.IndexedSolverData.scanTimed_multiplicity
#print axioms ATLWeakGames.IndexedSolverData.scanTimed_multiplicity

#check ATLWeakGames.IndexedSolverData.scanTimed_bounded
#print axioms ATLWeakGames.IndexedSolverData.scanTimed_bounded

#check ATLWeakGames.IndexedSolverData.scanTimed_cost
#print axioms ATLWeakGames.IndexedSolverData.scanTimed_cost

#check ATLWeakGames.IndexedSolverData.prepareTimed_degree
#print axioms ATLWeakGames.IndexedSolverData.prepareTimed_degree

#check ATLWeakGames.IndexedSolverData.prepareTimed_multiplicity
#print axioms ATLWeakGames.IndexedSolverData.prepareTimed_multiplicity

#check ATLWeakGames.IndexedSolverData.prepareTimed_mem
#print axioms ATLWeakGames.IndexedSolverData.prepareTimed_mem

#check ATLWeakGames.IndexedSolverData.prepareTimed_bounded
#print axioms ATLWeakGames.IndexedSolverData.prepareTimed_bounded

#check ATLWeakGames.IndexedSolverData.prepareTimed_cost
#print axioms ATLWeakGames.IndexedSolverData.prepareTimed_cost

#check ATLWeakGames.IndexedSolverData.degreeTimed_cost
#print axioms ATLWeakGames.IndexedSolverData.degreeTimed_cost

#check ATLWeakGames.OriginSolverData.rows_bounded
#print axioms ATLWeakGames.OriginSolverData.rows_bounded

#check ATLWeakGames.OriginSolverData.prepareTimed_game
#print axioms ATLWeakGames.OriginSolverData.prepareTimed_game

#check ATLWeakGames.OriginSolverData.predecessor_iff
#print axioms ATLWeakGames.OriginSolverData.predecessor_iff

#check ATLWeakGames.OriginSolverData.degree_pos
#print axioms ATLWeakGames.OriginSolverData.degree_pos

#check ATLWeakGames.OriginSolverData.constructed_mass
#print axioms ATLWeakGames.OriginSolverData.constructed_mass

#check ATLWeakGames.OriginSolverData.prepareTimed_cost
#print axioms ATLWeakGames.OriginSolverData.prepareTimed_cost

#check ATLWeakGames.OriginSolverData.compiled_prepareTimed_additional
#print axioms ATLWeakGames.OriginSolverData.compiled_prepareTimed_additional

#check ATLWeakGames.OriginSolverData.compiled_prepareTimed_linear
#print axioms ATLWeakGames.OriginSolverData.compiled_prepareTimed_linear

#check ATLWeakGames.OriginSolverData.prepared_initial_win_iff_models
#print axioms ATLWeakGames.OriginSolverData.prepared_initial_win_iff_models

/-! ## Queue operations and propagation -/

#check ATLWeakGames.WorkQueue.emptyTimed_done
#print axioms ATLWeakGames.WorkQueue.emptyTimed_done

#check ATLWeakGames.WorkQueue.emptyTimed_cost
#print axioms ATLWeakGames.WorkQueue.emptyTimed_cost

#check ATLWeakGames.WorkQueue.requestTimed_cursor
#print axioms ATLWeakGames.WorkQueue.requestTimed_cursor

#check ATLWeakGames.WorkQueue.requestTimed_mem
#print axioms ATLWeakGames.WorkQueue.requestTimed_mem

#check ATLWeakGames.WorkQueue.requestTimed_done
#print axioms ATLWeakGames.WorkQueue.requestTimed_done

#check ATLWeakGames.WorkQueue.requestTimed_cost
#print axioms ATLWeakGames.WorkQueue.requestTimed_cost

#check ATLWeakGames.WorkQueue.size_le
#print axioms ATLWeakGames.WorkQueue.size_le

#check ATLWeakGames.WorkQueue.cursor_le
#print axioms ATLWeakGames.WorkQueue.cursor_le

#check ATLWeakGames.WorkQueue.take_succ_lookup
#print axioms ATLWeakGames.WorkQueue.take_succ_lookup

#check ATLWeakGames.WorkQueue.lookup_not_mem_take
#print axioms ATLWeakGames.WorkQueue.lookup_not_mem_take

#check ATLWeakGames.WorkQueue.popTimed_none_iff
#print axioms ATLWeakGames.WorkQueue.popTimed_none_iff

#check ATLWeakGames.WorkQueue.popTimed_some
#print axioms ATLWeakGames.WorkQueue.popTimed_some

#check ATLWeakGames.WorkQueue.popTimed_cost
#print axioms ATLWeakGames.WorkQueue.popTimed_cost

#check ATLWeakGames.WorkQueue.popTimed_none_queue
#print axioms ATLWeakGames.WorkQueue.popTimed_none_queue

#check ATLWeakGames.RemainingCounters.remaining_nil
#print axioms ATLWeakGames.RemainingCounters.remaining_nil

#check ATLWeakGames.RemainingCounters.remaining_cons
#print axioms ATLWeakGames.RemainingCounters.remaining_cons

#check ATLWeakGames.RemainingCounters.remaining_zero_iff
#print axioms ATLWeakGames.RemainingCounters.remaining_zero_iff

#check ATLWeakGames.RemainingCounters.remaining_perm
#print axioms ATLWeakGames.RemainingCounters.remaining_perm

#check ATLWeakGames.RemainingCounters.decrement_read
#print axioms ATLWeakGames.RemainingCounters.decrement_read

#check ATLWeakGames.RemainingCounters.decrement_positive
#print axioms ATLWeakGames.RemainingCounters.decrement_positive

#check ATLWeakGames.RemainingCounters.decrement_zero_iff
#print axioms ATLWeakGames.RemainingCounters.decrement_zero_iff

#check ATLWeakGames.CounterPropagation.visitTimed_counts
#print axioms ATLWeakGames.CounterPropagation.visitTimed_counts

#check ATLWeakGames.CounterPropagation.visitTimed_done
#print axioms ATLWeakGames.CounterPropagation.visitTimed_done

#check ATLWeakGames.CounterPropagation.visitTimed_cursor
#print axioms ATLWeakGames.CounterPropagation.visitTimed_cursor

#check ATLWeakGames.CounterPropagation.visitTimed_mem
#print axioms ATLWeakGames.CounterPropagation.visitTimed_mem

#check ATLWeakGames.CounterPropagation.visitTimed_cost
#print axioms ATLWeakGames.CounterPropagation.visitTimed_cost

#check ATLWeakGames.CounterPropagation.rowTimed_degree
#print axioms ATLWeakGames.CounterPropagation.rowTimed_degree

#check ATLWeakGames.CounterPropagation.rowTimed_done
#print axioms ATLWeakGames.CounterPropagation.rowTimed_done

#check ATLWeakGames.CounterPropagation.rowTimed_cursor
#print axioms ATLWeakGames.CounterPropagation.rowTimed_cursor

#check ATLWeakGames.CounterPropagation.rowTimed_cost
#print axioms ATLWeakGames.CounterPropagation.rowTimed_cost

#check ATLWeakGames.CounterPropagation.stepTimed_tag
#print axioms ATLWeakGames.CounterPropagation.stepTimed_tag

#check ATLWeakGames.CounterPropagation.stepTimed_progress
#print axioms ATLWeakGames.CounterPropagation.stepTimed_progress

#check ATLWeakGames.CounterPropagation.stepTimed_invariant
#print axioms ATLWeakGames.CounterPropagation.stepTimed_invariant

#check ATLWeakGames.CounterPropagation.invariant_zero_iff
#print axioms ATLWeakGames.CounterPropagation.invariant_zero_iff

#check ATLWeakGames.CounterPropagation.remainingWork_le
#print axioms ATLWeakGames.CounterPropagation.remainingWork_le

#check ATLWeakGames.CounterPropagation.remainingWork_step
#print axioms ATLWeakGames.CounterPropagation.remainingWork_step

#check ATLWeakGames.CounterPropagation.stepTimed_cost_some
#print axioms ATLWeakGames.CounterPropagation.stepTimed_cost_some

#check ATLWeakGames.CounterPropagation.runTimed_invariant
#print axioms ATLWeakGames.CounterPropagation.runTimed_invariant

#check ATLWeakGames.CounterPropagation.runTimed_exhausted
#print axioms ATLWeakGames.CounterPropagation.runTimed_exhausted

#check ATLWeakGames.CounterPropagation.runTimed_cost_remaining
#print axioms ATLWeakGames.CounterPropagation.runTimed_cost_remaining

#check ATLWeakGames.CounterPropagation.runTimed_cost
#print axioms ATLWeakGames.CounterPropagation.runTimed_cost

#check ATLWeakGames.PredecessorMass.row_mass
#print axioms ATLWeakGames.PredecessorMass.row_mass

#check ATLWeakGames.PredecessorMass.scan_mass
#print axioms ATLWeakGames.PredecessorMass.scan_mass

#check ATLWeakGames.PredecessorMass.prepare_mass
#print axioms ATLWeakGames.PredecessorMass.prepare_mass

#check ATLWeakGames.OriginPropagation.initTimed_cost
#print axioms ATLWeakGames.OriginPropagation.initTimed_cost

#check ATLWeakGames.OriginPropagation.seedTimed_cost
#print axioms ATLWeakGames.OriginPropagation.seedTimed_cost

#check ATLWeakGames.OriginPropagation.runTimed_exhausted
#print axioms ATLWeakGames.OriginPropagation.runTimed_exhausted

#check ATLWeakGames.OriginPropagation.runTimed_zero_iff
#print axioms ATLWeakGames.OriginPropagation.runTimed_zero_iff

#check ATLWeakGames.OriginPropagation.runTimed_cost
#print axioms ATLWeakGames.OriginPropagation.runTimed_cost

#check ATLWeakGames.OriginPropagation.prepared_pred_mass
#print axioms ATLWeakGames.OriginPropagation.prepared_pred_mass

#check ATLWeakGames.OriginPropagation.compiled_runTimed_linear
#print axioms ATLWeakGames.OriginPropagation.compiled_runTimed_linear

#check ATLWeakGames.PropagationMembership.mem_take_imp_mem
#print axioms ATLWeakGames.PropagationMembership.mem_take_imp_mem

#check ATLWeakGames.PropagationMembership.done_mem
#print axioms ATLWeakGames.PropagationMembership.done_mem

#check ATLWeakGames.PropagationMembership.done_eq_items
#print axioms ATLWeakGames.PropagationMembership.done_eq_items

#check ATLWeakGames.PropagationMembership.popTimed_items
#print axioms ATLWeakGames.PropagationMembership.popTimed_items

#check ATLWeakGames.PropagationMembership.popTimed_mem
#print axioms ATLWeakGames.PropagationMembership.popTimed_mem

#check ATLWeakGames.PropagationMembership.transpose_edge
#print axioms ATLWeakGames.PropagationMembership.transpose_edge

#check ATLWeakGames.PropagationMembership.rowTimed_mem
#print axioms ATLWeakGames.PropagationMembership.rowTimed_mem

#check ATLWeakGames.PropagationMembership.stepTimed_none
#print axioms ATLWeakGames.PropagationMembership.stepTimed_none

#check ATLWeakGames.PropagationMembership.stepTimed_mem_some
#print axioms ATLWeakGames.PropagationMembership.stepTimed_mem_some

#check ATLWeakGames.PropagationMembership.stepTimed_degree_some
#print axioms ATLWeakGames.PropagationMembership.stepTimed_degree_some

#check ATLWeakGames.PropagationMembership.stepTimed_mono
#print axioms ATLWeakGames.PropagationMembership.stepTimed_mono

#check ATLWeakGames.PropagationMembership.runTimed_mono
#print axioms ATLWeakGames.PropagationMembership.runTimed_mono

#check ATLWeakGames.PropagationMembership.invariant_zero_fin
#print axioms ATLWeakGames.PropagationMembership.invariant_zero_fin

#check ATLWeakGames.PropagationMembership.invariant_zero_of_fin
#print axioms ATLWeakGames.PropagationMembership.invariant_zero_of_fin

/-! ## Attractors and positional strategies -/

#check ATLWeakGames.AttractorClosure.pre_mono
#print axioms ATLWeakGames.AttractorClosure.pre_mono

#check ATLWeakGames.AttractorClosure.region_seed
#print axioms ATLWeakGames.AttractorClosure.region_seed

#check ATLWeakGames.AttractorClosure.region_least
#print axioms ATLWeakGames.AttractorClosure.region_least

#check ATLWeakGames.AttractorClosure.region_closed
#print axioms ATLWeakGames.AttractorClosure.region_closed

#check ATLWeakGames.AttractorClosure.region_unfold
#print axioms ATLWeakGames.AttractorClosure.region_unfold

#check ATLWeakGames.AttractorClosure.stepTimed_settled
#print axioms ATLWeakGames.AttractorClosure.stepTimed_settled

#check ATLWeakGames.AttractorClosure.runTimed_settled
#print axioms ATLWeakGames.AttractorClosure.runTimed_settled

#check ATLWeakGames.AttractorClosure.exhausted_closed
#print axioms ATLWeakGames.AttractorClosure.exhausted_closed

#check ATLWeakGames.AttractorClosure.stepTimed_sound
#print axioms ATLWeakGames.AttractorClosure.stepTimed_sound

#check ATLWeakGames.AttractorClosure.runTimed_sound
#print axioms ATLWeakGames.AttractorClosure.runTimed_sound

#check ATLWeakGames.AttractorClosure.runTimed_region_iff
#print axioms ATLWeakGames.AttractorClosure.runTimed_region_iff

#check ATLWeakGames.SeededPropagation.seedTimed_mem
#print axioms ATLWeakGames.SeededPropagation.seedTimed_mem

#check ATLWeakGames.SeededPropagation.seedTimed_done
#print axioms ATLWeakGames.SeededPropagation.seedTimed_done

#check ATLWeakGames.SeededPropagation.seedTimed_cursor
#print axioms ATLWeakGames.SeededPropagation.seedTimed_cursor

#check ATLWeakGames.SeededPropagation.seedTimed_cost
#print axioms ATLWeakGames.SeededPropagation.seedTimed_cost

#check ATLWeakGames.SeededPropagation.initialTimed_mem
#print axioms ATLWeakGames.SeededPropagation.initialTimed_mem

#check ATLWeakGames.SeededPropagation.initialTimed_done
#print axioms ATLWeakGames.SeededPropagation.initialTimed_done

#check ATLWeakGames.SeededPropagation.initialTimed_cursor
#print axioms ATLWeakGames.SeededPropagation.initialTimed_cursor

#check ATLWeakGames.SeededPropagation.initialTimed_counts
#print axioms ATLWeakGames.SeededPropagation.initialTimed_counts

#check ATLWeakGames.SeededPropagation.initialTimed_invariant
#print axioms ATLWeakGames.SeededPropagation.initialTimed_invariant

#check ATLWeakGames.SeededPropagation.initialTimed_settled
#print axioms ATLWeakGames.SeededPropagation.initialTimed_settled

#check ATLWeakGames.SeededPropagation.initialTimed_cost
#print axioms ATLWeakGames.SeededPropagation.initialTimed_cost

#check ATLWeakGames.SeededPropagation.runTimed_invariant
#print axioms ATLWeakGames.SeededPropagation.runTimed_invariant

#check ATLWeakGames.SeededPropagation.runTimed_exhausted
#print axioms ATLWeakGames.SeededPropagation.runTimed_exhausted

#check ATLWeakGames.SeededPropagation.runTimed_region_iff
#print axioms ATLWeakGames.SeededPropagation.runTimed_region_iff

#check ATLWeakGames.SeededPropagation.runTimed_cost
#print axioms ATLWeakGames.SeededPropagation.runTimed_cost

#check ATLWeakGames.SeededPropagation.markedTimed_iff
#print axioms ATLWeakGames.SeededPropagation.markedTimed_iff

#check ATLWeakGames.SeededPropagation.markedTimed_cost
#print axioms ATLWeakGames.SeededPropagation.markedTimed_cost

#check ATLWeakGames.OriginAttractor.runTimed_exhausted
#print axioms ATLWeakGames.OriginAttractor.runTimed_exhausted

#check ATLWeakGames.OriginAttractor.runTimed_region_iff
#print axioms ATLWeakGames.OriginAttractor.runTimed_region_iff

#check ATLWeakGames.OriginAttractor.runTimed_mark_iff
#print axioms ATLWeakGames.OriginAttractor.runTimed_mark_iff

#check ATLWeakGames.OriginAttractor.owner_accept_iff
#print axioms ATLWeakGames.OriginAttractor.owner_accept_iff

#check ATLWeakGames.OriginAttractor.owner_reject_iff
#print axioms ATLWeakGames.OriginAttractor.owner_reject_iff

#check ATLWeakGames.OriginAttractor.runTimed_cost
#print axioms ATLWeakGames.OriginAttractor.runTimed_cost

#check ATLWeakGames.OriginAttractor.compiled_runTimed_linear
#print axioms ATLWeakGames.OriginAttractor.compiled_runTimed_linear

#check ATLWeakGames.AttractorRanks.layer_seed
#print axioms ATLWeakGames.AttractorRanks.layer_seed

#check ATLWeakGames.AttractorRanks.layer_step
#print axioms ATLWeakGames.AttractorRanks.layer_step

#check ATLWeakGames.AttractorRanks.layer_mono
#print axioms ATLWeakGames.AttractorRanks.layer_mono

#check ATLWeakGames.AttractorRanks.layer_region
#print axioms ATLWeakGames.AttractorRanks.layer_region

#check ATLWeakGames.AttractorRanks.list_layer_bound
#print axioms ATLWeakGames.AttractorRanks.list_layer_bound

#check ATLWeakGames.AttractorRanks.region_iff_layer
#print axioms ATLWeakGames.AttractorRanks.region_iff_layer

#check ATLWeakGames.AttractorRanks.rank_layer
#print axioms ATLWeakGames.AttractorRanks.rank_layer

#check ATLWeakGames.AttractorRanks.rank_le
#print axioms ATLWeakGames.AttractorRanks.rank_le

#check ATLWeakGames.AttractorRanks.rank_descent
#print axioms ATLWeakGames.AttractorRanks.rank_descent

#check ATLWeakGames.AttractorStrategies.follows_tail
#print axioms ATLWeakGames.AttractorStrategies.follows_tail

#check ATLWeakGames.AttractorStrategies.decreasing_strategy
#print axioms ATLWeakGames.AttractorStrategies.decreasing_strategy

#check ATLWeakGames.AttractorStrategies.follows_descent
#print axioms ATLWeakGames.AttractorStrategies.follows_descent

#check ATLWeakGames.AttractorStrategies.reaches_within_rank
#print axioms ATLWeakGames.AttractorStrategies.reaches_within_rank

#check ATLWeakGames.AttractorStrategies.reachability_strategy
#print axioms ATLWeakGames.AttractorStrategies.reachability_strategy

#check ATLWeakGames.AttractorStrategies.outside_seed
#print axioms ATLWeakGames.AttractorStrategies.outside_seed

#check ATLWeakGames.AttractorStrategies.outside_owned
#print axioms ATLWeakGames.AttractorStrategies.outside_owned

#check ATLWeakGames.AttractorStrategies.outside_opponent
#print axioms ATLWeakGames.AttractorStrategies.outside_opponent

#check ATLWeakGames.AttractorStrategies.outside_total
#print axioms ATLWeakGames.AttractorStrategies.outside_total

#check ATLWeakGames.AttractorStrategies.avoidance_strategy
#print axioms ATLWeakGames.AttractorStrategies.avoidance_strategy

#check ATLWeakGames.AttractorStrategies.paired_follows
#print axioms ATLWeakGames.AttractorStrategies.paired_follows

#check ATLWeakGames.AttractorStrategies.region_iff_forces
#print axioms ATLWeakGames.AttractorStrategies.region_iff_forces

#check ATLWeakGames.OriginAttractorStrategies.follows_accept_iff
#print axioms ATLWeakGames.OriginAttractorStrategies.follows_accept_iff

#check ATLWeakGames.OriginAttractorStrategies.follows_reject_iff
#print axioms ATLWeakGames.OriginAttractorStrategies.follows_reject_iff

#check ATLWeakGames.OriginAttractorStrategies.mark_iff_forces
#print axioms ATLWeakGames.OriginAttractorStrategies.mark_iff_forces

#check ATLWeakGames.OriginAttractorStrategies.mark_accept_iff
#print axioms ATLWeakGames.OriginAttractorStrategies.mark_accept_iff

#check ATLWeakGames.OriginAttractorStrategies.mark_reject_iff
#print axioms ATLWeakGames.OriginAttractorStrategies.mark_reject_iff

#check ATLWeakGames.OriginAttractorStrategies.uniform_reachability
#print axioms ATLWeakGames.OriginAttractorStrategies.uniform_reachability

#check ATLWeakGames.OriginAttractorStrategies.uniform_avoidance
#print axioms ATLWeakGames.OriginAttractorStrategies.uniform_avoidance

#check ATLWeakGames.OriginAttractorStrategies.unmarked_subarena
#print axioms ATLWeakGames.OriginAttractorStrategies.unmarked_subarena

/-! ## Relative attractors and amortization -/

#check ATLWeakGames.RelativeAttractor.pre_mono
#print axioms ATLWeakGames.RelativeAttractor.pre_mono

#check ATLWeakGames.RelativeAttractor.region_active
#print axioms ATLWeakGames.RelativeAttractor.region_active

#check ATLWeakGames.RelativeAttractor.region_seed
#print axioms ATLWeakGames.RelativeAttractor.region_seed

#check ATLWeakGames.RelativeAttractor.region_closed
#print axioms ATLWeakGames.RelativeAttractor.region_closed

#check ATLWeakGames.RelativeAttractor.region_unfold
#print axioms ATLWeakGames.RelativeAttractor.region_unfold

#check ATLWeakGames.RelativeAttractor.region_induced_iff
#print axioms ATLWeakGames.RelativeAttractor.region_induced_iff

#check ATLWeakGames.RelativeAttractor.outside_total
#print axioms ATLWeakGames.RelativeAttractor.outside_total

#check ATLWeakGames.RelativePropagation.stepTimed_covered
#print axioms ATLWeakGames.RelativePropagation.stepTimed_covered

#check ATLWeakGames.RelativePropagation.runTimed_covered
#print axioms ATLWeakGames.RelativePropagation.runTimed_covered

#check ATLWeakGames.RelativePropagation.stepTimed_settled
#print axioms ATLWeakGames.RelativePropagation.stepTimed_settled

#check ATLWeakGames.RelativePropagation.runTimed_settled
#print axioms ATLWeakGames.RelativePropagation.runTimed_settled

#check ATLWeakGames.RelativePropagation.exhausted_closed
#print axioms ATLWeakGames.RelativePropagation.exhausted_closed

#check ATLWeakGames.RelativePropagation.stepTimed_sound
#print axioms ATLWeakGames.RelativePropagation.stepTimed_sound

#check ATLWeakGames.RelativePropagation.runTimed_sound
#print axioms ATLWeakGames.RelativePropagation.runTimed_sound

#check ATLWeakGames.RelativePropagation.runTimed_region_iff
#print axioms ATLWeakGames.RelativePropagation.runTimed_region_iff

#check ATLWeakGames.PropagationAmortized.potential_le
#print axioms ATLWeakGames.PropagationAmortized.potential_le

#check ATLWeakGames.PropagationAmortized.stepTimed_potential
#print axioms ATLWeakGames.PropagationAmortized.stepTimed_potential

#check ATLWeakGames.PropagationAmortized.runTimed_potential
#print axioms ATLWeakGames.PropagationAmortized.runTimed_potential

#check ATLWeakGames.PersistentAttractor.seedTimed_mem
#print axioms ATLWeakGames.PersistentAttractor.seedTimed_mem

#check ATLWeakGames.PersistentAttractor.seedTimed_invariant
#print axioms ATLWeakGames.PersistentAttractor.seedTimed_invariant

#check ATLWeakGames.PersistentAttractor.seedTimed_covered
#print axioms ATLWeakGames.PersistentAttractor.seedTimed_covered

#check ATLWeakGames.PersistentAttractor.seedTimed_settled
#print axioms ATLWeakGames.PersistentAttractor.seedTimed_settled

#check ATLWeakGames.PersistentAttractor.phaseTimed_invariant
#print axioms ATLWeakGames.PersistentAttractor.phaseTimed_invariant

#check ATLWeakGames.PersistentAttractor.phaseTimed_exhausted
#print axioms ATLWeakGames.PersistentAttractor.phaseTimed_exhausted

#check ATLWeakGames.PersistentAttractor.phaseTimed_mono
#print axioms ATLWeakGames.PersistentAttractor.phaseTimed_mono

#check ATLWeakGames.PersistentAttractor.phaseTimed_relative_iff
#print axioms ATLWeakGames.PersistentAttractor.phaseTimed_relative_iff

#check ATLWeakGames.PersistentAttractor.phaseTimed_boundary
#print axioms ATLWeakGames.PersistentAttractor.phaseTimed_boundary

#check ATLWeakGames.PersistentAttractor.seedTimed_potential
#print axioms ATLWeakGames.PersistentAttractor.seedTimed_potential

#check ATLWeakGames.PersistentAttractor.phaseTimed_potential
#print axioms ATLWeakGames.PersistentAttractor.phaseTimed_potential

#check ATLWeakGames.PersistentAttractor.phasesTimed_boundary
#print axioms ATLWeakGames.PersistentAttractor.phasesTimed_boundary

#check ATLWeakGames.PersistentAttractor.phasesTimed_potential
#print axioms ATLWeakGames.PersistentAttractor.phasesTimed_potential

#check ATLWeakGames.PersistentAttractor.phasesTimed_cost
#print axioms ATLWeakGames.PersistentAttractor.phasesTimed_cost

#check ATLWeakGames.OriginPersistentAttractor.initial_boundary
#print axioms ATLWeakGames.OriginPersistentAttractor.initial_boundary

#check ATLWeakGames.OriginPersistentAttractor.phaseTimed_relative_iff
#print axioms ATLWeakGames.OriginPersistentAttractor.phaseTimed_relative_iff

#check ATLWeakGames.OriginPersistentAttractor.phaseTimed_mark_iff
#print axioms ATLWeakGames.OriginPersistentAttractor.phaseTimed_mark_iff

#check ATLWeakGames.OriginPersistentAttractor.phaseTimed_potential
#print axioms ATLWeakGames.OriginPersistentAttractor.phaseTimed_potential

#check ATLWeakGames.OriginPersistentAttractor.runScheduleTimed_boundary
#print axioms ATLWeakGames.OriginPersistentAttractor.runScheduleTimed_boundary

#check ATLWeakGames.OriginPersistentAttractor.runScheduleTimed_cost
#print axioms ATLWeakGames.OriginPersistentAttractor.runScheduleTimed_cost

#check ATLWeakGames.OriginPersistentAttractor.compiled_runScheduleTimed_linear
#print axioms ATLWeakGames.OriginPersistentAttractor.compiled_runScheduleTimed_linear

/-! ## Scheduling and phase labels -/

#check ATLWeakGames.PriorityBuckets.fillTimed_cost
#print axioms ATLWeakGames.PriorityBuckets.fillTimed_cost

#check ATLWeakGames.PriorityBuckets.fillTimed_bounded
#print axioms ATLWeakGames.PriorityBuckets.fillTimed_bounded

#check ATLWeakGames.PriorityBuckets.fillTimed_mass
#print axioms ATLWeakGames.PriorityBuckets.fillTimed_mass

#check ATLWeakGames.PriorityBuckets.fillTimed_mem
#print axioms ATLWeakGames.PriorityBuckets.fillTimed_mem

#check ATLWeakGames.PriorityBuckets.fillTimed_full_mem
#print axioms ATLWeakGames.PriorityBuckets.fillTimed_full_mem

#check ATLWeakGames.PrioritySchedule.liftTimed_length
#print axioms ATLWeakGames.PrioritySchedule.liftTimed_length

#check ATLWeakGames.PrioritySchedule.liftTimed_mem
#print axioms ATLWeakGames.PrioritySchedule.liftTimed_mem

#check ATLWeakGames.PrioritySchedule.liftTimed_cost
#print axioms ATLWeakGames.PrioritySchedule.liftTimed_cost

#check ATLWeakGames.PrioritySchedule.collectTimed_length
#print axioms ATLWeakGames.PrioritySchedule.collectTimed_length

#check ATLWeakGames.PrioritySchedule.collectTimed_seedCount
#print axioms ATLWeakGames.PrioritySchedule.collectTimed_seedCount

#check ATLWeakGames.PrioritySchedule.collectTimed_cost
#print axioms ATLWeakGames.PrioritySchedule.collectTimed_cost

#check ATLWeakGames.PrioritySchedule.collectTimed_ordered
#print axioms ATLWeakGames.PrioritySchedule.collectTimed_ordered

#check ATLWeakGames.PrioritySchedule.prepareTimed_length
#print axioms ATLWeakGames.PrioritySchedule.prepareTimed_length

#check ATLWeakGames.PrioritySchedule.prepareTimed_seedCount
#print axioms ATLWeakGames.PrioritySchedule.prepareTimed_seedCount

#check ATLWeakGames.PrioritySchedule.prepareTimed_ordered
#print axioms ATLWeakGames.PrioritySchedule.prepareTimed_ordered

#check ATLWeakGames.PrioritySchedule.prepareTimed_cost
#print axioms ATLWeakGames.PrioritySchedule.prepareTimed_cost

#check ATLWeakGames.ScheduledPropagation.phaseTimed_seed
#print axioms ATLWeakGames.ScheduledPropagation.phaseTimed_seed

#check ATLWeakGames.ScheduledPropagation.phaseTimed_priorityBound
#print axioms ATLWeakGames.ScheduledPropagation.phaseTimed_priorityBound

#check ATLWeakGames.ScheduledPropagation.phasesTimed_exhaustive
#print axioms ATLWeakGames.ScheduledPropagation.phasesTimed_exhaustive

#check ATLWeakGames.ScheduledPropagation.generated_exhaustive
#print axioms ATLWeakGames.ScheduledPropagation.generated_exhaustive

#check ATLWeakGames.OriginPrioritySchedule.scheduleTimed_length
#print axioms ATLWeakGames.OriginPrioritySchedule.scheduleTimed_length

#check ATLWeakGames.OriginPrioritySchedule.scheduleTimed_seedCount
#print axioms ATLWeakGames.OriginPrioritySchedule.scheduleTimed_seedCount

#check ATLWeakGames.OriginPrioritySchedule.scheduleTimed_ordered
#print axioms ATLWeakGames.OriginPrioritySchedule.scheduleTimed_ordered

#check ATLWeakGames.OriginPrioritySchedule.scheduleTimed_cost
#print axioms ATLWeakGames.OriginPrioritySchedule.scheduleTimed_cost

#check ATLWeakGames.OriginPrioritySchedule.runTimed_boundary
#print axioms ATLWeakGames.OriginPrioritySchedule.runTimed_boundary

#check ATLWeakGames.OriginPrioritySchedule.runTimed_all_marked
#print axioms ATLWeakGames.OriginPrioritySchedule.runTimed_all_marked

#check ATLWeakGames.OriginPrioritySchedule.runTimed_cost
#print axioms ATLWeakGames.OriginPrioritySchedule.runTimed_cost

#check ATLWeakGames.OriginPrioritySchedule.compiled_bucketCount_bound
#print axioms ATLWeakGames.OriginPrioritySchedule.compiled_bucketCount_bound

#check ATLWeakGames.OriginPrioritySchedule.compiled_runTimed_linear
#print axioms ATLWeakGames.OriginPrioritySchedule.compiled_runTimed_linear

#check ATLWeakGames.OriginPrioritySchedule.runTimed_unit_cost
#print axioms ATLWeakGames.OriginPrioritySchedule.runTimed_unit_cost

#check ATLWeakGames.OriginPrioritySchedule.compiled_runTimed_unit_linear
#print axioms ATLWeakGames.OriginPrioritySchedule.compiled_runTimed_unit_linear

#check ATLWeakGames.PhaseLabels.read_empty
#print axioms ATLWeakGames.PhaseLabels.read_empty

#check ATLWeakGames.PhaseLabels.read_set
#print axioms ATLWeakGames.PhaseLabels.read_set

#check ATLWeakGames.PhaseLabels.assigned_set
#print axioms ATLWeakGames.PhaseLabels.assigned_set

#check ATLWeakGames.PhaseLabels.read_none_iff
#print axioms ATLWeakGames.PhaseLabels.read_none_iff

#check ATLWeakGames.PhaseLabels.emptyTimed_cost
#print axioms ATLWeakGames.PhaseLabels.emptyTimed_cost

#check ATLWeakGames.PhaseLabels.queryTimed_value
#print axioms ATLWeakGames.PhaseLabels.queryTimed_value

#check ATLWeakGames.PhaseLabels.queryTimed_cost
#print axioms ATLWeakGames.PhaseLabels.queryTimed_cost

#check ATLWeakGames.LabelledPropagation.runTimed_core
#print axioms ATLWeakGames.LabelledPropagation.runTimed_core

#check ATLWeakGames.LabelledPropagation.coreRun_cursor_mono
#print axioms ATLWeakGames.LabelledPropagation.coreRun_cursor_mono

#check ATLWeakGames.LabelledPropagation.runTimed_cost_difference
#print axioms ATLWeakGames.LabelledPropagation.runTimed_cost_difference

#check ATLWeakGames.LabelledPropagation.step_assigned
#print axioms ATLWeakGames.LabelledPropagation.step_assigned

#check ATLWeakGames.LabelledPropagation.runTimed_assigned
#print axioms ATLWeakGames.LabelledPropagation.runTimed_assigned

#check ATLWeakGames.LabelledPropagation.runTimed_old_read
#print axioms ATLWeakGames.LabelledPropagation.runTimed_old_read

#check ATLWeakGames.LabelledPropagation.runTimed_new_read
#print axioms ATLWeakGames.LabelledPropagation.runTimed_new_read

#check ATLWeakGames.LabelledAttractor.phaseTimed_core
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_core

#check ATLWeakGames.LabelledAttractor.phaseTimed_exhausted
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_exhausted

#check ATLWeakGames.LabelledAttractor.phaseTimed_cursor_mono
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_cursor_mono

#check ATLWeakGames.LabelledAttractor.phaseTimed_assigned
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_assigned

#check ATLWeakGames.LabelledAttractor.phaseTimed_cost_difference
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_cost_difference

#check ATLWeakGames.LabelledAttractor.phaseTimed_old_read
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_old_read

#check ATLWeakGames.LabelledAttractor.phaseTimed_new_read
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_new_read

#check ATLWeakGames.LabelledAttractor.phaseTimed_relative_label
#print axioms ATLWeakGames.LabelledAttractor.phaseTimed_relative_label

#check ATLWeakGames.LabelledAttractor.phasesTimed_core
#print axioms ATLWeakGames.LabelledAttractor.phasesTimed_core

#check ATLWeakGames.LabelledAttractor.phasesTimed_cursor_mono
#print axioms ATLWeakGames.LabelledAttractor.phasesTimed_cursor_mono

#check ATLWeakGames.LabelledAttractor.phasesTimed_assigned
#print axioms ATLWeakGames.LabelledAttractor.phasesTimed_assigned

#check ATLWeakGames.LabelledAttractor.phasesTimed_cost_difference
#print axioms ATLWeakGames.LabelledAttractor.phasesTimed_cost_difference

#check ATLWeakGames.LabelledAttractor.phasesTimed_old_read
#print axioms ATLWeakGames.LabelledAttractor.phasesTimed_old_read

#check ATLWeakGames.OriginLabelledSchedule.initial_assigned
#print axioms ATLWeakGames.OriginLabelledSchedule.initial_assigned

#check ATLWeakGames.OriginLabelledSchedule.runTimed_core
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_core

#check ATLWeakGames.OriginLabelledSchedule.runTimed_boundary
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_boundary

#check ATLWeakGames.OriginLabelledSchedule.runTimed_assigned
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_assigned

#check ATLWeakGames.OriginLabelledSchedule.runTimed_all_assigned
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_all_assigned

#check ATLWeakGames.OriginLabelledSchedule.query_after_run_some
#print axioms ATLWeakGames.OriginLabelledSchedule.query_after_run_some

#check ATLWeakGames.OriginLabelledSchedule.runTimed_cost_difference
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_cost_difference

#check ATLWeakGames.OriginLabelledSchedule.runTimed_additional
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_additional

#check ATLWeakGames.OriginLabelledSchedule.runTimed_cost
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_cost

#check ATLWeakGames.OriginLabelledSchedule.compiled_runTimed_linear
#print axioms ATLWeakGames.OriginLabelledSchedule.compiled_runTimed_linear

#check ATLWeakGames.OriginLabelledSchedule.runTimed_unit_cost
#print axioms ATLWeakGames.OriginLabelledSchedule.runTimed_unit_cost

#check ATLWeakGames.OriginLabelledSchedule.compiled_runTimed_unit_linear
#print axioms ATLWeakGames.OriginLabelledSchedule.compiled_runTimed_unit_linear

/-! ## Region safety and winning strategies -/

#check ATLWeakGames.PhaseRegionSafety.top_seed_stable
#print axioms ATLWeakGames.PhaseRegionSafety.top_seed_stable

#check ATLWeakGames.PhaseRegionSafety.guard_after
#print axioms ATLWeakGames.PhaseRegionSafety.guard_after

#check ATLWeakGames.PhaseRegionSafety.opponent_exit
#print axioms ATLWeakGames.PhaseRegionSafety.opponent_exit

#check ATLWeakGames.PhaseRegionSafety.relative_owned_successor
#print axioms ATLWeakGames.PhaseRegionSafety.relative_owned_successor

#check ATLWeakGames.PhaseRegionSafety.relative_opponent_successor
#print axioms ATLWeakGames.PhaseRegionSafety.relative_opponent_successor

#check ATLWeakGames.PhaseRegionSafety.expanded_closed
#print axioms ATLWeakGames.PhaseRegionSafety.expanded_closed

#check ATLWeakGames.PhaseRegionSafety.follows_stays
#print axioms ATLWeakGames.PhaseRegionSafety.follows_stays

#check ATLWeakGames.PhaseRegionSafety.staying_strategy
#print axioms ATLWeakGames.PhaseRegionSafety.staying_strategy

#check ATLWeakGames.PhaseRegionSafety.extension_follows
#print axioms ATLWeakGames.PhaseRegionSafety.extension_follows

#check ATLWeakGames.PhaseRegionSafety.extension_preserves_objective
#print axioms ATLWeakGames.PhaseRegionSafety.extension_preserves_objective

#check ATLWeakGames.LabelledRegionSafety.region_disjoint
#print axioms ATLWeakGames.LabelledRegionSafety.region_disjoint

#check ATLWeakGames.LabelledRegionSafety.region_inactive
#print axioms ATLWeakGames.LabelledRegionSafety.region_inactive

#check ATLWeakGames.LabelledRegionSafety.inactive_covered
#print axioms ATLWeakGames.LabelledRegionSafety.inactive_covered

#check ATLWeakGames.LabelledRegionSafety.phase_region_iff
#print axioms ATLWeakGames.LabelledRegionSafety.phase_region_iff

#check ATLWeakGames.LabelledRegionSafety.phase_active_iff
#print axioms ATLWeakGames.LabelledRegionSafety.phase_active_iff

#check ATLWeakGames.LabelledRegionSafety.phase_guard
#print axioms ATLWeakGames.LabelledRegionSafety.phase_guard

#check ATLWeakGames.LabelledRegionSafety.phase_closed
#print axioms ATLWeakGames.LabelledRegionSafety.phase_closed

#check ATLWeakGames.LabelledRegionSafety.phase_safe
#print axioms ATLWeakGames.LabelledRegionSafety.phase_safe

#check ATLWeakGames.LabelledRegionSafety.phases_safe
#print axioms ATLWeakGames.LabelledRegionSafety.phases_safe

#check ATLWeakGames.OriginRegionSafety.initial_safe
#print axioms ATLWeakGames.OriginRegionSafety.initial_safe

#check ATLWeakGames.OriginRegionSafety.runTimed_safe
#print axioms ATLWeakGames.OriginRegionSafety.runTimed_safe

#check ATLWeakGames.OriginRegionSafety.runTimed_closed
#print axioms ATLWeakGames.OriginRegionSafety.runTimed_closed

#check ATLWeakGames.OriginRegionSafety.runTimed_owned_successor
#print axioms ATLWeakGames.OriginRegionSafety.runTimed_owned_successor

#check ATLWeakGames.OriginRegionSafety.runTimed_opponent_successor
#print axioms ATLWeakGames.OriginRegionSafety.runTimed_opponent_successor

#check ATLWeakGames.OriginRegionSafety.runTimed_unique_region
#print axioms ATLWeakGames.OriginRegionSafety.runTimed_unique_region

#check ATLWeakGames.OriginRegionSafety.runTimed_staying_strategy
#print axioms ATLWeakGames.OriginRegionSafety.runTimed_staying_strategy

#check ATLWeakGames.RelativeAttractorRanks.layer_seed
#print axioms ATLWeakGames.RelativeAttractorRanks.layer_seed

#check ATLWeakGames.RelativeAttractorRanks.layer_step
#print axioms ATLWeakGames.RelativeAttractorRanks.layer_step

#check ATLWeakGames.RelativeAttractorRanks.layer_mono
#print axioms ATLWeakGames.RelativeAttractorRanks.layer_mono

#check ATLWeakGames.RelativeAttractorRanks.layer_region
#print axioms ATLWeakGames.RelativeAttractorRanks.layer_region

#check ATLWeakGames.RelativeAttractorRanks.list_layer_bound
#print axioms ATLWeakGames.RelativeAttractorRanks.list_layer_bound

#check ATLWeakGames.RelativeAttractorRanks.region_iff_layer
#print axioms ATLWeakGames.RelativeAttractorRanks.region_iff_layer

#check ATLWeakGames.RelativeAttractorRanks.rank_layer
#print axioms ATLWeakGames.RelativeAttractorRanks.rank_layer

#check ATLWeakGames.RelativeAttractorRanks.rank_le
#print axioms ATLWeakGames.RelativeAttractorRanks.rank_le

#check ATLWeakGames.RelativeAttractorRanks.rank_descent
#print axioms ATLWeakGames.RelativeAttractorRanks.rank_descent

#check ATLWeakGames.RelativeProgress.extension_strategy
#print axioms ATLWeakGames.RelativeProgress.extension_strategy

#check ATLWeakGames.RelativeProgress.follows_descent
#print axioms ATLWeakGames.RelativeProgress.follows_descent

#check ATLWeakGames.RelativeProgress.reaches_within_rank
#print axioms ATLWeakGames.RelativeProgress.reaches_within_rank

#check ATLWeakGames.RelativeProgress.seeds_forever
#print axioms ATLWeakGames.RelativeProgress.seeds_forever

#check ATLWeakGames.RelativeProgress.follows_shift
#print axioms ATLWeakGames.RelativeProgress.follows_shift

#check ATLWeakGames.PhaseWinning.eventuallyFor_true_iff
#print axioms ATLWeakGames.PhaseWinning.eventuallyFor_true_iff

#check ATLWeakGames.PhaseWinning.eventuallyFor_false_not_even
#print axioms ATLWeakGames.PhaseWinning.eventuallyFor_false_not_even

#check ATLWeakGames.PhaseWinning.eventuallyFor_of_shift
#print axioms ATLWeakGames.PhaseWinning.eventuallyFor_of_shift

#check ATLWeakGames.PhaseWinning.dominion_congr
#print axioms ATLWeakGames.PhaseWinning.dominion_congr

#check ATLWeakGames.PhaseWinning.dominion_empty
#print axioms ATLWeakGames.PhaseWinning.dominion_empty

#check ATLWeakGames.PhaseWinning.expanded_dominion
#print axioms ATLWeakGames.PhaseWinning.expanded_dominion

#check ATLWeakGames.PhaseWinning.phase_dominions
#print axioms ATLWeakGames.PhaseWinning.phase_dominions

#check ATLWeakGames.LabelledWinning.phase_winning
#print axioms ATLWeakGames.LabelledWinning.phase_winning

#check ATLWeakGames.LabelledWinning.phases_winning
#print axioms ATLWeakGames.LabelledWinning.phases_winning

#check ATLWeakGames.OriginWinning.initial_winning
#print axioms ATLWeakGames.OriginWinning.initial_winning

#check ATLWeakGames.OriginWinning.runTimed_winning
#print axioms ATLWeakGames.OriginWinning.runTimed_winning

#check ATLWeakGames.OriginWinning.label_true_wins
#print axioms ATLWeakGames.OriginWinning.label_true_wins

#check ATLWeakGames.OriginWinning.label_false_wins
#print axioms ATLWeakGames.OriginWinning.label_false_wins

#check ATLWeakGames.OriginWinning.label_true_iff_wins
#print axioms ATLWeakGames.OriginWinning.label_true_iff_wins

#check ATLWeakGames.OriginWinning.label_false_iff_wins
#print axioms ATLWeakGames.OriginWinning.label_false_iff_wins

#check ATLWeakGames.OriginWinning.compiled_initial_label_iff_models
#print axioms ATLWeakGames.OriginWinning.compiled_initial_label_iff_models

#check ATLWeakGames.OriginWinning.prepared_initial_label_iff_models
#print axioms ATLWeakGames.OriginWinning.prepared_initial_label_iff_models

/-! ## Decision from a compiled program -/

#check ATLWeakGames.OriginDecision.option_true_iff
#print axioms ATLWeakGames.OriginDecision.option_true_iff

#check ATLWeakGames.OriginDecision.runTimed_value
#print axioms ATLWeakGames.OriginDecision.runTimed_value

#check ATLWeakGames.OriginDecision.runTimed_true_iff_wins
#print axioms ATLWeakGames.OriginDecision.runTimed_true_iff_wins

#check ATLWeakGames.OriginDecision.compiled_runTimed_iff_models
#print axioms ATLWeakGames.OriginDecision.compiled_runTimed_iff_models

#check ATLWeakGames.OriginDecision.prepared_runTimed_iff_models
#print axioms ATLWeakGames.OriginDecision.prepared_runTimed_iff_models

#check ATLWeakGames.OriginDecision.runTimed_cost
#print axioms ATLWeakGames.OriginDecision.runTimed_cost

#check ATLWeakGames.OriginDecision.runTimed_unit_cost
#print axioms ATLWeakGames.OriginDecision.runTimed_unit_cost

#check ATLWeakGames.OriginDecision.compiled_runTimed_unit_linear
#print axioms ATLWeakGames.OriginDecision.compiled_runTimed_unit_linear

#check ATLWeakGames.OriginPipeline.unit_constructionConstant
#print axioms ATLWeakGames.OriginPipeline.unit_constructionConstant

#check ATLWeakGames.OriginPipeline.unit_constructionCoefficient
#print axioms ATLWeakGames.OriginPipeline.unit_constructionCoefficient

#check ATLWeakGames.OriginPipeline.unit_decisionConstant
#print axioms ATLWeakGames.OriginPipeline.unit_decisionConstant

#check ATLWeakGames.OriginPipeline.unit_decisionCoefficient
#print axioms ATLWeakGames.OriginPipeline.unit_decisionCoefficient

#check ATLWeakGames.OriginPipeline.unit_constant
#print axioms ATLWeakGames.OriginPipeline.unit_constant

#check ATLWeakGames.OriginPipeline.unit_coefficient
#print axioms ATLWeakGames.OriginPipeline.unit_coefficient

#check ATLWeakGames.OriginPipeline.runTimed_value
#print axioms ATLWeakGames.OriginPipeline.runTimed_value

#check ATLWeakGames.OriginPipeline.runTimed_cost
#print axioms ATLWeakGames.OriginPipeline.runTimed_cost

#check ATLWeakGames.OriginPipeline.compiled_runTimed_true_iff_models
#print axioms ATLWeakGames.OriginPipeline.compiled_runTimed_true_iff_models

#check ATLWeakGames.OriginPipeline.compiled_runTimed_false_iff_not_models
#print axioms ATLWeakGames.OriginPipeline.compiled_runTimed_false_iff_not_models

#check ATLWeakGames.OriginPipeline.compiled_construction_linear
#print axioms ATLWeakGames.OriginPipeline.compiled_construction_linear

#check ATLWeakGames.OriginPipeline.compiled_decision_linear
#print axioms ATLWeakGames.OriginPipeline.compiled_decision_linear

#check ATLWeakGames.OriginPipeline.compiled_runTimed_linear
#print axioms ATLWeakGames.OriginPipeline.compiled_runTimed_linear

#check ATLWeakGames.OriginPipeline.compiled_runTimed_unit_linear
#print axioms ATLWeakGames.OriginPipeline.compiled_runTimed_unit_linear

#check ATLWeakGames.OriginPipeline.compiled_correct_cost
#print axioms ATLWeakGames.OriginPipeline.compiled_correct_cost

#check ATLWeakGames.OriginPipeline.compiled_unit_correct_cost
#print axioms ATLWeakGames.OriginPipeline.compiled_unit_correct_cost

/-! ## Input compilation and label preparation -/

#check ATLWeakGames.InputCompiler.compileTimed_value
#print axioms ATLWeakGames.InputCompiler.compileTimed_value

#check ATLWeakGames.InputCompiler.compileTimed_cost
#print axioms ATLWeakGames.InputCompiler.compileTimed_cost

#check ATLWeakGames.InputCompiler.compileTimed_linear
#print axioms ATLWeakGames.InputCompiler.compileTimed_linear

#check ATLWeakGames.InputDecision.runTimed_value
#print axioms ATLWeakGames.InputDecision.runTimed_value

#check ATLWeakGames.InputDecision.runTimed_cost
#print axioms ATLWeakGames.InputDecision.runTimed_cost

#check ATLWeakGames.InputDecision.runTimed_true_iff_models
#print axioms ATLWeakGames.InputDecision.runTimed_true_iff_models

#check ATLWeakGames.InputDecision.runTimed_false_iff_not_models
#print axioms ATLWeakGames.InputDecision.runTimed_false_iff_not_models

#check ATLWeakGames.InputDecision.runTimed_cost_separated
#print axioms ATLWeakGames.InputDecision.runTimed_cost_separated

#check ATLWeakGames.InputDecision.runTimed_linear
#print axioms ATLWeakGames.InputDecision.runTimed_linear

#check ATLWeakGames.InputDecision.runTimed_unit_cost_separated
#print axioms ATLWeakGames.InputDecision.runTimed_unit_cost_separated

#check ATLWeakGames.InputDecision.runTimed_unit_linear
#print axioms ATLWeakGames.InputDecision.runTimed_unit_linear

#check ATLWeakGames.InputDecision.correct_cost
#print axioms ATLWeakGames.InputDecision.correct_cost

#check ATLWeakGames.InputDecision.unit_correct_cost
#print axioms ATLWeakGames.InputDecision.unit_correct_cost

#check ATLWeakGames.DenseInputTable.key_lt
#print axioms ATLWeakGames.DenseInputTable.key_lt

#check ATLWeakGames.DenseInputTable.fillTimed_toList
#print axioms ATLWeakGames.DenseInputTable.fillTimed_toList

#check ATLWeakGames.DenseInputTable.fillTimed_size
#print axioms ATLWeakGames.DenseInputTable.fillTimed_size

#check ATLWeakGames.DenseInputTable.fillTimed_cost
#print axioms ATLWeakGames.DenseInputTable.fillTimed_cost

#check ATLWeakGames.DenseInputTable.Table.size_eq
#print axioms ATLWeakGames.DenseInputTable.Table.size_eq

#check ATLWeakGames.DenseInputTable.prepareTimed_cells
#print axioms ATLWeakGames.DenseInputTable.prepareTimed_cells

#check ATLWeakGames.DenseInputTable.prepareTimed_cost
#print axioms ATLWeakGames.DenseInputTable.prepareTimed_cost

#check ATLWeakGames.DenseInputTable.read_eq
#print axioms ATLWeakGames.DenseInputTable.read_eq

#check ATLWeakGames.DenseInputTable.queryTimed_value
#print axioms ATLWeakGames.DenseInputTable.queryTimed_value

#check ATLWeakGames.DenseInputTable.queryTimed_cost
#print axioms ATLWeakGames.DenseInputTable.queryTimed_cost

#check ATLWeakGames.DenseInputTable.prepared_query_value
#print axioms ATLWeakGames.DenseInputTable.prepared_query_value

#check ATLWeakGames.LabelInputDecision.prices_letter
#print axioms ATLWeakGames.LabelInputDecision.prices_letter

#check ATLWeakGames.LabelInputDecision.query_price_paid
#print axioms ATLWeakGames.LabelInputDecision.query_price_paid

#check ATLWeakGames.LabelInputDecision.unit_constant
#print axioms ATLWeakGames.LabelInputDecision.unit_constant

#check ATLWeakGames.LabelInputDecision.unit_coefficient
#print axioms ATLWeakGames.LabelInputDecision.unit_coefficient

#check ATLWeakGames.LabelInputDecision.prepared_letter
#print axioms ATLWeakGames.LabelInputDecision.prepared_letter

#check ATLWeakGames.LabelInputDecision.runTimed_value
#print axioms ATLWeakGames.LabelInputDecision.runTimed_value

#check ATLWeakGames.LabelInputDecision.runTimed_cost
#print axioms ATLWeakGames.LabelInputDecision.runTimed_cost

#check ATLWeakGames.LabelInputDecision.runTimed_true_iff_models
#print axioms ATLWeakGames.LabelInputDecision.runTimed_true_iff_models

#check ATLWeakGames.LabelInputDecision.runTimed_false_iff_not_models
#print axioms ATLWeakGames.LabelInputDecision.runTimed_false_iff_not_models

#check ATLWeakGames.LabelInputDecision.runTimed_linear
#print axioms ATLWeakGames.LabelInputDecision.runTimed_linear

#check ATLWeakGames.LabelInputDecision.runTimed_unit_linear
#print axioms ATLWeakGames.LabelInputDecision.runTimed_unit_linear

#check ATLWeakGames.LabelInputDecision.correct_cost
#print axioms ATLWeakGames.LabelInputDecision.correct_cost

#check ATLWeakGames.LabelInputDecision.unit_correct_cost
#print axioms ATLWeakGames.LabelInputDecision.unit_correct_cost

/-! ## Joint profiles and transition tables -/

#check ATLWeakGames.MixedRadix.volumeTimed_value
#print axioms ATLWeakGames.MixedRadix.volumeTimed_value

#check ATLWeakGames.MixedRadix.volumeTimed_cost
#print axioms ATLWeakGames.MixedRadix.volumeTimed_cost

#check ATLWeakGames.MixedRadix.encodeTimed_value
#print axioms ATLWeakGames.MixedRadix.encodeTimed_value

#check ATLWeakGames.MixedRadix.decodeTimed_value
#print axioms ATLWeakGames.MixedRadix.decodeTimed_value

#check ATLWeakGames.MixedRadix.encodeTimed_cost
#print axioms ATLWeakGames.MixedRadix.encodeTimed_cost

#check ATLWeakGames.MixedRadix.decodeTimed_cost
#print axioms ATLWeakGames.MixedRadix.decodeTimed_cost

#check ATLWeakGames.MixedRadix.decode_encode
#print axioms ATLWeakGames.MixedRadix.decode_encode

#check ATLWeakGames.MixedRadix.encode_decode
#print axioms ATLWeakGames.MixedRadix.encode_decode

#check ATLWeakGames.MixedRadix.encode_injective
#print axioms ATLWeakGames.MixedRadix.encode_injective

#check ATLWeakGames.MixedRadix.decode_injective
#print axioms ATLWeakGames.MixedRadix.decode_injective

#check ATLWeakGames.MixedRadix.enumerate_length
#print axioms ATLWeakGames.MixedRadix.enumerate_length

#check ATLWeakGames.MixedRadix.enumerate_nodup
#print axioms ATLWeakGames.MixedRadix.enumerate_nodup

#check ATLWeakGames.MixedRadix.enumerate_complete
#print axioms ATLWeakGames.MixedRadix.enumerate_complete

#check ATLWeakGames.JointProfile.unpack_pack
#print axioms ATLWeakGames.JointProfile.unpack_pack

#check ATLWeakGames.JointProfile.pack_unpack
#print axioms ATLWeakGames.JointProfile.pack_unpack

#check ATLWeakGames.JointProfile.toJoint_ofJoint
#print axioms ATLWeakGames.JointProfile.toJoint_ofJoint

#check ATLWeakGames.JointProfile.ofJoint_toJoint
#print axioms ATLWeakGames.JointProfile.ofJoint_toJoint

#check ATLWeakGames.JointProfile.decode_combine
#print axioms ATLWeakGames.JointProfile.decode_combine

#check ATLWeakGames.JointProfile.volume_eq_jointMoveCount
#print axioms ATLWeakGames.JointProfile.volume_eq_jointMoveCount

#check ATLWeakGames.TransitionRow.Table.size_eq
#print axioms ATLWeakGames.TransitionRow.Table.size_eq

#check ATLWeakGames.TransitionRow.prepareTimed_cells
#print axioms ATLWeakGames.TransitionRow.prepareTimed_cells

#check ATLWeakGames.TransitionRow.prepareTimed_cost
#print axioms ATLWeakGames.TransitionRow.prepareTimed_cost

#check ATLWeakGames.TransitionRow.queryTimed_value
#print axioms ATLWeakGames.TransitionRow.queryTimed_value

#check ATLWeakGames.TransitionRow.queryTimed_cost
#print axioms ATLWeakGames.TransitionRow.queryTimed_cost

#check ATLWeakGames.TransitionRow.prepareQueryTimed_correct_cost
#print axioms ATLWeakGames.TransitionRow.prepareQueryTimed_correct_cost

#check ATLWeakGames.TransitionRow.prepareQueryTimed_unit_correct_cost
#print axioms ATLWeakGames.TransitionRow.prepareQueryTimed_unit_correct_cost

#check ATLWeakGames.TransitionRow.query_eq_tau
#print axioms ATLWeakGames.TransitionRow.query_eq_tau

#check ATLWeakGames.TransitionRow.query_combine_eq_tau
#print axioms ATLWeakGames.TransitionRow.query_combine_eq_tau

#check ATLWeakGames.TransitionDirectory.row_ext
#print axioms ATLWeakGames.TransitionDirectory.row_ext

#check ATLWeakGames.TransitionDirectory.read_cast
#print axioms ATLWeakGames.TransitionDirectory.read_cast

#check ATLWeakGames.TransitionDirectory.prepareEntryTimed_snapshot
#print axioms ATLWeakGames.TransitionDirectory.prepareEntryTimed_snapshot

#check ATLWeakGames.TransitionDirectory.prepareEntryTimed_cost
#print axioms ATLWeakGames.TransitionDirectory.prepareEntryTimed_cost

#check ATLWeakGames.TransitionDirectory.fillTimed_snapshot
#print axioms ATLWeakGames.TransitionDirectory.fillTimed_snapshot

#check ATLWeakGames.TransitionDirectory.fillTimed_size
#print axioms ATLWeakGames.TransitionDirectory.fillTimed_size

#check ATLWeakGames.TransitionDirectory.fillTimed_cost
#print axioms ATLWeakGames.TransitionDirectory.fillTimed_cost

#check ATLWeakGames.TransitionDirectory.Raw.rows_eq_map
#print axioms ATLWeakGames.TransitionDirectory.Raw.rows_eq_map

#check ATLWeakGames.TransitionDirectory.Table.size_eq
#print axioms ATLWeakGames.TransitionDirectory.Table.size_eq

#check ATLWeakGames.TransitionDirectory.prepareTimed_rows
#print axioms ATLWeakGames.TransitionDirectory.prepareTimed_rows

#check ATLWeakGames.TransitionDirectory.prepareTimed_cost
#print axioms ATLWeakGames.TransitionDirectory.prepareTimed_cost

#check ATLWeakGames.TransitionDirectory.lookup_snapshot
#print axioms ATLWeakGames.TransitionDirectory.lookup_snapshot

#check ATLWeakGames.TransitionDirectory.lookupTimed_cost
#print axioms ATLWeakGames.TransitionDirectory.lookupTimed_cost

#check ATLWeakGames.TransitionDirectory.Entry.queryTimed_value
#print axioms ATLWeakGames.TransitionDirectory.Entry.queryTimed_value

#check ATLWeakGames.TransitionDirectory.Entry.queryTimed_cost
#print axioms ATLWeakGames.TransitionDirectory.Entry.queryTimed_cost

#check ATLWeakGames.TransitionDirectory.queryTimed_value
#print axioms ATLWeakGames.TransitionDirectory.queryTimed_value

#check ATLWeakGames.TransitionDirectory.queryTimed_cost
#print axioms ATLWeakGames.TransitionDirectory.queryTimed_cost

#check ATLWeakGames.TransitionDirectory.prepareQueryTimed_correct_cost
#print axioms ATLWeakGames.TransitionDirectory.prepareQueryTimed_correct_cost

#check ATLWeakGames.TransitionDirectory.prepareQueryTimed_unit_correct_cost
#print axioms ATLWeakGames.TransitionDirectory.prepareQueryTimed_unit_correct_cost

#check ATLWeakGames.TransitionDirectoryCGS.row_volume
#print axioms ATLWeakGames.TransitionDirectoryCGS.row_volume

#check ATLWeakGames.TransitionDirectoryCGS.mass_eq_dense_sum
#print axioms ATLWeakGames.TransitionDirectoryCGS.mass_eq_dense_sum

#check ATLWeakGames.TransitionDirectoryCGS.mass_eq_moveVolume
#print axioms ATLWeakGames.TransitionDirectoryCGS.mass_eq_moveVolume

#check ATLWeakGames.TransitionDirectoryCGS.state_count_le_mass
#print axioms ATLWeakGames.TransitionDirectoryCGS.state_count_le_mass

#check ATLWeakGames.TransitionDirectoryCGS.queryTimed_eq_tau
#print axioms ATLWeakGames.TransitionDirectoryCGS.queryTimed_eq_tau

#check ATLWeakGames.TransitionDirectoryCGS.queryTimed_cost
#print axioms ATLWeakGames.TransitionDirectoryCGS.queryTimed_cost

#check ATLWeakGames.TransitionDirectoryCGS.queryTimed_combine
#print axioms ATLWeakGames.TransitionDirectoryCGS.queryTimed_combine

#check ATLWeakGames.TransitionDirectoryCGS.prepareTimed_cost_volume
#print axioms ATLWeakGames.TransitionDirectoryCGS.prepareTimed_cost_volume

#check ATLWeakGames.TransitionDirectoryCGS.prepareTimed_unit_linear
#print axioms ATLWeakGames.TransitionDirectoryCGS.prepareTimed_unit_linear

#check ATLWeakGames.TransitionDirectoryCGS.prepareQueryTimed_correct_cost
#print axioms ATLWeakGames.TransitionDirectoryCGS.prepareQueryTimed_correct_cost

#check ATLWeakGames.TransitionDirectoryCGS.prepareQueryTimed_unit_correct_bound
#print axioms ATLWeakGames.TransitionDirectoryCGS.prepareQueryTimed_unit_correct_bound

/-! ## Coalition enumeration and caches -/

#check ATLWeakGames.MixedRadixEnumeration.loop_length
#print axioms ATLWeakGames.MixedRadixEnumeration.loop_length

#check ATLWeakGames.MixedRadixEnumeration.loop_mem
#print axioms ATLWeakGames.MixedRadixEnumeration.loop_mem

#check ATLWeakGames.MixedRadixEnumeration.loop_nodup
#print axioms ATLWeakGames.MixedRadixEnumeration.loop_nodup

#check ATLWeakGames.MixedRadixEnumeration.loop_cost
#print axioms ATLWeakGames.MixedRadixEnumeration.loop_cost

#check ATLWeakGames.MixedRadixEnumeration.enumerateTimed_length
#print axioms ATLWeakGames.MixedRadixEnumeration.enumerateTimed_length

#check ATLWeakGames.MixedRadixEnumeration.enumerateTimed_nodup
#print axioms ATLWeakGames.MixedRadixEnumeration.enumerateTimed_nodup

#check ATLWeakGames.MixedRadixEnumeration.enumerateTimed_complete
#print axioms ATLWeakGames.MixedRadixEnumeration.enumerateTimed_complete

#check ATLWeakGames.MixedRadixEnumeration.enumerateTimed_cost
#print axioms ATLWeakGames.MixedRadixEnumeration.enumerateTimed_cost

#check ATLWeakGames.CoalitionProfile.digitBool_boolDigit
#print axioms ATLWeakGames.CoalitionProfile.digitBool_boolDigit

#check ATLWeakGames.CoalitionProfile.boolDigit_digitBool
#print axioms ATLWeakGames.CoalitionProfile.boolDigit_digitBool

#check ATLWeakGames.CoalitionProfile.maskCode_packMask
#print axioms ATLWeakGames.CoalitionProfile.maskCode_packMask

#check ATLWeakGames.CoalitionProfile.packMask_maskCode
#print axioms ATLWeakGames.CoalitionProfile.packMask_maskCode

#check ATLWeakGames.CoalitionProfile.binary_volume
#print axioms ATLWeakGames.CoalitionProfile.binary_volume

#check ATLWeakGames.CoalitionProfile.binaryTimed_value
#print axioms ATLWeakGames.CoalitionProfile.binaryTimed_value

#check ATLWeakGames.CoalitionProfile.binaryTimed_cost
#print axioms ATLWeakGames.CoalitionProfile.binaryTimed_cost

#check ATLWeakGames.CoalitionProfile.shapeTimed_value
#print axioms ATLWeakGames.CoalitionProfile.shapeTimed_value

#check ATLWeakGames.CoalitionProfile.shapeTimed_cost
#print axioms ATLWeakGames.CoalitionProfile.shapeTimed_cost

#check ATLWeakGames.CoalitionProfile.volume_pos
#print axioms ATLWeakGames.CoalitionProfile.volume_pos

#check ATLWeakGames.CoalitionProfile.shape_volume_le
#print axioms ATLWeakGames.CoalitionProfile.shape_volume_le

#check ATLWeakGames.CoalitionProfile.shape_radices
#print axioms ATLWeakGames.CoalitionProfile.shape_radices

#check ATLWeakGames.CoalitionProfile.restrict_extend
#print axioms ATLWeakGames.CoalitionProfile.restrict_extend

#check ATLWeakGames.CoalitionProfile.extend_restrict
#print axioms ATLWeakGames.CoalitionProfile.extend_restrict

#check ATLWeakGames.CoalitionProfile.cgs_positive
#print axioms ATLWeakGames.CoalitionProfile.cgs_positive

#check ATLWeakGames.CoalitionEnumeration.masksTimed_value
#print axioms ATLWeakGames.CoalitionEnumeration.masksTimed_value

#check ATLWeakGames.CoalitionEnumeration.masksTimed_length
#print axioms ATLWeakGames.CoalitionEnumeration.masksTimed_length

#check ATLWeakGames.CoalitionEnumeration.masksTimed_nodup
#print axioms ATLWeakGames.CoalitionEnumeration.masksTimed_nodup

#check ATLWeakGames.CoalitionEnumeration.masksTimed_complete
#print axioms ATLWeakGames.CoalitionEnumeration.masksTimed_complete

#check ATLWeakGames.CoalitionEnumeration.masksTimed_cost
#print axioms ATLWeakGames.CoalitionEnumeration.masksTimed_cost

#check ATLWeakGames.CoalitionEnumeration.movesTimed_value
#print axioms ATLWeakGames.CoalitionEnumeration.movesTimed_value

#check ATLWeakGames.CoalitionEnumeration.movesTimed_length
#print axioms ATLWeakGames.CoalitionEnumeration.movesTimed_length

#check ATLWeakGames.CoalitionEnumeration.movesTimed_nodup
#print axioms ATLWeakGames.CoalitionEnumeration.movesTimed_nodup

#check ATLWeakGames.CoalitionEnumeration.movesTimed_complete
#print axioms ATLWeakGames.CoalitionEnumeration.movesTimed_complete

#check ATLWeakGames.CoalitionEnumeration.movesTimed_cost
#print axioms ATLWeakGames.CoalitionEnumeration.movesTimed_cost

#check ATLWeakGames.CoalitionEnumeration.generateTimed_value
#print axioms ATLWeakGames.CoalitionEnumeration.generateTimed_value

#check ATLWeakGames.CoalitionEnumeration.generateTimed_masks
#print axioms ATLWeakGames.CoalitionEnumeration.generateTimed_masks

#check ATLWeakGames.CoalitionEnumeration.generateTimed_size_bound
#print axioms ATLWeakGames.CoalitionEnumeration.generateTimed_size_bound

#check ATLWeakGames.CoalitionEnumeration.generateTimed_unit_bound
#print axioms ATLWeakGames.CoalitionEnumeration.generateTimed_unit_bound

#check ATLWeakGames.CoalitionEnumeration.allTimed_masks
#print axioms ATLWeakGames.CoalitionEnumeration.allTimed_masks

#check ATLWeakGames.CoalitionEnumeration.allTimed_length
#print axioms ATLWeakGames.CoalitionEnumeration.allTimed_length

#check ATLWeakGames.CoalitionEnumeration.allTimed_size_bound
#print axioms ATLWeakGames.CoalitionEnumeration.allTimed_size_bound

#check ATLWeakGames.CoalitionEnumeration.allTimed_mask_nodup
#print axioms ATLWeakGames.CoalitionEnumeration.allTimed_mask_nodup

#check ATLWeakGames.CoalitionEnumeration.allTimed_mask_complete
#print axioms ATLWeakGames.CoalitionEnumeration.allTimed_mask_complete

#check ATLWeakGames.CoalitionEnumeration.allTimed_rows
#print axioms ATLWeakGames.CoalitionEnumeration.allTimed_rows

#check ATLWeakGames.CoalitionEnumeration.allTimed_unit_bound
#print axioms ATLWeakGames.CoalitionEnumeration.allTimed_unit_bound

#check ATLWeakGames.CoalitionEnumeration.coalitionCodes_nodup
#print axioms ATLWeakGames.CoalitionEnumeration.coalitionCodes_nodup

#check ATLWeakGames.CoalitionEnumeration.coalitionCodes_complete
#print axioms ATLWeakGames.CoalitionEnumeration.coalitionCodes_complete

#check ATLWeakGames.CoalitionEnumeration.cgsMoves_nodup
#print axioms ATLWeakGames.CoalitionEnumeration.cgsMoves_nodup

#check ATLWeakGames.CoalitionEnumeration.cgsMoves_complete
#print axioms ATLWeakGames.CoalitionEnumeration.cgsMoves_complete

#check ATLWeakGames.CoalitionEnumeration.cgsMoves_length
#print axioms ATLWeakGames.CoalitionEnumeration.cgsMoves_length

#check ATLWeakGames.CoalitionEnumeration.cgs_allTimed_unit_bound
#print axioms ATLWeakGames.CoalitionEnumeration.cgs_allTimed_unit_bound

#check ATLWeakGames.CoalitionIndex.capacityTimed_value
#print axioms ATLWeakGames.CoalitionIndex.capacityTimed_value

#check ATLWeakGames.CoalitionIndex.capacityTimed_cost
#print axioms ATLWeakGames.CoalitionIndex.capacityTimed_cost

#check ATLWeakGames.CoalitionIndex.maskKeyTimed_value
#print axioms ATLWeakGames.CoalitionIndex.maskKeyTimed_value

#check ATLWeakGames.CoalitionIndex.maskKeyTimed_cost
#print axioms ATLWeakGames.CoalitionIndex.maskKeyTimed_cost

#check ATLWeakGames.CoalitionIndex.loop_encoded_at
#print axioms ATLWeakGames.CoalitionIndex.loop_encoded_at

#check ATLWeakGames.CoalitionIndex.enumerate_encoded_at
#print axioms ATLWeakGames.CoalitionIndex.enumerate_encoded_at

#check ATLWeakGames.CoalitionIndex.masks_encoded_at
#print axioms ATLWeakGames.CoalitionIndex.masks_encoded_at

#check ATLWeakGames.CoalitionCache.Table.size_eq
#print axioms ATLWeakGames.CoalitionCache.Table.size_eq

#check ATLWeakGames.CoalitionCache.prepareTimed_rows
#print axioms ATLWeakGames.CoalitionCache.prepareTimed_rows

#check ATLWeakGames.CoalitionCache.prepareTimed_cost
#print axioms ATLWeakGames.CoalitionCache.prepareTimed_cost

#check ATLWeakGames.CoalitionCache.prepareTimed_unit_bound
#print axioms ATLWeakGames.CoalitionCache.prepareTimed_unit_bound

#check ATLWeakGames.CoalitionCache.key_lt
#print axioms ATLWeakGames.CoalitionCache.key_lt

#check ATLWeakGames.CoalitionCache.lookup_mask
#print axioms ATLWeakGames.CoalitionCache.lookup_mask

#check ATLWeakGames.CoalitionCache.lookup_spec
#print axioms ATLWeakGames.CoalitionCache.lookup_spec

#check ATLWeakGames.CoalitionCache.lookupTimed_value
#print axioms ATLWeakGames.CoalitionCache.lookupTimed_value

#check ATLWeakGames.CoalitionCache.lookupTimed_cost
#print axioms ATLWeakGames.CoalitionCache.lookupTimed_cost

#check ATLWeakGames.CoalitionCache.queryTimed_value
#print axioms ATLWeakGames.CoalitionCache.queryTimed_value

#check ATLWeakGames.CoalitionCache.queryTimed_cost
#print axioms ATLWeakGames.CoalitionCache.queryTimed_cost

#check ATLWeakGames.CoalitionCache.queryTimed_rows
#print axioms ATLWeakGames.CoalitionCache.queryTimed_rows

#check ATLWeakGames.CoalitionDirectory.prepareEntryTimed_shape
#print axioms ATLWeakGames.CoalitionDirectory.prepareEntryTimed_shape

#check ATLWeakGames.CoalitionDirectory.fillTimed_shapes
#print axioms ATLWeakGames.CoalitionDirectory.fillTimed_shapes

#check ATLWeakGames.CoalitionDirectory.fillTimed_cost
#print axioms ATLWeakGames.CoalitionDirectory.fillTimed_cost

#check ATLWeakGames.CoalitionDirectory.Table.size_eq
#print axioms ATLWeakGames.CoalitionDirectory.Table.size_eq

#check ATLWeakGames.CoalitionDirectory.prepareTimed_shapes
#print axioms ATLWeakGames.CoalitionDirectory.prepareTimed_shapes

#check ATLWeakGames.CoalitionDirectory.prepareTimed_cost
#print axioms ATLWeakGames.CoalitionDirectory.prepareTimed_cost

#check ATLWeakGames.CoalitionDirectory.work_unit_bound
#print axioms ATLWeakGames.CoalitionDirectory.work_unit_bound

#check ATLWeakGames.CoalitionDirectory.prepareTimed_unit_bound
#print axioms ATLWeakGames.CoalitionDirectory.prepareTimed_unit_bound

#check ATLWeakGames.CoalitionDirectory.lookup_shape
#print axioms ATLWeakGames.CoalitionDirectory.lookup_shape

#check ATLWeakGames.CoalitionDirectory.lookupTimed_cost
#print axioms ATLWeakGames.CoalitionDirectory.lookupTimed_cost

#check ATLWeakGames.CoalitionDirectory.queryTimed_value
#print axioms ATLWeakGames.CoalitionDirectory.queryTimed_value

#check ATLWeakGames.CoalitionDirectory.queryTimed_cost
#print axioms ATLWeakGames.CoalitionDirectory.queryTimed_cost

#check ATLWeakGames.CoalitionDirectory.queryTimed_rows
#print axioms ATLWeakGames.CoalitionDirectory.queryTimed_rows

#check ATLWeakGames.CoalitionDirectory.prepareQueryTimed_unit_correct_bound
#print axioms ATLWeakGames.CoalitionDirectory.prepareQueryTimed_unit_correct_bound

#check ATLWeakGames.CoalitionDirectoryCGS.rows_positive
#print axioms ATLWeakGames.CoalitionDirectoryCGS.rows_positive

#check ATLWeakGames.CoalitionDirectoryCGS.prepareTimed_unit_linear
#print axioms ATLWeakGames.CoalitionDirectoryCGS.prepareTimed_unit_linear

#check ATLWeakGames.CoalitionDirectoryCGS.queryTimed_value
#print axioms ATLWeakGames.CoalitionDirectoryCGS.queryTimed_value

#check ATLWeakGames.CoalitionDirectoryCGS.queryTimed_semantic
#print axioms ATLWeakGames.CoalitionDirectoryCGS.queryTimed_semantic

#check ATLWeakGames.CoalitionDirectoryCGS.queryTimed_length
#print axioms ATLWeakGames.CoalitionDirectoryCGS.queryTimed_length

#check ATLWeakGames.CoalitionDirectoryCGS.queryTimed_cost
#print axioms ATLWeakGames.CoalitionDirectoryCGS.queryTimed_cost

#check ATLWeakGames.CoalitionDirectoryCGS.prepareQueryTimed_unit_correct_bound
#print axioms ATLWeakGames.CoalitionDirectoryCGS.prepareQueryTimed_unit_correct_bound

/-! ## Move interfaces and tuple views -/

#check ATLWeakGames.ProfileAdapters.getTimed_value
#print axioms ATLWeakGames.ProfileAdapters.getTimed_value

#check ATLWeakGames.ProfileAdapters.getTimed_cost
#print axioms ATLWeakGames.ProfileAdapters.getTimed_cost

#check ATLWeakGames.ProfileAdapters.getTimed_cost_le
#print axioms ATLWeakGames.ProfileAdapters.getTimed_cost_le

#check ATLWeakGames.ProfileAdapters.viewTimed_value
#print axioms ATLWeakGames.ProfileAdapters.viewTimed_value

#check ATLWeakGames.ProfileAdapters.viewTimed_cost
#print axioms ATLWeakGames.ProfileAdapters.viewTimed_cost

#check ATLWeakGames.ProfileAdapters.packTimed_value
#print axioms ATLWeakGames.ProfileAdapters.packTimed_value

#check ATLWeakGames.ProfileAdapters.packTimed_cost_le
#print axioms ATLWeakGames.ProfileAdapters.packTimed_cost_le

#check ATLWeakGames.ProfileAdapters.packTimed_roundtrip
#print axioms ATLWeakGames.ProfileAdapters.packTimed_roundtrip

#check ATLWeakGames.MaskAdapters.readTimed_value
#print axioms ATLWeakGames.MaskAdapters.readTimed_value

#check ATLWeakGames.MaskAdapters.readTimed_cost
#print axioms ATLWeakGames.MaskAdapters.readTimed_cost

#check ATLWeakGames.MaskAdapters.viewTimed_value
#print axioms ATLWeakGames.MaskAdapters.viewTimed_value

#check ATLWeakGames.MaskAdapters.viewTimed_cost
#print axioms ATLWeakGames.MaskAdapters.viewTimed_cost

#check ATLWeakGames.MaskAdapters.packTimed_value
#print axioms ATLWeakGames.MaskAdapters.packTimed_value

#check ATLWeakGames.MaskAdapters.packTimed_cost_le
#print axioms ATLWeakGames.MaskAdapters.packTimed_cost_le

#check ATLWeakGames.MaskAdapters.flip_code
#print axioms ATLWeakGames.MaskAdapters.flip_code

#check ATLWeakGames.MaskAdapters.flip_involution
#print axioms ATLWeakGames.MaskAdapters.flip_involution

#check ATLWeakGames.MaskAdapters.flipTimed_cost
#print axioms ATLWeakGames.MaskAdapters.flipTimed_cost

#check ATLWeakGames.MaskAdapters.equalTimed_correct
#print axioms ATLWeakGames.MaskAdapters.equalTimed_correct

#check ATLWeakGames.MaskAdapters.equalTimed_cost
#print axioms ATLWeakGames.MaskAdapters.equalTimed_cost

#check ATLWeakGames.CoalitionAdapters.selectedTimed_value
#print axioms ATLWeakGames.CoalitionAdapters.selectedTimed_value

#check ATLWeakGames.CoalitionAdapters.selectedTimed_cost
#print axioms ATLWeakGames.CoalitionAdapters.selectedTimed_cost

#check ATLWeakGames.CoalitionAdapters.viewTimed_value
#print axioms ATLWeakGames.CoalitionAdapters.viewTimed_value

#check ATLWeakGames.CoalitionAdapters.viewTimed_cost
#print axioms ATLWeakGames.CoalitionAdapters.viewTimed_cost

#check ATLWeakGames.CoalitionAdapters.mergeReadTimed_value
#print axioms ATLWeakGames.CoalitionAdapters.mergeReadTimed_value

#check ATLWeakGames.CoalitionAdapters.mergeReadTimed_cost
#print axioms ATLWeakGames.CoalitionAdapters.mergeReadTimed_cost

#check ATLWeakGames.CoalitionAdapters.combineTimed_value
#print axioms ATLWeakGames.CoalitionAdapters.combineTimed_value

#check ATLWeakGames.CoalitionAdapters.combineTimed_cost_le
#print axioms ATLWeakGames.CoalitionAdapters.combineTimed_cost_le

#check ATLWeakGames.CoalitionAdapters.mergeValue_eq_merge
#print axioms ATLWeakGames.CoalitionAdapters.mergeValue_eq_merge

#check ATLWeakGames.CoalitionAdapters.combineTimed_eq_combine
#print axioms ATLWeakGames.CoalitionAdapters.combineTimed_eq_combine

#check ATLWeakGames.CoalitionAdapters.combineTimed_decode
#print axioms ATLWeakGames.CoalitionAdapters.combineTimed_decode

#check ATLWeakGames.CoalitionTransition.queryTimed_value
#print axioms ATLWeakGames.CoalitionTransition.queryTimed_value

#check ATLWeakGames.CoalitionTransition.queryTimed_cost_le
#print axioms ATLWeakGames.CoalitionTransition.queryTimed_cost_le

#check ATLWeakGames.CoalitionTransition.queryTimed_unit_correct_bound
#print axioms ATLWeakGames.CoalitionTransition.queryTimed_unit_correct_bound

#check ATLWeakGames.CoalitionListViews.coordinate_radices
#print axioms ATLWeakGames.CoalitionListViews.coordinate_radices

#check ATLWeakGames.CoalitionListViews.radices_coordinate
#print axioms ATLWeakGames.CoalitionListViews.radices_coordinate

#check ATLWeakGames.CoalitionListViews.evalTimed_value
#print axioms ATLWeakGames.CoalitionListViews.evalTimed_value

#check ATLWeakGames.CoalitionListViews.evalTimed_cost
#print axioms ATLWeakGames.CoalitionListViews.evalTimed_cost

#check ATLWeakGames.CoalitionListViews.viewTimed_value
#print axioms ATLWeakGames.CoalitionListViews.viewTimed_value

#check ATLWeakGames.CoalitionListViews.viewTimed_cost
#print axioms ATLWeakGames.CoalitionListViews.viewTimed_cost

#check ATLWeakGames.CoalitionListViews.listTimed_value
#print axioms ATLWeakGames.CoalitionListViews.listTimed_value

#check ATLWeakGames.CoalitionListViews.listTimed_cost
#print axioms ATLWeakGames.CoalitionListViews.listTimed_cost

#check ATLWeakGames.CoalitionListViews.maskViewTimed_value
#print axioms ATLWeakGames.CoalitionListViews.maskViewTimed_value

#check ATLWeakGames.CoalitionListViews.maskViewTimed_cost
#print axioms ATLWeakGames.CoalitionListViews.maskViewTimed_cost

#check ATLWeakGames.CoalitionListViews.maskEvalTimed_cost
#print axioms ATLWeakGames.CoalitionListViews.maskEvalTimed_cost

#check ATLWeakGames.CoalitionListViews.masksTimed_value
#print axioms ATLWeakGames.CoalitionListViews.masksTimed_value

#check ATLWeakGames.CoalitionListViews.masksTimed_cost
#print axioms ATLWeakGames.CoalitionListViews.masksTimed_cost

#check ATLWeakGames.CoalitionListViews.equiv_radices
#print axioms ATLWeakGames.CoalitionListViews.equiv_radices

#check ATLWeakGames.CoalitionViewCache.values_rows
#print axioms ATLWeakGames.CoalitionViewCache.values_rows

#check ATLWeakGames.CoalitionViewCache.rowTimed_value
#print axioms ATLWeakGames.CoalitionViewCache.rowTimed_value

#check ATLWeakGames.CoalitionViewCache.rowTimed_cost
#print axioms ATLWeakGames.CoalitionViewCache.rowTimed_cost

#check ATLWeakGames.CoalitionViewCache.rowsTimed_value
#print axioms ATLWeakGames.CoalitionViewCache.rowsTimed_value

#check ATLWeakGames.CoalitionViewCache.rowsTimed_length
#print axioms ATLWeakGames.CoalitionViewCache.rowsTimed_length

#check ATLWeakGames.CoalitionViewCache.rowsTimed_unit_bound
#print axioms ATLWeakGames.CoalitionViewCache.rowsTimed_unit_bound

#check ATLWeakGames.CoalitionViewCache.Table.size_eq
#print axioms ATLWeakGames.CoalitionViewCache.Table.size_eq

#check ATLWeakGames.CoalitionViewCache.Table.coalitions_rows
#print axioms ATLWeakGames.CoalitionViewCache.Table.coalitions_rows

#check ATLWeakGames.CoalitionViewCache.prepareTimed_cost
#print axioms ATLWeakGames.CoalitionViewCache.prepareTimed_cost

#check ATLWeakGames.CoalitionViewCache.prepareTimed_unit_bound
#print axioms ATLWeakGames.CoalitionViewCache.prepareTimed_unit_bound

#check ATLWeakGames.CoalitionViewCache.key_lt
#print axioms ATLWeakGames.CoalitionViewCache.key_lt

#check ATLWeakGames.CoalitionViewCache.lookup_mask
#print axioms ATLWeakGames.CoalitionViewCache.lookup_mask

#check ATLWeakGames.CoalitionViewCache.lookup_spec
#print axioms ATLWeakGames.CoalitionViewCache.lookup_spec

#check ATLWeakGames.CoalitionViewCache.queryTimed_value
#print axioms ATLWeakGames.CoalitionViewCache.queryTimed_value

#check ATLWeakGames.CoalitionViewCache.queryTimed_cost
#print axioms ATLWeakGames.CoalitionViewCache.queryTimed_cost

#check ATLWeakGames.CoalitionViewCache.queryTimed_rows
#print axioms ATLWeakGames.CoalitionViewCache.queryTimed_rows

#check ATLWeakGames.CoalitionViewCache.values_radices
#print axioms ATLWeakGames.CoalitionViewCache.values_radices

#check ATLWeakGames.CoalitionViewCache.values_cast_radices
#print axioms ATLWeakGames.CoalitionViewCache.values_cast_radices

#check ATLWeakGames.CoalitionViewDirectory.fillTimed_shapes
#print axioms ATLWeakGames.CoalitionViewDirectory.fillTimed_shapes

#check ATLWeakGames.CoalitionViewDirectory.fillTimed_cost
#print axioms ATLWeakGames.CoalitionViewDirectory.fillTimed_cost

#check ATLWeakGames.CoalitionViewDirectory.Table.size_eq
#print axioms ATLWeakGames.CoalitionViewDirectory.Table.size_eq

#check ATLWeakGames.CoalitionViewDirectory.prepareTimed_cost
#print axioms ATLWeakGames.CoalitionViewDirectory.prepareTimed_cost

#check ATLWeakGames.CoalitionViewDirectory.work_unit_bound
#print axioms ATLWeakGames.CoalitionViewDirectory.work_unit_bound

#check ATLWeakGames.CoalitionViewDirectory.prepareTimed_unit_bound
#print axioms ATLWeakGames.CoalitionViewDirectory.prepareTimed_unit_bound

#check ATLWeakGames.CoalitionViewDirectory.lookup_shape
#print axioms ATLWeakGames.CoalitionViewDirectory.lookup_shape

#check ATLWeakGames.CoalitionViewDirectory.queryTimed_value
#print axioms ATLWeakGames.CoalitionViewDirectory.queryTimed_value

#check ATLWeakGames.CoalitionViewDirectory.queryTimed_cost
#print axioms ATLWeakGames.CoalitionViewDirectory.queryTimed_cost

#check ATLWeakGames.CoalitionViewDirectory.coalitionsTimed_value
#print axioms ATLWeakGames.CoalitionViewDirectory.coalitionsTimed_value

#check ATLWeakGames.CoalitionViewDirectory.coalitionsTimed_cost
#print axioms ATLWeakGames.CoalitionViewDirectory.coalitionsTimed_cost

#check ATLWeakGames.CoalitionViewDirectoryCGS.queryTimed_value
#print axioms ATLWeakGames.CoalitionViewDirectoryCGS.queryTimed_value

#check ATLWeakGames.CoalitionViewDirectoryCGS.queryTimed_rows
#print axioms ATLWeakGames.CoalitionViewDirectoryCGS.queryTimed_rows

#check ATLWeakGames.CoalitionViewDirectoryCGS.queryTimed_cost
#print axioms ATLWeakGames.CoalitionViewDirectoryCGS.queryTimed_cost

#check ATLWeakGames.CoalitionViewDirectoryCGS.prepareTimed_unit_linear
#print axioms ATLWeakGames.CoalitionViewDirectoryCGS.prepareTimed_unit_linear

#check ATLWeakGames.CoalitionViewDirectoryCGS.prepareQueryTimed_unit_correct_bound
#print axioms ATLWeakGames.CoalitionViewDirectoryCGS.prepareQueryTimed_unit_correct_bound

/-! ## Concrete models and strategic replies -/

#check ATLWeakGames.MaskInput.mapTimed_value
#print axioms ATLWeakGames.MaskInput.mapTimed_value

#check ATLWeakGames.MaskInput.mapped_size
#print axioms ATLWeakGames.MaskInput.mapped_size

#check ATLWeakGames.MaskInput.mapped_meaning
#print axioms ATLWeakGames.MaskInput.mapped_meaning

#check ATLWeakGames.MaskInput.coalitionCount_le
#print axioms ATLWeakGames.MaskInput.coalitionCount_le

#check ATLWeakGames.MaskInput.mapTimed_cost
#print axioms ATLWeakGames.MaskInput.mapTimed_cost

#check ATLWeakGames.MaskInput.mapTimed_linear
#print axioms ATLWeakGames.MaskInput.mapTimed_linear

#check ATLWeakGames.MaskInput.mapTimed_size
#print axioms ATLWeakGames.MaskInput.mapTimed_size

#check ATLWeakGames.MaskInput.mapTimed_meaning
#print axioms ATLWeakGames.MaskInput.mapTimed_meaning

#check ATLWeakGames.MaskInput.runTimed_true_iff_models
#print axioms ATLWeakGames.MaskInput.runTimed_true_iff_models

#check ATLWeakGames.MaskInput.runTimed_cost_separated
#print axioms ATLWeakGames.MaskInput.runTimed_cost_separated

#check ATLWeakGames.MaskInput.runTimed_linear
#print axioms ATLWeakGames.MaskInput.runTimed_linear

#check ATLWeakGames.MaskInput.unit_correct_cost
#print axioms ATLWeakGames.MaskInput.unit_correct_cost

#check ATLWeakGames.ConcreteModel.prepareTimed_bound
#print axioms ATLWeakGames.ConcreteModel.prepareTimed_bound

#check ATLWeakGames.ConcreteModel.movesTimed_value
#print axioms ATLWeakGames.ConcreteModel.movesTimed_value

#check ATLWeakGames.ConcreteModel.movesTimed_cost
#print axioms ATLWeakGames.ConcreteModel.movesTimed_cost

#check ATLWeakGames.ConcreteModel.movesTimed_rows
#print axioms ATLWeakGames.ConcreteModel.movesTimed_rows

#check ATLWeakGames.ConcreteModel.movesTimed_length_le
#print axioms ATLWeakGames.ConcreteModel.movesTimed_length_le

#check ATLWeakGames.ConcreteModel.transitionTimed_value
#print axioms ATLWeakGames.ConcreteModel.transitionTimed_value

#check ATLWeakGames.ConcreteModel.transitionTimed_bound
#print axioms ATLWeakGames.ConcreteModel.transitionTimed_bound

#check ATLWeakGames.ConcreteModel.referenceListing_aligned
#print axioms ATLWeakGames.ConcreteModel.referenceListing_aligned

#check ATLWeakGames.ConcreteModel.moves_cast_map
#print axioms ATLWeakGames.ConcreteModel.moves_cast_map

#check ATLWeakGames.ConcreteModel.aligned_complement
#print axioms ATLWeakGames.ConcreteModel.aligned_complement

#check ATLWeakGames.ConcreteModel.movesTimed_semantic
#print axioms ATLWeakGames.ConcreteModel.movesTimed_semantic

#check ATLWeakGames.ConcreteModel.movesTimed_complement
#print axioms ATLWeakGames.ConcreteModel.movesTimed_complement

#check ATLWeakGames.ConcreteChoices.choiceTimed_erase
#print axioms ATLWeakGames.ConcreteChoices.choiceTimed_erase

#check ATLWeakGames.ConcreteChoices.choiceTimed_refines
#print axioms ATLWeakGames.ConcreteChoices.choiceTimed_refines

#check ATLWeakGames.ConcreteChoices.choiceTimed_length_le
#print axioms ATLWeakGames.ConcreteChoices.choiceTimed_length_le

#check ATLWeakGames.ConcreteChoices.choiceTimed_box_cost
#print axioms ATLWeakGames.ConcreteChoices.choiceTimed_box_cost

#check ATLWeakGames.ConcreteChoices.choiceTimed_diamond_cost
#print axioms ATLWeakGames.ConcreteChoices.choiceTimed_diamond_cost

#check ATLWeakGames.ConcreteChoices.choiceTimed_bound
#print axioms ATLWeakGames.ConcreteChoices.choiceTimed_bound

#check ATLWeakGames.ConcreteChoices.choiceTimed_correct_cost
#print axioms ATLWeakGames.ConcreteChoices.choiceTimed_correct_cost

#check ATLWeakGames.ConcreteResponses.query_lookup
#print axioms ATLWeakGames.ConcreteResponses.query_lookup

#check ATLWeakGames.ConcreteResponses.responseTimed_decode
#print axioms ATLWeakGames.ConcreteResponses.responseTimed_decode

#check ATLWeakGames.ConcreteResponses.responseTimed_length
#print axioms ATLWeakGames.ConcreteResponses.responseTimed_length

#check ATLWeakGames.ConcreteResponses.responseTimed_bound
#print axioms ATLWeakGames.ConcreteResponses.responseTimed_bound

#check ATLWeakGames.ConcreteResponses.remainingTimed_decode
#print axioms ATLWeakGames.ConcreteResponses.remainingTimed_decode

#check ATLWeakGames.ConcreteResponses.remainingTimed_length
#print axioms ATLWeakGames.ConcreteResponses.remainingTimed_length

#check ATLWeakGames.ConcreteResponses.remainingTimed_bound
#print axioms ATLWeakGames.ConcreteResponses.remainingTimed_bound

#check ATLWeakGames.ConcreteResponses.remainingTimed_sound
#print axioms ATLWeakGames.ConcreteResponses.remainingTimed_sound

#check ATLWeakGames.ConcreteResponses.remainingTimed_complete
#print axioms ATLWeakGames.ConcreteResponses.remainingTimed_complete

#check ATLWeakGames.ConcreteResponses.remainingTimed_correct_cost
#print axioms ATLWeakGames.ConcreteResponses.remainingTimed_correct_cost

/-! ## Coalition masks and symbolic compilation -/

#check ATLWeakGames.PayloadMap.node_refsBelow
#print axioms ATLWeakGames.PayloadMap.node_refsBelow

#check ATLWeakGames.PayloadMap.built_store
#print axioms ATLWeakGames.PayloadMap.built_store

#check ATLWeakGames.PayloadMap.built_root
#print axioms ATLWeakGames.PayloadMap.built_root

#check ATLWeakGames.PayloadMap.store_empty
#print axioms ATLWeakGames.PayloadMap.store_empty

#check ATLWeakGames.PayloadMap.push_map
#print axioms ATLWeakGames.PayloadMap.push_map

#check ATLWeakGames.PayloadMap.rebase_map
#print axioms ATLWeakGames.PayloadMap.rebase_map

#check ATLWeakGames.PayloadMap.auxiliary_map
#print axioms ATLWeakGames.PayloadMap.auxiliary_map

#check ATLWeakGames.PayloadMap.build_map
#print axioms ATLWeakGames.PayloadMap.build_map

#check ATLWeakGames.PayloadMap.rowsWellFormed_map
#print axioms ATLWeakGames.PayloadMap.rowsWellFormed_map

#check ATLWeakGames.PayloadMap.compileProgram_map
#print axioms ATLWeakGames.PayloadMap.compileProgram_map

#check ATLWeakGames.PayloadMap.normalize_map
#print axioms ATLWeakGames.PayloadMap.normalize_map

#check ATLWeakGames.PayloadMap.compileInput_map
#print axioms ATLWeakGames.PayloadMap.compileInput_map

#check ATLWeakGames.PayloadMap.program_size
#print axioms ATLWeakGames.PayloadMap.program_size

#check ATLWeakGames.PayloadMap.program_root
#print axioms ATLWeakGames.PayloadMap.program_root

#check ATLWeakGames.PayloadMap.program_rows
#print axioms ATLWeakGames.PayloadMap.program_rows

#check ATLWeakGames.PayloadMap.initial_map
#print axioms ATLWeakGames.PayloadMap.initial_map

#check ATLWeakGames.PayloadMap.resolve_map
#print axioms ATLWeakGames.PayloadMap.resolve_map

#check ATLWeakGames.PayloadMap.lookup_map
#print axioms ATLWeakGames.PayloadMap.lookup_map

#check ATLWeakGames.PayloadMap.base_map
#print axioms ATLWeakGames.PayloadMap.base_map

#check ATLWeakGames.PayloadMap.dual_map
#print axioms ATLWeakGames.PayloadMap.dual_map

#check ATLWeakGames.PayloadMap.programNode_map
#print axioms ATLWeakGames.PayloadMap.programNode_map

#check ATLWeakGames.PayloadMap.accepting_map
#print axioms ATLWeakGames.PayloadMap.accepting_map

#check ATLWeakGames.PayloadMap.emit_map
#print axioms ATLWeakGames.PayloadMap.emit_map

#check ATLWeakGames.PayloadMap.programSchema_map
#print axioms ATLWeakGames.PayloadMap.programSchema_map

#check ATLWeakGames.PayloadMap.atoms_map
#print axioms ATLWeakGames.PayloadMap.atoms_map

#check ATLWeakGames.MaskProgram.input_map
#print axioms ATLWeakGames.MaskProgram.input_map

#check ATLWeakGames.MaskProgram.compiled_erasure
#print axioms ATLWeakGames.MaskProgram.compiled_erasure

#check ATLWeakGames.MaskProgram.prepareTimed_program
#print axioms ATLWeakGames.MaskProgram.prepareTimed_program

#check ATLWeakGames.MaskProgram.prepareTimed_erasure
#print axioms ATLWeakGames.MaskProgram.prepareTimed_erasure

#check ATLWeakGames.MaskProgram.prepareTimed_root
#print axioms ATLWeakGames.MaskProgram.prepareTimed_root

#check ATLWeakGames.MaskProgram.prepareTimed_rows
#print axioms ATLWeakGames.MaskProgram.prepareTimed_rows

#check ATLWeakGames.MaskProgram.prepareTimed_states
#print axioms ATLWeakGames.MaskProgram.prepareTimed_states

#check ATLWeakGames.MaskProgram.prepareTimed_bound
#print axioms ATLWeakGames.MaskProgram.prepareTimed_bound

#check ATLWeakGames.MaskProgram.mask_flip_correct
#print axioms ATLWeakGames.MaskProgram.mask_flip_correct

#check ATLWeakGames.MaskProgram.prepareTimed_accepts_iff
#print axioms ATLWeakGames.MaskProgram.prepareTimed_accepts_iff

#check ATLWeakGames.MaskEmission.emitTimed_value
#print axioms ATLWeakGames.MaskEmission.emitTimed_value

#check ATLWeakGames.MaskEmission.emitTimed_bound
#print axioms ATLWeakGames.MaskEmission.emitTimed_bound

#check ATLWeakGames.MaskEmission.schemaTimed_value
#print axioms ATLWeakGames.MaskEmission.schemaTimed_value

#check ATLWeakGames.MaskEmission.schemaTimed_bound
#print axioms ATLWeakGames.MaskEmission.schemaTimed_bound

#check ATLWeakGames.MaskEmission.schemaTimed_erasure
#print axioms ATLWeakGames.MaskEmission.schemaTimed_erasure

#check ATLWeakGames.MaskEmission.resolveTimed_value
#print axioms ATLWeakGames.MaskEmission.resolveTimed_value

#check ATLWeakGames.MaskEmission.resolveTimed_cost
#print axioms ATLWeakGames.MaskEmission.resolveTimed_cost

#check ATLWeakGames.MaskEmission.collectTimed_eq
#print axioms ATLWeakGames.MaskEmission.collectTimed_eq

#check ATLWeakGames.MaskEmission.collectTimed_value
#print axioms ATLWeakGames.MaskEmission.collectTimed_value

#check ATLWeakGames.MaskEmission.collectTimed_emit_bound
#print axioms ATLWeakGames.MaskEmission.collectTimed_emit_bound

#check ATLWeakGames.MaskEmission.atomsTimed_value
#print axioms ATLWeakGames.MaskEmission.atomsTimed_value

#check ATLWeakGames.MaskEmission.atomsTimed_erasure
#print axioms ATLWeakGames.MaskEmission.atomsTimed_erasure

#check ATLWeakGames.MaskEmission.atomsTimed_length
#print axioms ATLWeakGames.MaskEmission.atomsTimed_length

#check ATLWeakGames.MaskEmission.atomsTimed_bound
#print axioms ATLWeakGames.MaskEmission.atomsTimed_bound

#check ATLWeakGames.MaskEmission.atomsTimed_correct_cost
#print axioms ATLWeakGames.MaskEmission.atomsTimed_correct_cost

/-! ## Support pruning and canonical vertices -/

#check ATLWeakGames.MaskAtom.stateEqualTimed_correct
#print axioms ATLWeakGames.MaskAtom.stateEqualTimed_correct

#check ATLWeakGames.MaskAtom.equalTimed_correct
#print axioms ATLWeakGames.MaskAtom.equalTimed_correct

#check ATLWeakGames.MaskAtom.equalTimed_bound
#print axioms ATLWeakGames.MaskAtom.equalTimed_bound

#check ATLWeakGames.MaskAtom.erase_injective
#print axioms ATLWeakGames.MaskAtom.erase_injective

#check ATLWeakGames.MaskAtom.equalTimed_erasure
#print axioms ATLWeakGames.MaskAtom.equalTimed_erasure

#check ATLWeakGames.ListSupports.mem_erase
#print axioms ATLWeakGames.ListSupports.mem_erase

#check ATLWeakGames.ListSupports.erase_append
#print axioms ATLWeakGames.ListSupports.erase_append

#check ATLWeakGames.ListSupports.allWithTimed_value
#print axioms ATLWeakGames.ListSupports.allWithTimed_value

#check ATLWeakGames.ListSupports.allWithTimed_bound
#print axioms ATLWeakGames.ListSupports.allWithTimed_bound

#check ATLWeakGames.ListSupports.memberTimed_correct
#print axioms ATLWeakGames.ListSupports.memberTimed_correct

#check ATLWeakGames.ListSupports.memberTimed_bound
#print axioms ATLWeakGames.ListSupports.memberTimed_bound

#check ATLWeakGames.ListSupports.subsetTimed_correct
#print axioms ATLWeakGames.ListSupports.subsetTimed_correct

#check ATLWeakGames.ListSupports.subsetTimed_bound
#print axioms ATLWeakGames.ListSupports.subsetTimed_bound

#check ATLWeakGames.ListSupports.subsetTimed_small_bound
#print axioms ATLWeakGames.ListSupports.subsetTimed_small_bound

#check ATLWeakGames.ListSupports.implicationTimed_correct
#print axioms ATLWeakGames.ListSupports.implicationTimed_correct

#check ATLWeakGames.ListSupports.minimalTestTimed_correct
#print axioms ATLWeakGames.ListSupports.minimalTestTimed_correct

#check ATLWeakGames.ListSupports.map_filter
#print axioms ATLWeakGames.ListSupports.map_filter

#check ATLWeakGames.ListSupports.pruneTimed_erasure
#print axioms ATLWeakGames.ListSupports.pruneTimed_erasure

#check ATLWeakGames.ListSupports.pruneTimed_length
#print axioms ATLWeakGames.ListSupports.pruneTimed_length

#check ATLWeakGames.ListSupports.pruneTimed_support_length
#print axioms ATLWeakGames.ListSupports.pruneTimed_support_length

#check ATLWeakGames.ListSupports.pruneTimed_small_bound
#print axioms ATLWeakGames.ListSupports.pruneTimed_small_bound

#check ATLWeakGames.MaskSupports.crossTimed_value
#print axioms ATLWeakGames.MaskSupports.crossTimed_value

#check ATLWeakGames.MaskSupports.crossTimed_erasure
#print axioms ATLWeakGames.MaskSupports.crossTimed_erasure

#check ATLWeakGames.MaskSupports.candidateTimed_erasure
#print axioms ATLWeakGames.MaskSupports.candidateTimed_erasure

#check ATLWeakGames.MaskSupports.candidateTimed_emit_shape
#print axioms ATLWeakGames.MaskSupports.candidateTimed_emit_shape

#check ATLWeakGames.MaskSupports.candidateTimed_emit_bound
#print axioms ATLWeakGames.MaskSupports.candidateTimed_emit_bound

#check ATLWeakGames.MaskSupports.supportsTimed_erasure
#print axioms ATLWeakGames.MaskSupports.supportsTimed_erasure

#check ATLWeakGames.MaskSupports.supportsTimed_shape
#print axioms ATLWeakGames.MaskSupports.supportsTimed_shape

#check ATLWeakGames.MaskSupports.supportsTimed_bound
#print axioms ATLWeakGames.MaskSupports.supportsTimed_bound

#check ATLWeakGames.MaskSupports.supportsTimed_correct_cost
#print axioms ATLWeakGames.MaskSupports.supportsTimed_correct_cost

#check ATLWeakGames.CountedUnique.differentTimed_value
#print axioms ATLWeakGames.CountedUnique.differentTimed_value

#check ATLWeakGames.CountedUnique.uniqueTimed_mem
#print axioms ATLWeakGames.CountedUnique.uniqueTimed_mem

#check ATLWeakGames.CountedUnique.uniqueTimed_length
#print axioms ATLWeakGames.CountedUnique.uniqueTimed_length

#check ATLWeakGames.CountedUnique.uniqueTimed_erasure
#print axioms ATLWeakGames.CountedUnique.uniqueTimed_erasure

#check ATLWeakGames.CountedUnique.uniqueTimed_erased_nodup
#print axioms ATLWeakGames.CountedUnique.uniqueTimed_erased_nodup

#check ATLWeakGames.CountedUnique.uniqueTimed_bound
#print axioms ATLWeakGames.CountedUnique.uniqueTimed_bound

#check ATLWeakGames.CountedUnique.uniqueTimed_bounded_length
#print axioms ATLWeakGames.CountedUnique.uniqueTimed_bounded_length

#check ATLWeakGames.CountedUnique.supportEqualTimed_correct
#print axioms ATLWeakGames.CountedUnique.supportEqualTimed_correct

#check ATLWeakGames.CountedUnique.supportEqualTimed_small_bound
#print axioms ATLWeakGames.CountedUnique.supportEqualTimed_small_bound

#check ATLWeakGames.CountedUnique.traverseTimed_uniform_bound
#print axioms ATLWeakGames.CountedUnique.traverseTimed_uniform_bound

#check ATLWeakGames.CountedUnique.flatMap_length_bound
#print axioms ATLWeakGames.CountedUnique.flatMap_length_bound

#check ATLWeakGames.MaskCanonical.atomErase_eq_choice
#print axioms ATLWeakGames.MaskCanonical.atomErase_eq_choice

#check ATLWeakGames.MaskCanonical.supportsTimed_erasure
#print axioms ATLWeakGames.MaskCanonical.supportsTimed_erasure

#check ATLWeakGames.MaskCanonical.supportsTimed_shape
#print axioms ATLWeakGames.MaskCanonical.supportsTimed_shape

#check ATLWeakGames.MaskCanonical.supportsTimed_bound
#print axioms ATLWeakGames.MaskCanonical.supportsTimed_bound

#check ATLWeakGames.MaskCanonical.atomsTimed_erasure
#print axioms ATLWeakGames.MaskCanonical.atomsTimed_erasure

#check ATLWeakGames.MaskCanonical.atomsTimed_reference
#print axioms ATLWeakGames.MaskCanonical.atomsTimed_reference

#check ATLWeakGames.MaskCanonical.atomsTimed_length
#print axioms ATLWeakGames.MaskCanonical.atomsTimed_length

#check ATLWeakGames.MaskCanonical.atomsTimed_erased_nodup
#print axioms ATLWeakGames.MaskCanonical.atomsTimed_erased_nodup

#check ATLWeakGames.MaskCanonical.atomsTimed_bound
#print axioms ATLWeakGames.MaskCanonical.atomsTimed_bound

#check ATLWeakGames.MaskCanonical.rowsTimed_value
#print axioms ATLWeakGames.MaskCanonical.rowsTimed_value

#check ATLWeakGames.MaskCanonical.rowsTimed_erasure
#print axioms ATLWeakGames.MaskCanonical.rowsTimed_erasure

#check ATLWeakGames.MaskCanonical.rowsTimed_shape
#print axioms ATLWeakGames.MaskCanonical.rowsTimed_shape

#check ATLWeakGames.MaskCanonical.rowsTimed_bound
#print axioms ATLWeakGames.MaskCanonical.rowsTimed_bound

#check ATLWeakGames.MaskCanonical.rowsTimed_correct_cost
#print axioms ATLWeakGames.MaskCanonical.rowsTimed_correct_cost

#check ATLWeakGames.ConcreteCanonical.atomBlockTimed_erasure
#print axioms ATLWeakGames.ConcreteCanonical.atomBlockTimed_erasure

#check ATLWeakGames.ConcreteCanonical.atomBlockTimed_length
#print axioms ATLWeakGames.ConcreteCanonical.atomBlockTimed_length

#check ATLWeakGames.ConcreteCanonical.atomBlockTimed_bound
#print axioms ATLWeakGames.ConcreteCanonical.atomBlockTimed_bound

#check ATLWeakGames.ConcreteCanonical.supportBlockTimed_erasure
#print axioms ATLWeakGames.ConcreteCanonical.supportBlockTimed_erasure

#check ATLWeakGames.ConcreteCanonical.supportBlockTimed_length
#print axioms ATLWeakGames.ConcreteCanonical.supportBlockTimed_length

#check ATLWeakGames.ConcreteCanonical.supportBlockTimed_bound
#print axioms ATLWeakGames.ConcreteCanonical.supportBlockTimed_bound

#check ATLWeakGames.ConcreteCanonical.stateBlockTimed_erasure
#print axioms ATLWeakGames.ConcreteCanonical.stateBlockTimed_erasure

#check ATLWeakGames.ConcreteCanonical.stateBlockTimed_length
#print axioms ATLWeakGames.ConcreteCanonical.stateBlockTimed_length

#check ATLWeakGames.ConcreteCanonical.stateBlockTimed_bound
#print axioms ATLWeakGames.ConcreteCanonical.stateBlockTimed_bound

#check ATLWeakGames.ConcreteCanonical.stateBlockTimed_erased_nodup
#print axioms ATLWeakGames.ConcreteCanonical.stateBlockTimed_erased_nodup

#check ATLWeakGames.ConcreteCanonical.stateBlockTimed_correct_cost
#print axioms ATLWeakGames.ConcreteCanonical.stateBlockTimed_correct_cost

#check ATLWeakGames.ConcreteVertices.erase_sourceTag
#print axioms ATLWeakGames.ConcreteVertices.erase_sourceTag

#check ATLWeakGames.ConcreteVertices.programStatesTimed_value
#print axioms ATLWeakGames.ConcreteVertices.programStatesTimed_value

#check ATLWeakGames.ConcreteVertices.programStatesTimed_erasure
#print axioms ATLWeakGames.ConcreteVertices.programStatesTimed_erasure

#check ATLWeakGames.ConcreteVertices.programStatesTimed_length
#print axioms ATLWeakGames.ConcreteVertices.programStatesTimed_length

#check ATLWeakGames.ConcreteVertices.programStatesTimed_bound
#print axioms ATLWeakGames.ConcreteVertices.programStatesTimed_bound

#check ATLWeakGames.ConcreteVertices.volume_eq
#print axioms ATLWeakGames.ConcreteVertices.volume_eq

#check ATLWeakGames.ConcreteVertices.states_le_volume
#print axioms ATLWeakGames.ConcreteVertices.states_le_volume

#check ATLWeakGames.ConcreteVertices.one_le_volume
#print axioms ATLWeakGames.ConcreteVertices.one_le_volume

#check ATLWeakGames.ConcreteVertices.stateBlockTimed_erasure
#print axioms ATLWeakGames.ConcreteVertices.stateBlockTimed_erasure

#check ATLWeakGames.ConcreteVertices.stateBlockTimed_length
#print axioms ATLWeakGames.ConcreteVertices.stateBlockTimed_length

#check ATLWeakGames.ConcreteVertices.stateBlockTimed_bound
#print axioms ATLWeakGames.ConcreteVertices.stateBlockTimed_bound

#check ATLWeakGames.ConcreteVertices.familyTimed_erasure
#print axioms ATLWeakGames.ConcreteVertices.familyTimed_erasure

#check ATLWeakGames.ConcreteVertices.familyTimed_length
#print axioms ATLWeakGames.ConcreteVertices.familyTimed_length

#check ATLWeakGames.ConcreteVertices.familyTimed_bound
#print axioms ATLWeakGames.ConcreteVertices.familyTimed_bound

#check ATLWeakGames.ConcreteVertices.familiesTimed_erasure
#print axioms ATLWeakGames.ConcreteVertices.familiesTimed_erasure

#check ATLWeakGames.ConcreteVertices.familiesTimed_length
#print axioms ATLWeakGames.ConcreteVertices.familiesTimed_length

#check ATLWeakGames.ConcreteVertices.familiesTimed_bound
#print axioms ATLWeakGames.ConcreteVertices.familiesTimed_bound

#check ATLWeakGames.ConcreteVertices.verticesTimed_erasure
#print axioms ATLWeakGames.ConcreteVertices.verticesTimed_erasure

#check ATLWeakGames.ConcreteVertices.verticesTimed_erased_nodup
#print axioms ATLWeakGames.ConcreteVertices.verticesTimed_erased_nodup

#check ATLWeakGames.ConcreteVertices.nodup_of_map
#print axioms ATLWeakGames.ConcreteVertices.nodup_of_map

#check ATLWeakGames.ConcreteVertices.verticesTimed_nodup
#print axioms ATLWeakGames.ConcreteVertices.verticesTimed_nodup

#check ATLWeakGames.ConcreteVertices.verticesTimed_complete
#print axioms ATLWeakGames.ConcreteVertices.verticesTimed_complete

#check ATLWeakGames.ConcreteVertices.verticesTimed_length
#print axioms ATLWeakGames.ConcreteVertices.verticesTimed_length

#check ATLWeakGames.ConcreteVertices.verticesTimed_bound
#print axioms ATLWeakGames.ConcreteVertices.verticesTimed_bound

#check ATLWeakGames.ConcreteVertices.verticesTimed_correct_cost
#print axioms ATLWeakGames.ConcreteVertices.verticesTimed_correct_cost

#check ATLWeakGames.ConcreteVertices.numberedTimed_erase
#print axioms ATLWeakGames.ConcreteVertices.numberedTimed_erase

#check ATLWeakGames.ConcreteVertices.numberedTimed_at
#print axioms ATLWeakGames.ConcreteVertices.numberedTimed_at

#check ATLWeakGames.ConcreteVertices.numberedTimed_length
#print axioms ATLWeakGames.ConcreteVertices.numberedTimed_length

#check ATLWeakGames.ConcreteVertices.numberedTimed_bound
#print axioms ATLWeakGames.ConcreteVertices.numberedTimed_bound

#check ATLWeakGames.ConcreteVertices.compiled_verticesTimed_length
#print axioms ATLWeakGames.ConcreteVertices.compiled_verticesTimed_length

#check ATLWeakGames.ConcreteVertices.compiled_numberedTimed_bound
#print axioms ATLWeakGames.ConcreteVertices.compiled_numberedTimed_bound

/-! ## Position directories and edge destinations -/

#check ATLWeakGames.ConcreteDirectories.position_scan_map
#print axioms ATLWeakGames.ConcreteDirectories.position_scan_map

#check ATLWeakGames.ConcreteDirectories.position_prepare_map
#print axioms ATLWeakGames.ConcreteDirectories.position_prepare_map

#check ATLWeakGames.ConcreteDirectories.parent_scan_map
#print axioms ATLWeakGames.ConcreteDirectories.parent_scan_map

#check ATLWeakGames.ConcreteDirectories.slot_erasure
#print axioms ATLWeakGames.ConcreteDirectories.slot_erasure

#check ATLWeakGames.ConcreteDirectories.vertexKey_erasure
#print axioms ATLWeakGames.ConcreteDirectories.vertexKey_erasure

#check ATLWeakGames.ConcreteDirectories.erase_state_eq
#print axioms ATLWeakGames.ConcreteDirectories.erase_state_eq

#check ATLWeakGames.ConcreteDirectories.directory_erasure
#print axioms ATLWeakGames.ConcreteDirectories.directory_erasure

#check ATLWeakGames.ConcreteDirectories.directory_lookup_spec
#print axioms ATLWeakGames.ConcreteDirectories.directory_lookup_spec

#check ATLWeakGames.ConcreteDirectories.stateOffset_spec
#print axioms ATLWeakGames.ConcreteDirectories.stateOffset_spec

#check ATLWeakGames.ConcreteDirectories.queryTimed_value
#print axioms ATLWeakGames.ConcreteDirectories.queryTimed_value

#check ATLWeakGames.ConcreteDirectories.queryTimed_cost
#print axioms ATLWeakGames.ConcreteDirectories.queryTimed_cost

#check ATLWeakGames.ConcreteDirectories.kind_erasure
#print axioms ATLWeakGames.ConcreteDirectories.kind_erasure

#check ATLWeakGames.ConcreteDirectories.parents_erasure
#print axioms ATLWeakGames.ConcreteDirectories.parents_erasure

#check ATLWeakGames.ConcreteDirectories.parents_sound
#print axioms ATLWeakGames.ConcreteDirectories.parents_sound

#check ATLWeakGames.ConcreteDirectories.parents_semantic_spec
#print axioms ATLWeakGames.ConcreteDirectories.parents_semantic_spec

#check ATLWeakGames.ConcreteDirectories.stateTimed_vertices
#print axioms ATLWeakGames.ConcreteDirectories.stateTimed_vertices

#check ATLWeakGames.ConcreteDirectories.stateTimed_directory_size
#print axioms ATLWeakGames.ConcreteDirectories.stateTimed_directory_size

#check ATLWeakGames.ConcreteDirectories.prepareTimed_vertices
#print axioms ATLWeakGames.ConcreteDirectories.prepareTimed_vertices

#check ATLWeakGames.ConcreteDirectories.prepareTimed_erase
#print axioms ATLWeakGames.ConcreteDirectories.prepareTimed_erase

#check ATLWeakGames.ConcreteDirectories.prepareTimed_entries_erasure
#print axioms ATLWeakGames.ConcreteDirectories.prepareTimed_entries_erasure

#check ATLWeakGames.ConcreteDirectories.prepareTimed_parent_spec
#print axioms ATLWeakGames.ConcreteDirectories.prepareTimed_parent_spec

#check ATLWeakGames.ConcreteDirectories.prepareTimed_covers
#print axioms ATLWeakGames.ConcreteDirectories.prepareTimed_covers

#check ATLWeakGames.ConcreteDirectories.prepareTimed_length
#print axioms ATLWeakGames.ConcreteDirectories.prepareTimed_length

#check ATLWeakGames.ConcreteDirectories.prepareTimed_bound
#print axioms ATLWeakGames.ConcreteDirectories.prepareTimed_bound

#check ATLWeakGames.ConcreteDirectories.compiled_prepareTimed_bound
#print axioms ATLWeakGames.ConcreteDirectories.compiled_prepareTimed_bound

#check ATLWeakGames.ConcreteEdgeTargets.query_refines
#print axioms ATLWeakGames.ConcreteEdgeTargets.query_refines

#check ATLWeakGames.ConcreteEdgeTargets.query_lookup
#print axioms ATLWeakGames.ConcreteEdgeTargets.query_lookup

#check ATLWeakGames.ConcreteEdgeTargets.countTimed_map
#print axioms ATLWeakGames.ConcreteEdgeTargets.countTimed_map

#check ATLWeakGames.ConcreteEdgeTargets.terminalsTimed_refines
#print axioms ATLWeakGames.ConcreteEdgeTargets.terminalsTimed_refines

#check ATLWeakGames.ConcreteEdgeTargets.terminalsTimed_cost
#print axioms ATLWeakGames.ConcreteEdgeTargets.terminalsTimed_cost

#check ATLWeakGames.ConcreteEdgeTargets.responseTimed_refines
#print axioms ATLWeakGames.ConcreteEdgeTargets.responseTimed_refines

#check ATLWeakGames.ConcreteEdgeTargets.choiceTimed_refines
#print axioms ATLWeakGames.ConcreteEdgeTargets.choiceTimed_refines

#check ATLWeakGames.ConcreteEdgeTargets.remainingTimed_decode
#print axioms ATLWeakGames.ConcreteEdgeTargets.remainingTimed_decode

#check ATLWeakGames.ConcreteEdgeTargets.remainingTimed_length
#print axioms ATLWeakGames.ConcreteEdgeTargets.remainingTimed_length

#check ATLWeakGames.ConcreteEdgeTargets.remainingTimed_bound
#print axioms ATLWeakGames.ConcreteEdgeTargets.remainingTimed_bound

#check ATLWeakGames.ConcreteEdgeTargets.indices_eq_of_decode
#print axioms ATLWeakGames.ConcreteEdgeTargets.indices_eq_of_decode

#check ATLWeakGames.ConcreteEdgeTargets.remainingTimed_refines
#print axioms ATLWeakGames.ConcreteEdgeTargets.remainingTimed_refines

#check ATLWeakGames.ConcreteEdges.bundle_mass
#print axioms ATLWeakGames.ConcreteEdges.bundle_mass

#check ATLWeakGames.ConcreteEdges.entries_mass
#print axioms ATLWeakGames.ConcreteEdges.entries_mass

#check ATLWeakGames.ConcreteEdges.recordTimed_value
#print axioms ATLWeakGames.ConcreteEdges.recordTimed_value

#check ATLWeakGames.ConcreteEdges.recordTimed_refines
#print axioms ATLWeakGames.ConcreteEdges.recordTimed_refines

#check ATLWeakGames.ConcreteEdges.recordTimed_length
#print axioms ATLWeakGames.ConcreteEdges.recordTimed_length

#check ATLWeakGames.ConcreteEdges.recordTimed_bound
#print axioms ATLWeakGames.ConcreteEdges.recordTimed_bound

#check ATLWeakGames.ConcreteEdges.buildTimed_refines
#print axioms ATLWeakGames.ConcreteEdges.buildTimed_refines

#check ATLWeakGames.ConcreteEdges.buildTimed_correspondence
#print axioms ATLWeakGames.ConcreteEdges.buildTimed_correspondence

#check ATLWeakGames.ConcreteEdges.buildTimed_length
#print axioms ATLWeakGames.ConcreteEdges.buildTimed_length

#check ATLWeakGames.ConcreteEdges.buildTimed_bound
#print axioms ATLWeakGames.ConcreteEdges.buildTimed_bound

#check ATLWeakGames.ConcreteEdges.prepared_good
#print axioms ATLWeakGames.ConcreteEdges.prepared_good

#check ATLWeakGames.ConcreteEdges.prepareTimed_vertices
#print axioms ATLWeakGames.ConcreteEdges.prepareTimed_vertices

#check ATLWeakGames.ConcreteEdges.prepareTimed_correspondence
#print axioms ATLWeakGames.ConcreteEdges.prepareTimed_correspondence

#check ATLWeakGames.ConcreteEdges.prepareTimed_endpoints
#print axioms ATLWeakGames.ConcreteEdges.prepareTimed_endpoints

#check ATLWeakGames.ConcreteEdges.prepareTimed_length
#print axioms ATLWeakGames.ConcreteEdges.prepareTimed_length

#check ATLWeakGames.ConcreteEdges.prepareTimed_bound
#print axioms ATLWeakGames.ConcreteEdges.prepareTimed_bound

#check ATLWeakGames.ConcreteEdges.compiled_prepareTimed_length
#print axioms ATLWeakGames.ConcreteEdges.compiled_prepareTimed_length

#check ATLWeakGames.ConcreteEdges.compiled_prepareTimed_bound
#print axioms ATLWeakGames.ConcreteEdges.compiled_prepareTimed_bound

/-! ## Concrete adjacency and priorities -/

#check ATLWeakGames.ConcreteAdjacency.prepared_edges_fit
#print axioms ATLWeakGames.ConcreteAdjacency.prepared_edges_fit

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_vertices
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_vertices

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_erasure
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_erasure

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_vertexCount
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_vertexCount

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_vertexCount_bound
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_vertexCount_bound

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_rows_size
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_rows_size

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_correspondence
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_correspondence

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_targets_bounded
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_targets_bounded

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_total
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_total

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_query_correspondence
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_query_correspondence

#check ATLWeakGames.ConcreteAdjacency.prepareTimed_bound
#print axioms ATLWeakGames.ConcreteAdjacency.prepareTimed_bound

#check ATLWeakGames.ConcreteAdjacency.compiled_prepareTimed_bound
#print axioms ATLWeakGames.ConcreteAdjacency.compiled_prepareTimed_bound

#check ATLWeakGames.ConcreteMetadata.evalCell_map
#print axioms ATLWeakGames.ConcreteMetadata.evalCell_map

#check ATLWeakGames.ConcreteMetadata.packTimed_map
#print axioms ATLWeakGames.ConcreteMetadata.packTimed_map

#check ATLWeakGames.ConcreteMetadata.rankTimed_refines
#print axioms ATLWeakGames.ConcreteMetadata.rankTimed_refines

#check ATLWeakGames.ConcreteMetadata.rankTimed_cost
#print axioms ATLWeakGames.ConcreteMetadata.rankTimed_cost

#check ATLWeakGames.ConcreteMetadata.owner_erasure
#print axioms ATLWeakGames.ConcreteMetadata.owner_erasure

#check ATLWeakGames.ConcreteMetadata.record_refines
#print axioms ATLWeakGames.ConcreteMetadata.record_refines

#check ATLWeakGames.ConcreteMetadata.record_spec
#print axioms ATLWeakGames.ConcreteMetadata.record_spec

#check ATLWeakGames.ConcreteMetadata.assembleTimed_cost
#print axioms ATLWeakGames.ConcreteMetadata.assembleTimed_cost

#check ATLWeakGames.ConcreteMetadata.read_spec
#print axioms ATLWeakGames.ConcreteMetadata.read_spec

#check ATLWeakGames.ConcreteMetadata.read_erased
#print axioms ATLWeakGames.ConcreteMetadata.read_erased

#check ATLWeakGames.ConcreteMetadata.queryTimed_value
#print axioms ATLWeakGames.ConcreteMetadata.queryTimed_value

#check ATLWeakGames.ConcreteMetadata.queryTimed_cost
#print axioms ATLWeakGames.ConcreteMetadata.queryTimed_cost

#check ATLWeakGames.ConcreteMetadata.read_owner
#print axioms ATLWeakGames.ConcreteMetadata.read_owner

#check ATLWeakGames.ConcreteMetadata.read_priority_bound
#print axioms ATLWeakGames.ConcreteMetadata.read_priority_bound

#check ATLWeakGames.ConcreteMetadata.prepareTimed_graph
#print axioms ATLWeakGames.ConcreteMetadata.prepareTimed_graph

#check ATLWeakGames.ConcreteMetadata.prepareTimed_metadata_size
#print axioms ATLWeakGames.ConcreteMetadata.prepareTimed_metadata_size

#check ATLWeakGames.ConcreteMetadata.prepareTimed_nondecreasing
#print axioms ATLWeakGames.ConcreteMetadata.prepareTimed_nondecreasing

#check ATLWeakGames.ConcreteMetadata.prepareTimed_cost
#print axioms ATLWeakGames.ConcreteMetadata.prepareTimed_cost

#check ATLWeakGames.ConcreteMetadata.compiled_prepareTimed_additional
#print axioms ATLWeakGames.ConcreteMetadata.compiled_prepareTimed_additional

#check ATLWeakGames.ConcreteMetadata.compiled_prepareTimed_bound
#print axioms ATLWeakGames.ConcreteMetadata.compiled_prepareTimed_bound

/-! ## Solver data and the initial decision -/

#check ATLWeakGames.ConcreteCapped.compiled_rank_bound
#print axioms ATLWeakGames.ConcreteCapped.compiled_rank_bound

#check ATLWeakGames.ConcreteCapped.prepareTimed_values
#print axioms ATLWeakGames.ConcreteCapped.prepareTimed_values

#check ATLWeakGames.ConcreteCapped.prepareTimed_graph
#print axioms ATLWeakGames.ConcreteCapped.prepareTimed_graph

#check ATLWeakGames.ConcreteCapped.prepareTimed_cap
#print axioms ATLWeakGames.ConcreteCapped.prepareTimed_cap

#check ATLWeakGames.ConcreteCapped.prepareTimed_cost
#print axioms ATLWeakGames.ConcreteCapped.prepareTimed_cost

#check ATLWeakGames.ConcreteCapped.compiled_cap_bound
#print axioms ATLWeakGames.ConcreteCapped.compiled_cap_bound

#check ATLWeakGames.ConcreteCapped.compiled_vertexCount_bound
#print axioms ATLWeakGames.ConcreteCapped.compiled_vertexCount_bound

#check ATLWeakGames.ConcreteCapped.compiled_prepareTimed_bound
#print axioms ATLWeakGames.ConcreteCapped.compiled_prepareTimed_bound

#check ATLWeakGames.ConcreteSolverData.rows_bounded
#print axioms ATLWeakGames.ConcreteSolverData.rows_bounded

#check ATLWeakGames.ConcreteSolverData.predecessor_iff
#print axioms ATLWeakGames.ConcreteSolverData.predecessor_iff

#check ATLWeakGames.ConcreteSolverData.degree_pos
#print axioms ATLWeakGames.ConcreteSolverData.degree_pos

#check ATLWeakGames.ConcreteSolverData.prepareTimed_game
#print axioms ATLWeakGames.ConcreteSolverData.prepareTimed_game

#check ATLWeakGames.ConcreteSolverData.constructed_mass
#print axioms ATLWeakGames.ConcreteSolverData.constructed_mass

#check ATLWeakGames.ConcreteSolverData.prepared_pred_mass
#print axioms ATLWeakGames.ConcreteSolverData.prepared_pred_mass

#check ATLWeakGames.ConcreteSolverData.prepareTimed_cost
#print axioms ATLWeakGames.ConcreteSolverData.prepareTimed_cost

#check ATLWeakGames.ConcreteSolverData.compiled_prepareTimed_additional
#print axioms ATLWeakGames.ConcreteSolverData.compiled_prepareTimed_additional

#check ATLWeakGames.ConcreteSolverData.compiled_prepareTimed_bound
#print axioms ATLWeakGames.ConcreteSolverData.compiled_prepareTimed_bound

#check ATLWeakGames.ConcreteDecision.scheduleTimed_refines
#print axioms ATLWeakGames.ConcreteDecision.scheduleTimed_refines

#check ATLWeakGames.ConcreteDecision.labelledTimed_refines
#print axioms ATLWeakGames.ConcreteDecision.labelledTimed_refines

#check ATLWeakGames.ConcreteDecision.labelledTimed_all_assigned
#print axioms ATLWeakGames.ConcreteDecision.labelledTimed_all_assigned

#check ATLWeakGames.ConcreteDecision.label_true_iff_wins
#print axioms ATLWeakGames.ConcreteDecision.label_true_iff_wins

#check ATLWeakGames.ConcreteDecision.label_false_iff_wins
#print axioms ATLWeakGames.ConcreteDecision.label_false_iff_wins

#check ATLWeakGames.ConcreteDecision.initial_refines
#print axioms ATLWeakGames.ConcreteDecision.initial_refines

#check ATLWeakGames.ConcreteDecision.runTimed_refines
#print axioms ATLWeakGames.ConcreteDecision.runTimed_refines

#check ATLWeakGames.ConcreteDecision.compiled_runTimed_true_iff_models
#print axioms ATLWeakGames.ConcreteDecision.compiled_runTimed_true_iff_models

#check ATLWeakGames.ConcreteDecision.compiled_runTimed_false_iff_not_models
#print axioms ATLWeakGames.ConcreteDecision.compiled_runTimed_false_iff_not_models

#check ATLWeakGames.ConcreteDecision.runTimed_cost
#print axioms ATLWeakGames.ConcreteDecision.runTimed_cost

#check ATLWeakGames.ConcreteDecision.compiled_runTimed_bound
#print axioms ATLWeakGames.ConcreteDecision.compiled_runTimed_bound

#check ATLWeakGames.ConcreteDecision.prepared_true_iff_models
#print axioms ATLWeakGames.ConcreteDecision.prepared_true_iff_models

#check ATLWeakGames.ConcreteDecision.prepared_bound
#print axioms ATLWeakGames.ConcreteDecision.prepared_bound

/-! ## Correctness and cost of the full procedure -/

#check ATLWeakGames.ConcreteInputPrices.unit_labelCoefficient
#print axioms ATLWeakGames.ConcreteInputPrices.unit_labelCoefficient

#check ATLWeakGames.ConcreteInputPrices.unit_preparedConstant
#print axioms ATLWeakGames.ConcreteInputPrices.unit_preparedConstant

#check ATLWeakGames.ConcreteInputPrices.unit_preparedCoefficient
#print axioms ATLWeakGames.ConcreteInputPrices.unit_preparedCoefficient

#check ATLWeakGames.ConcreteInputPrices.unit_constant
#print axioms ATLWeakGames.ConcreteInputPrices.unit_constant

#check ATLWeakGames.ConcreteInputPrices.unit_coefficient
#print axioms ATLWeakGames.ConcreteInputPrices.unit_coefficient

#check ATLWeakGames.ConcreteInputDecision.prepared_true_iff_models
#print axioms ATLWeakGames.ConcreteInputDecision.prepared_true_iff_models

#check ATLWeakGames.ConcreteInputDecision.prepared_bound
#print axioms ATLWeakGames.ConcreteInputDecision.prepared_bound

#check ATLWeakGames.ConcreteInputDecision.runTimed_value
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_value

#check ATLWeakGames.ConcreteInputDecision.runTimed_cost
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_cost

#check ATLWeakGames.ConcreteInputDecision.runTimed_true_iff_models
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_true_iff_models

#check ATLWeakGames.ConcreteInputDecision.runTimed_false_iff_not_models
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_false_iff_not_models

#check ATLWeakGames.ConcreteInputDecision.runTimed_cost_separated
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_cost_separated

#check ATLWeakGames.ConcreteInputDecision.runTimed_linear
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_linear

#check ATLWeakGames.ConcreteInputDecision.volume_eq_input_mass
#print axioms ATLWeakGames.ConcreteInputDecision.volume_eq_input_mass

#check ATLWeakGames.ConcreteInputDecision.runTimed_input_linear
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_input_linear

#check ATLWeakGames.ConcreteInputDecision.runTimed_uniform
#print axioms ATLWeakGames.ConcreteInputDecision.runTimed_uniform

#check ATLWeakGames.ConcreteInputDecision.correct_cost
#print axioms ATLWeakGames.ConcreteInputDecision.correct_cost

#check ATLWeakGames.ConcreteInputDecision.unit_correct_cost
#print axioms ATLWeakGames.ConcreteInputDecision.unit_correct_cost
