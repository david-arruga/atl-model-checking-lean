import Path2.Sequences
import Path2.Colouring
import Path2.CompilerRank
import Path2.CompilerColouring
import Path2.ProgramRank
import Path2.OriginArena
import Path2.OriginGame
import Path2.OriginWeakGame
import Path2.SharedIndexedGame
import Path2.WeakAcceptance
import Path2.OriginEnumeration
import Path2.OriginSize
import Path2.IndexedProgram
import Path2.IndexedSupports
import Path2.PreparedOrigin
import Path2.OriginOccurrenceIndex
import Path2.LocalUnique
import Path2.OriginCanonical
import Path2.CanonicalConstruction
import Path2.CanonicalIndex
import Path2.PositionDirectory
import Path2.OriginStateDirectory
import Path2.ParentOffsets
import Path2.OriginParentOffsets
import Path2.OriginEdgeMass
import Path2.OriginEdgeTargets
import Path2.OriginIndexedEdges
import Path2.IndexedAdjacency
import Path2.OriginAdjacency
import Path2.IndexedRank
import Path2.OriginMetadata
import Path2.RankCap
import Path2.CappedOrigin
import Path2.GameTransport
import Path2.ConstructedWeakGame
import Path2.IndexedRowMass
import Path2.IndexedSolverData
import Path2.OriginSolverData
import Path2.WorkQueue
import Path2.RemainingCounters
import Path2.CounterPropagation
import Path2.PredecessorMass
import Path2.OriginPropagation
import Path2.PropagationMembership
import Path2.AttractorClosure
import Path2.SeededPropagation
import Path2.OriginAttractor
import Path2.AttractorRanks
import Path2.AttractorStrategies
import Path2.OriginAttractorStrategies
import Path2.RelativeAttractor
import Path2.RelativePropagation
import Path2.PropagationAmortized
import Path2.PersistentAttractor
import Path2.OriginPersistentAttractor
import Path2.PriorityBuckets
import Path2.PrioritySchedule
import Path2.ScheduledPropagation
import Path2.OriginPrioritySchedule
import Path2.PhaseLabels
import Path2.LabelledPropagation
import Path2.LabelledAttractor
import Path2.OriginLabelledSchedule
import Path2.PhaseRegionSafety
import Path2.LabelledRegionSafety
import Path2.OriginRegionSafety
import Path2.RelativeAttractorRanks
import Path2.RelativeProgress
import Path2.PhaseWinning
import Path2.LabelledWinning
import Path2.OriginWinning
import Path2.OriginDecision
import Path2.OriginPipeline
import Path2.InputCompiler
import Path2.InputDecision
import Path2.DenseInputTable
import Path2.LabelInputDecision
import Path2.MixedRadix
import Path2.JointProfile
import Path2.TransitionRow
import Path2.TransitionDirectory
import Path2.TransitionDirectoryCGS
import Path2.MixedRadixEnumeration
import Path2.CoalitionProfile
import Path2.CoalitionEnumeration
import Path2.CoalitionIndex
import Path2.CoalitionCache
import Path2.CoalitionDirectory
import Path2.CoalitionDirectoryCGS
import Path2.ProfileAdapters
import Path2.MaskAdapters
import Path2.CoalitionAdapters
import Path2.CoalitionTransition
import Path2.CoalitionListViews
import Path2.CoalitionViewCache
import Path2.CoalitionViewDirectory
import Path2.MaskInput
import Path2.ConcreteModel
import Path2.ConcreteChoices
import Path2.ConcreteResponses
import Path2.PayloadMap
import Path2.MaskProgram
import Path2.MaskEmission
import Path2.MaskAtom
import Path2.ListSupports
import Path2.MaskSupports
import Path2.CountedUnique
import Path2.MaskCanonical
import Path2.ConcreteCanonical
import Path2.ConcreteVertices

import Path2.ConcreteDirectories

import Path2.ConcreteEdgeTargets

import Path2.ConcreteEdges

import Path2.ConcreteAdjacency

import Path2.ConcreteMetadata

import Path2.ConcreteCapped

import Path2.ConcreteSolverData

import Path2.ConcreteDecision

import Path2.ConcreteInputPrices

import Path2.ConcreteInputDecision

/-!
# ATL model checking via weak games

This module imports the compilation, game construction, solver and cost results. The finite
decision procedure is defined in `Path2.ConcreteInputDecision`.
-/
