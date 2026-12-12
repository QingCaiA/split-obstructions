import SplitNine
set_option pp.proofs false

-- Base.lean
#print SplitNine.Circuit
#print SplitNine.HasCycle
#print SplitNine.Valid
#print SplitNine.Split
#print SplitNine.DegTwo
#print SplitNine.V
#print SplitNine.Adj
#print SplitNine.A
#print SplitNine.B
#print SplitNine.C
#print SplitNine.Iso
#print SplitNine.Matches

-- Checks.lean
#print SplitNine.edge
#print SplitNine.grow
#print SplitNine.digit
#print SplitNine.subMask
#print SplitNine.peel
#print SplitNine.positive
#print SplitNine.pairs
#print SplitNine.relabel
#print SplitNine.terminal
#print SplitNine.fan
#print SplitNine.aligned
#check SplitNine.aligned_sound
#print axioms SplitNine.aligned_sound
#print SplitNine.link
#print SplitNine.layer
#print SplitNine.Ready
#check SplitNine.combine
#print axioms SplitNine.combine

-- Data.lean
#check SplitNine.Data.T2
#print axioms SplitNine.Data.T2
#check SplitNine.Data.T3
#print axioms SplitNine.Data.T3
#check SplitNine.Data.T4
#print axioms SplitNine.Data.T4
#check SplitNine.Data.T5
#print axioms SplitNine.Data.T5
#check SplitNine.Data.T6
#print axioms SplitNine.Data.T6
#check SplitNine.Data.good_batch0
#print axioms SplitNine.Data.good_batch0
#check SplitNine.Data.good_batch1
#print axioms SplitNine.Data.good_batch1
#check SplitNine.Data.good_batch2
#print axioms SplitNine.Data.good_batch2
#check SplitNine.Data.good_batch3
#print axioms SplitNine.Data.good_batch3
#check SplitNine.Data.good_batch4
#print axioms SplitNine.Data.good_batch4
#check SplitNine.Data.good_batch5
#print axioms SplitNine.Data.good_batch5
#check SplitNine.Data.good_batch6
#print axioms SplitNine.Data.good_batch6
#check SplitNine.Data.good_batch7
#print axioms SplitNine.Data.good_batch7
#check SplitNine.Data.good_batch8
#print axioms SplitNine.Data.good_batch8
#check SplitNine.Data.good_batch9
#print axioms SplitNine.Data.good_batch9
#check SplitNine.Data.good_batch10
#print axioms SplitNine.Data.good_batch10
#check SplitNine.Data.good_batch11
#print axioms SplitNine.Data.good_batch11
#check SplitNine.Data.good_batch12
#print axioms SplitNine.Data.good_batch12
#check SplitNine.Data.good_batch13
#print axioms SplitNine.Data.good_batch13
#check SplitNine.Data.good_batch14
#print axioms SplitNine.Data.good_batch14
#check SplitNine.Data.good_batch15
#print axioms SplitNine.Data.good_batch15
#check SplitNine.Data.good_batch16
#print axioms SplitNine.Data.good_batch16
#check SplitNine.Data.good_batch17
#print axioms SplitNine.Data.good_batch17
#check SplitNine.Data.good_batch18
#print axioms SplitNine.Data.good_batch18
#check SplitNine.Data.good_batch19
#print axioms SplitNine.Data.good_batch19
#check SplitNine.Data.good_batch20
#print axioms SplitNine.Data.good_batch20
#check SplitNine.Data.good_batch21
#print axioms SplitNine.Data.good_batch21
#check SplitNine.Data.good_batch22
#print axioms SplitNine.Data.good_batch22
#check SplitNine.Data.good_batch23
#print axioms SplitNine.Data.good_batch23
#check SplitNine.Data.good_batch24
#print axioms SplitNine.Data.good_batch24
#check SplitNine.Data.good_batch25
#print axioms SplitNine.Data.good_batch25
#check SplitNine.Data.good_batch26
#print axioms SplitNine.Data.good_batch26
#check SplitNine.Data.good_batch27
#print axioms SplitNine.Data.good_batch27
#check SplitNine.Data.good_batch28
#print axioms SplitNine.Data.good_batch28
#check SplitNine.Data.good_batch29
#print axioms SplitNine.Data.good_batch29
#check SplitNine.Data.good_batch30
#print axioms SplitNine.Data.good_batch30
#check SplitNine.Data.good_batch31
#print axioms SplitNine.Data.good_batch31
#check SplitNine.Data.complete
#print axioms SplitNine.Data.complete
#check SplitNine.Data.T7
#print axioms SplitNine.Data.T7

-- Peeling.lean
#print SplitNine.Mutual
#check SplitNine.cycle_neighbors
#print axioms SplitNine.cycle_neighbors
#check SplitNine.positive_sound
#print axioms SplitNine.positive_sound

-- Negative.lean
#print SplitNine.LongCycles
#print SplitNine.TruncatedAt
#print SplitNine.Truncated
#check SplitNine.split_truncated
#print axioms SplitNine.split_truncated
#check SplitNine.truncated_mono
#print axioms SplitNine.truncated_mono
#check SplitNine.truncated_right_small
#print axioms SplitNine.truncated_right_small
#check SplitNine.truncated_pull
#print axioms SplitNine.truncated_pull
#check SplitNine.matches_truncated
#print axioms SplitNine.matches_truncated
#check SplitNine.spectrumA
#print axioms SplitNine.spectrumA
#check SplitNine.spectrumB
#print axioms SplitNine.spectrumB
#check SplitNine.spectrumC
#print axioms SplitNine.spectrumC
#check SplitNine.badA
#print axioms SplitNine.badA
#check SplitNine.badB
#print axioms SplitNine.badB
#check SplitNine.badC
#print axioms SplitNine.badC

-- Cover.lean
#check SplitNine.cycle_length
#print axioms SplitNine.cycle_length
#check SplitNine.bounded_split
#print axioms SplitNine.bounded_split
#check SplitNine.split_pull
#print axioms SplitNine.split_pull
#print SplitNine.Fits
#check SplitNine.Fits.reindex
#print axioms SplitNine.Fits.reindex
#check SplitNine.pair_mem
#print axioms SplitNine.pair_mem
#check SplitNine.extend_fits
#print axioms SplitNine.extend_fits
#check SplitNine.link_sound
#print axioms SplitNine.link_sound
#print SplitNine.Covers
#check SplitNine.start
#print axioms SplitNine.start
#check SplitNine.advance
#print axioms SplitNine.advance
#check SplitNine.advance_layer
#print axioms SplitNine.advance_layer
#check SplitNine.terminal_sound
#print axioms SplitNine.terminal_sound
#check SplitNine.finish
#print axioms SplitNine.finish

-- Structure.lean
#check SplitNine.symA
#print axioms SplitNine.symA
#check SplitNine.symB
#print axioms SplitNine.symB
#check SplitNine.symC
#print axioms SplitNine.symC
#check SplitNine.loopA
#print axioms SplitNine.loopA
#check SplitNine.loopB
#print axioms SplitNine.loopB
#check SplitNine.loopC
#print axioms SplitNine.loopC
#check SplitNine.deg_of_earlier
#print axioms SplitNine.deg_of_earlier
#check SplitNine.degA
#print axioms SplitNine.degA
#check SplitNine.degB
#print axioms SplitNine.degB
#check SplitNine.degC
#print axioms SplitNine.degC
#print SplitNine.edgeCount
#check SplitNine.edgesA
#print axioms SplitNine.edgesA
#check SplitNine.edgesB
#print axioms SplitNine.edgesB
#check SplitNine.edgesC
#print axioms SplitNine.edgesC
#check SplitNine.matches_edges
#print axioms SplitNine.matches_edges
#print SplitNine.degreeFive
#check SplitNine.iso_degreeFive
#print axioms SplitNine.iso_degreeFive
#check SplitNine.degreeFive_ABC
#print axioms SplitNine.degreeFive_ABC
#check SplitNine.nonisoAB
#print axioms SplitNine.nonisoAB
#check SplitNine.nonisoAC
#print axioms SplitNine.nonisoAC
#check SplitNine.nonisoBC
#print axioms SplitNine.nonisoBC
#print SplitNine.parentsA
#print SplitNine.nineParents
#print SplitNine.Nine
#print SplitNine.parentsC
#check SplitNine.A_iff_parents
#print axioms SplitNine.A_iff_parents
#check SplitNine.B_iff_nine
#print axioms SplitNine.B_iff_nine
#check SplitNine.C_iff_parents
#print axioms SplitNine.C_iff_parents
#print SplitNine.TwoTreeOrder
#print SplitNine.TwoTree
#check SplitNine.orderB
#print axioms SplitNine.orderB
#check SplitNine.matchesB_twoTree
#print axioms SplitNine.matchesB_twoTree
#check SplitNine.square_excludes_twoTree
#print axioms SplitNine.square_excludes_twoTree
#check SplitNine.matches_square
#print axioms SplitNine.matches_square
#check SplitNine.matchesA_not_twoTree
#print axioms SplitNine.matchesA_not_twoTree
#check SplitNine.matchesC_not_twoTree
#print axioms SplitNine.matchesC_not_twoTree
#check SplitNine.twoTree_iff_B
#print axioms SplitNine.twoTree_iff_B
#check SplitNine.same_carrier_iso
#print axioms SplitNine.same_carrier_iso
#check SplitNine.unique_match
#print axioms SplitNine.unique_match
#check SplitNine.fifteen_edges
#print axioms SplitNine.fifteen_edges

-- Deletion.lean
#print SplitNine.Drop
#print SplitNine.Critical
#print SplitNine.checkDrops
#check SplitNine.checkDrops_sound
#print axioms SplitNine.checkDrops_sound
#check SplitNine.criticalA
#print axioms SplitNine.criticalA
#check SplitNine.criticalB
#print axioms SplitNine.criticalB
#check SplitNine.criticalC
#print axioms SplitNine.criticalC
#check SplitNine.rigid
#print axioms SplitNine.rigid
#check SplitNine.critical_match
#print axioms SplitNine.critical_match
#check SplitNine.matches_critical
#print axioms SplitNine.matches_critical
#check SplitNine.strict_subgraph
#print axioms SplitNine.strict_subgraph

-- Results.lean
#check SplitNine.matches_size
#print axioms SplitNine.matches_size
#check SplitNine.matched_bad
#print axioms SplitNine.matched_bad
#check SplitNine.covered
#print axioms SplitNine.covered
#check SplitNine.classification
#print axioms SplitNine.classification
#check SplitNine.through_eight
#print axioms SplitNine.through_eight
#check SplitNine.sharp_order
#print axioms SplitNine.sharp_order
#check SplitNine.nine_structure
#print axioms SplitNine.nine_structure
#check SplitNine.truncated_classification
#print axioms SplitNine.truncated_classification
#check SplitNine.short_cycles_suffice
#print axioms SplitNine.short_cycles_suffice
#check SplitNine.attained
#print axioms SplitNine.attained

-- Rings.lean
#print SplitNine.Rings.Vertex
#print SplitNine.Rings.x
#print SplitNine.Rings.p
#print SplitNine.Rings.r
#print SplitNine.Rings.nxt
#print SplitNine.Rings.prv
#check SplitNine.Rings.prv_nxt
#print axioms SplitNine.Rings.prv_nxt
#check SplitNine.Rings.nxt_prv
#print axioms SplitNine.Rings.nxt_prv
#check SplitNine.Rings.nxt_ne
#print axioms SplitNine.Rings.nxt_ne
#check SplitNine.Rings.prv_ne
#print axioms SplitNine.Rings.prv_ne
#check SplitNine.Rings.prv_ne_nxt
#print axioms SplitNine.Rings.prv_ne_nxt
#check SplitNine.Rings.nxt_nxt_ne
#print axioms SplitNine.Rings.nxt_nxt_ne
#print SplitNine.Rings.E
#check SplitNine.Rings.at_x
#print axioms SplitNine.Rings.at_x
#check SplitNine.Rings.at_p
#print axioms SplitNine.Rings.at_p
#check SplitNine.Rings.at_r
#print axioms SplitNine.Rings.at_r
#check SplitNine.Rings.parts
#print axioms SplitNine.Rings.parts
#check SplitNine.Rings.symmetric
#print axioms SplitNine.Rings.symmetric
#check SplitNine.Rings.loopless
#print axioms SplitNine.Rings.loopless
#check SplitNine.Rings.size
#print axioms SplitNine.Rings.size
#check SplitNine.Rings.degeneracy
#print axioms SplitNine.Rings.degeneracy
#check SplitNine.Rings.orbit
#print axioms SplitNine.Rings.orbit
#check SplitNine.Rings.centre_circuit
#print axioms SplitNine.Rings.centre_circuit
#check SplitNine.Rings.centre_cycle
#print axioms SplitNine.Rings.centre_cycle
#check SplitNine.Rings.force_next_of_triangles
#print axioms SplitNine.Rings.force_next_of_triangles
#check SplitNine.Rings.force_next
#print axioms SplitNine.Rings.force_next
#check SplitNine.Rings.obstruction
#print axioms SplitNine.Rings.obstruction
#check SplitNine.Rings.forest
#print axioms SplitNine.Rings.forest
#check SplitNine.Rings.edge_minimal
#print axioms SplitNine.Rings.edge_minimal
#check SplitNine.Rings.exact_degeneracy
#print axioms SplitNine.Rings.exact_degeneracy
#check SplitNine.Rings.three_matches_B
#print axioms SplitNine.Rings.three_matches_B
#check SplitNine.Rings.unbounded
#print axioms SplitNine.Rings.unbounded

-- RingSpectrum.lean
#check SplitNine.Rings.through_centres
#print axioms SplitNine.Rings.through_centres
#check SplitNine.Rings.long_of_separated
#print axioms SplitNine.Rings.long_of_separated
#check SplitNine.Rings.spectrum
#print axioms SplitNine.Rings.spectrum
#check SplitNine.Rings.no_uniform_cutoff
#print axioms SplitNine.Rings.no_uniform_cutoff

-- Forbidden.lean
#check SplitNine.Rings.proper
#print axioms SplitNine.Rings.proper
#print SplitNine.Pattern
#print SplitNine.Occurs
#print SplitNine.Characterizes
#check SplitNine.no_finite_list
#print axioms SplitNine.no_finite_list

-- SplitNine.lean
