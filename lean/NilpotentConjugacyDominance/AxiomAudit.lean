module

public import NilpotentConjugacyDominance.Basic
public import NilpotentConjugacyDominance.Characterization
public import NilpotentConjugacyDominance.Counterexample144
public import NilpotentConjugacyDominance.Hierarchy
public import NilpotentConjugacyDominance.Cyclicizer
public import NilpotentConjugacyDominance.Products
public import NilpotentConjugacyDominance.SolvableHierarchy

/-!
# Kernel Foundational Dependency Audit (`#guard_msgs in #print axioms`)

This module verifies at compile time that all `84` formalized theorems, propositions, lemmas, and
corollaries corresponding to the numbered mathematical claims in `main.tex` depend **only** on
Lean 4's standard foundational principles (`{propext, Classical.choice, Quot.sound}`), with zero
unproved obligations, zero custom postulates, and zero unverified boolean reflection steps.
-/

namespace NilpotentConjugacyDominance.AxiomAudit

open NilpotentConjugacyDominance

-- ============================================================================
-- Section 2: Preliminaries, Baseline Dominance, and the Hypercentre (15 items)
-- ============================================================================

/--
info: 'NilpotentConjugacyDominance.commute_iff_isMulCommutative_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commute_iff_isMulCommutative_closure

/--
info: 'NilpotentConjugacyDominance.cyccGraph_le_cccGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_le_cccGraph

/--
info: 'NilpotentConjugacyDominance.cccGraph_le_nccGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cccGraph_le_nccGraph

/--
info: 'NilpotentConjugacyDominance.one_mem_dominantVertices_cyccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_mem_dominantVertices_cyccGraph

/--
info: 'NilpotentConjugacyDominance.cyccGraph_adj_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_adj_mk_iff

/--
info: 'NilpotentConjugacyDominance.cccGraph_adj_mk_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cccGraph_adj_mk_iff

/--
info: 'NilpotentConjugacyDominance.nccGraph_adj_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nccGraph_adj_mk_iff

/--
info: 'NilpotentConjugacyDominance.mem_dominantVertices_nccGraph_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_dominantVertices_nccGraph_iff

/--
info: 'NilpotentConjugacyDominance.jordan_union_conjugates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms jordan_union_conjugates

/--
info: 'NilpotentConjugacyDominance.dominantVertices_cccGraph_eq_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dominantVertices_cccGraph_eq_center

/--
info: 'NilpotentConjugacyDominance.cccGraph_complete_iff_isMulCommutative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cccGraph_complete_iff_isMulCommutative

/--
info: 'NilpotentConjugacyDominance.hypercentre_subset_baerNilRadical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hypercentre_subset_baerNilRadical

/--
info: 'NilpotentConjugacyDominance.baerNilRadical_image_subset_dominantVertices_nccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms baerNilRadical_image_subset_dominantVertices_nccGraph

/--
info: 'NilpotentConjugacyDominance.hypercentre_image_subset_dominantVertices_nccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hypercentre_image_subset_dominantVertices_nccGraph

/--
info: 'NilpotentConjugacyDominance.hypercentre_eq_bot_iff_center_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hypercentre_eq_bot_iff_center_eq_bot

-- ============================================================================
-- Section 2B: Cyclicizer & Exact Dominance/Completeness of CyCC(G) (12 items)
-- ============================================================================

/--
info: 'NilpotentConjugacyDominance.cyclicizer_subset_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyclicizer_subset_center

/--
info: 'NilpotentConjugacyDominance.mul_mem_cyclicizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_mem_cyclicizer

/--
info: 'NilpotentConjugacyDominance.cyclicizerSubgroup_le_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyclicizerSubgroup_le_center

/--
info: 'NilpotentConjugacyDominance.dominantVertices_cyccGraph_eq_cyclicizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dominantVertices_cyccGraph_eq_cyclicizer

/--
info: 'NilpotentConjugacyDominance.card_dominantVertices_cyccGraph_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dominantVertices_cyccGraph_eq

/--
info: 'NilpotentConjugacyDominance.cyccGraph_complete_iff_isCyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_complete_iff_isCyclic

/--
info: 'NilpotentConjugacyDominance.card_Q8Group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_Q8Group

/--
info: 'NilpotentConjugacyDominance.card_dominantVertices_cyccGraph_Q8Group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dominantVertices_cyccGraph_Q8Group

/--
info: 'NilpotentConjugacyDominance.card_dominantVertices_cccGraph_Q8Group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dominantVertices_cccGraph_Q8Group

/--
info: 'NilpotentConjugacyDominance.card_D8Group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_D8Group

/--
info: 'NilpotentConjugacyDominance.card_dominantVertices_cyccGraph_D8Group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dominantVertices_cyccGraph_D8Group

/--
info: 'NilpotentConjugacyDominance.card_dominantVertices_cccGraph_D8Group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dominantVertices_cccGraph_D8Group

-- ============================================================================
-- Section 3: Complete Characterization of DV(NCC(G)) — Main Theorem 1 (9 items)
-- ============================================================================

/--
info: 'NilpotentConjugacyDominance.coprime_primary_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coprime_primary_split

/--
info: 'NilpotentConjugacyDominance.prod_primaryPart_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prod_primaryPart_eq_self

/--
info: 'NilpotentConjugacyDominance.mem_dominantVertices_nccGraph_prime_pow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_dominantVertices_nccGraph_prime_pow_iff

/--
info: 'NilpotentConjugacyDominance.dominantVertices_nccGraph_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dominantVertices_nccGraph_zpow

/--
info: 'NilpotentConjugacyDominance.dominantVertices_nccGraph_primaryPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dominantVertices_nccGraph_primaryPart

/--
info: 'NilpotentConjugacyDominance.abelian_sylow_prime_pow_dominant_mem_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abelian_sylow_prime_pow_dominant_mem_center

/--
info: 'NilpotentConjugacyDominance.mem_dominantVertices_nccGraph_general_primary_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_dominantVertices_nccGraph_general_primary_iff

/--
info: 'NilpotentConjugacyDominance.dominantVertices_nccGraph_eq_center_of_cccGraph_eq_nccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dominantVertices_nccGraph_eq_center_of_cccGraph_eq_nccGraph

/--
info: 'NilpotentConjugacyDominance.dominantVertices_nccGraph_eq_center_of_all_sylow_abelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dominantVertices_nccGraph_eq_center_of_all_sylow_abelian

-- ============================================================================
-- Section 4: The 144-Element Counterexample G_144 & Minimality — Main Theorem 2 (13 items)
-- ============================================================================

/--
info: 'NilpotentConjugacyDominance.card_SD16Subgroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_SD16Subgroup

/--
info: 'NilpotentConjugacyDominance.card_G144' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_G144

/--
info: 'NilpotentConjugacyDominance.orderOf_reflS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms orderOf_reflS

/--
info: 'NilpotentConjugacyDominance.center_G144_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms center_G144_eq_bot

/--
info: 'NilpotentConjugacyDominance.hypercentre_G144_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hypercentre_G144_eq_bot

/--
info: 'NilpotentConjugacyDominance.baerNilRadical_G144_eq_singleton_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms baerNilRadical_G144_eq_singleton_one

/--
info: 'NilpotentConjugacyDominance.reflS_mem_dominantVertices_nccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflS_mem_dominantVertices_nccGraph

/--
info: 'NilpotentConjugacyDominance.dominantVertices_nccGraph_G144_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dominantVertices_nccGraph_G144_eq

/--
info: 'NilpotentConjugacyDominance.hypercentre_classes_ne_dominantVertices_nccGraph_G144' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hypercentre_classes_ne_dominantVertices_nccGraph_G144

/--
info: 'NilpotentConjugacyDominance.baerNilRadical_classes_ne_dominantVertices_nccGraph_G144' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms baerNilRadical_classes_ne_dominantVertices_nccGraph_G144

/--
info: 'NilpotentConjugacyDominance.card_dominantVertices_nccGraph_G144' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dominantVertices_nccGraph_G144

/--
info: 'NilpotentConjugacyDominance.no_nontrivial_dominant_of_le_sd16_card_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_nontrivial_dominant_of_le_sd16_card_eight

/--
info: 'NilpotentConjugacyDominance.affine_orbit_stabilizer_minimality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms affine_orbit_stabilizer_minimality

-- ============================================================================
-- Section 4B: Quotients, Direct Products, & Unbounded Zero-Hypercentre Dominance (10 items)
-- ============================================================================

/--
info: 'NilpotentConjugacyDominance.surjective_mem_dominantVertices_cyccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_mem_dominantVertices_cyccGraph

/--
info: 'NilpotentConjugacyDominance.surjective_mem_dominantVertices_cccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_mem_dominantVertices_cccGraph

/--
info: 'NilpotentConjugacyDominance.surjective_mem_dominantVertices_nccGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_mem_dominantVertices_nccGraph

/--
info: 'NilpotentConjugacyDominance.mem_dominantVertices_nccGraph_prod_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_dominantVertices_nccGraph_prod_iff

/--
info: 'NilpotentConjugacyDominance.card_dominantVertices_nccGraph_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_dominantVertices_nccGraph_prod

/--
info: 'NilpotentConjugacyDominance.center_prod_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms center_prod_eq_bot

/--
info: 'NilpotentConjugacyDominance.hypercentre_prod_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hypercentre_prod_eq_bot

/--
info: 'NilpotentConjugacyDominance.baerNilRadical_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms baerNilRadical_prod_eq

/--
info: 'NilpotentConjugacyDominance.mem_dominantVertices_nccGraph_pi_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_dominantVertices_nccGraph_pi_iff

/--
info: 'NilpotentConjugacyDominance.iterated_G144_unbounded_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterated_G144_unbounded_dominance

-- ============================================================================
-- Section 5: Full 4-Graph Hierarchy Equalities, Separations, & CFSG-Free Solvable Collapse (25 items)
-- ============================================================================

/--
info: 'NilpotentConjugacyDominance.nccGraph_le_sccGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nccGraph_le_sccGraph

/--
info: 'NilpotentConjugacyDominance.sccGraph_adj_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sccGraph_adj_mk_iff

/--
info: 'NilpotentConjugacyDominance.cyccGraph_eq_cccGraph_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_eq_cccGraph_iff

/--
info: 'NilpotentConjugacyDominance.cccGraph_eq_nccGraph_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cccGraph_eq_nccGraph_iff

/--
info: 'NilpotentConjugacyDominance.nccGraph_eq_sccGraph_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nccGraph_eq_sccGraph_iff

/--
info: 'NilpotentConjugacyDominance.forall_isNilpotent_closure_iff_commute_iff_all_sylow_abelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forall_isNilpotent_closure_iff_commute_iff_all_sylow_abelian

/--
info: 'NilpotentConjugacyDominance.cccGraph_eq_nccGraph_of_all_sylow_abelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cccGraph_eq_nccGraph_of_all_sylow_abelian

/--
info: 'NilpotentConjugacyDominance.card_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_A4

/--
info: 'NilpotentConjugacyDominance.hasElementaryAbelianSq_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasElementaryAbelianSq_A4

/--
info: 'NilpotentConjugacyDominance.cyccGraph_A4_eq_cccGraph_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_A4_eq_cccGraph_A4

/--
info: 'NilpotentConjugacyDominance.cyccGraph_A4_eq_nccGraph_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_A4_eq_nccGraph_A4

/--
info: 'NilpotentConjugacyDominance.min_order_cyccGraph_eq_cccGraph_with_elem_abelian_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms min_order_cyccGraph_eq_cccGraph_with_elem_abelian_sq

/--
info: 'NilpotentConjugacyDominance.card_SL2F3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_SL2F3

/--
info: 'NilpotentConjugacyDominance.exists_nonabelian_sylow_SL2F3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonabelian_sylow_SL2F3

/--
info: 'NilpotentConjugacyDominance.cccGraph_SL2F3_eq_nccGraph_SL2F3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cccGraph_SL2F3_eq_nccGraph_SL2F3

/--
info: 'NilpotentConjugacyDominance.cyccGraph_SL2F3_eq_nccGraph_SL2F3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_SL2F3_eq_nccGraph_SL2F3

/--
info: 'NilpotentConjugacyDominance.min_order_cccGraph_eq_nccGraph_with_nonabelian_sylow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms min_order_cccGraph_eq_nccGraph_with_nonabelian_sylow

/--
info: 'NilpotentConjugacyDominance.sccGraph_complete_of_isSolvable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sccGraph_complete_of_isSolvable

/--
info: 'NilpotentConjugacyDominance.nccGraph_complete_of_isNilpotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nccGraph_complete_of_isNilpotent

/--
info: 'NilpotentConjugacyDominance.solvable_nccGraph_complete_iff_isNilpotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solvable_nccGraph_complete_iff_isNilpotent

/--
info: 'NilpotentConjugacyDominance.solvable_nccGraph_eq_sccGraph_iff_isNilpotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solvable_nccGraph_eq_sccGraph_iff_isNilpotent

/--
info: 'NilpotentConjugacyDominance.card_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_A5

/--
info: 'NilpotentConjugacyDominance.not_isSolvable_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_isSolvable_A5

/--
info: 'NilpotentConjugacyDominance.cyccGraph_A5_eq_nccGraph_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyccGraph_A5_eq_nccGraph_A5

/--
info: 'NilpotentConjugacyDominance.nccGraph_A5_ne_sccGraph_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nccGraph_A5_ne_sccGraph_A5

end NilpotentConjugacyDominance.AxiomAudit
