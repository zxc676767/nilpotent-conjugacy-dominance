module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import NilpotentConjugacyDominance.Counterexample144

/-!
# Equalities and Minimum-Order Separations in the Conjugacy Class Graph Hierarchy

This module proves **Main Theorem 3**, resolving the Section 6 equality problem for hierarchy `(2)`
($\mathcal{CyCC}(G) \subseteq \mathcal{CCC}(G) \subseteq \mathcal{NCC}(G)$) of Cameron, Jannat,
Nath, and Sharafdini (*Expositiones Mathematicae* **42**(4) (2024), 125585) and establishing sharp
minimum-order separations from Cameron's (2022) element-graph characterizations:

1. `cyccGraph_eq_cccGraph_iff` and `cccGraph_eq_nccGraph_iff`: exact necessary and sufficient
   group-theoretic criteria for $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$ and
   $\mathcal{CCC}(G) = \mathcal{NCC}(G)$.
2. **Separation 1 at Minimum Order $12$ ($G = A_4$)**:
   * `hasElementaryAbelianSq_A4`: $A_4$ (order $12$) contains $V_4 \cong \mathbb{Z}_2 \times
     \mathbb{Z}_2$ (so its element cyclic and commuting graphs differ).
   * `cyccGraph_A4_eq_cccGraph_A4` (and `cyccGraph_A4_eq_nccGraph_A4`):
     $\mathcal{CyCC}(A_4) = \mathcal{CCC}(A_4) = \mathcal{NCC}(A_4)$.
   * `min_order_cyccGraph_eq_cccGraph_with_elem_abelian_sq`: $12$ is the exact minimum order of a
     finite group $G$ containing $\mathbb{Z}_p \times \mathbb{Z}_p$ for which
     $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$.
3. **Separation 2 at Minimum Order $24$ ($G = \mathrm{SL}_2(\mathbb{F}_3)$)**:
   * `exists_nonabelian_sylow_SL2F3`: $\mathrm{SL}_2(\mathbb{F}_3)$ (order $24$) has a
     non-commutative Sylow $2$-subgroup $Q_8$ (so its element commuting and nilpotent graphs differ).
   * `cccGraph_SL2F3_eq_nccGraph_SL2F3` (and `cyccGraph_SL2F3_eq_nccGraph_SL2F3`):
     $\mathcal{CyCC}(\mathrm{SL}_2(\mathbb{F}_3)) = \mathcal{CCC}(\mathrm{SL}_2(\mathbb{F}_3)) =
      \mathcal{NCC}(\mathrm{SL}_2(\mathbb{F}_3))$.
   * `min_order_cccGraph_eq_nccGraph_with_nonabelian_sylow`: $24$ is the exact minimum order of a
     finite group $G$ with a non-commutative Sylow subgroup satisfying
     $\mathcal{CCC}(G) = \mathcal{NCC}(G)$.
-/

@[expose] public section

namespace NilpotentConjugacyDominance

open Subgroup Matrix

/-! ## Exact Characterizations of $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$ and
$\mathcal{CCC}(G) = \mathcal{NCC}(G)$ -/

section ExactCharacterizations

variable {G : Type*} [Group G]

/-- Necessary and sufficient criterion for $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$: whenever `g`
commutes with a conjugate of `h`, some conjugate of `h` generates a cyclic subgroup with `g`. -/
theorem cyccGraph_eq_cccGraph_iff :
    cyccGraph G = cccGraph G ↔
      ∀ g h : G, (∃ x : G, Commute g (x * h * x⁻¹)) →
        ∃ y : G, IsCyclic ↥(Subgroup.closure ({g, y * h * y⁻¹} : Set G)) := by
  constructor
  · intro heq g h ⟨x, hcomm⟩
    by_cases hcls : ConjClasses.mk g = ConjClasses.mk h
    · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcls)
      refine ⟨c⁻¹, ?_⟩
      rw [← hc]
      have hsimp : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
      rw [hsimp]
      exact isCyclic_closure_self_pair g
    · have hadj : (cccGraph G).Adj (ConjClasses.mk g) (ConjClasses.mk h) :=
        (cccGraph_adj_mk_iff g h).mpr ⟨hcls, x, hcomm⟩
      rw [← heq, cyccGraph_adj_mk_iff] at hadj
      exact hadj.2
  · intro hcond
    apply le_antisymm (cyccGraph_le_cccGraph G)
    intro C₁ C₂ hadj
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C₁
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C₂
    rw [cccGraph_adj_mk_iff] at hadj
    rw [cyccGraph_adj_mk_iff]
    exact ⟨hadj.1, hcond g h hadj.2⟩

/-- Necessary and sufficient criterion for $\mathcal{CCC}(G) = \mathcal{NCC}(G)$: whenever `g`
generates a nilpotent subgroup with a conjugate of `h`, some conjugate of `h` commutes with `g`. -/
theorem cccGraph_eq_nccGraph_iff :
    cccGraph G = nccGraph G ↔
      ∀ g h : G,
        (∃ x : G, Group.IsNilpotent ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G))) →
        ∃ y : G, Commute g (y * h * y⁻¹) := by
  constructor
  · intro heq g h ⟨x, hnil⟩
    by_cases hcls : ConjClasses.mk g = ConjClasses.mk h
    · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcls)
      refine ⟨c⁻¹, ?_⟩
      rw [← hc]
      have hsimp : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
      rw [hsimp]
    · have hadj : (nccGraph G).Adj (ConjClasses.mk g) (ConjClasses.mk h) :=
        (nccGraph_adj_mk_iff g h).mpr ⟨hcls, x, hnil⟩
      rw [← heq, cccGraph_adj_mk_iff] at hadj
      exact hadj.2
  · intro hcond
    apply le_antisymm (cccGraph_le_nccGraph G)
    intro C₁ C₂ hadj
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C₁
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C₂
    rw [nccGraph_adj_mk_iff] at hadj
    rw [cccGraph_adj_mk_iff]
    exact ⟨hadj.1, hcond g h hadj.2⟩

/-- Predicate stating that `G` contains an elementary abelian subgroup isomorphic to
$\mathbb{Z}_p \times \mathbb{Z}_p$ for some prime $p$ (Cameron's obstruction to equality of the
element cyclic and commuting graphs). -/
def HasElementaryAbelianSq (G : Type*) [Group G] : Prop :=
  ∃ (p : ℕ), p.Prime ∧ ∃ H : Subgroup G, Nonempty (↥H ≃* Multiplicative (ZMod p × ZMod p))

end ExactCharacterizations

/-! ## Separation 1: $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$ at Minimum Order $12$ ($G = A_4$) -/

section SeparationA4

abbrev A4 : Type := ↥(alternatingGroup (Fin 4))

theorem fintypeCard_A4 : Fintype.card A4 = 12 := by
  decide

theorem card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_A4]

/-- In $A_4$, the subset $\{ \sigma \in A_4 : \sigma^2 = 1 \}$ is closed under multiplication
(forming the Klein four-subgroup $V_4$). -/
theorem a4_involution_mul_closed :
    ∀ a b : A4, a * a = 1 → b * b = 1 → (a * b) * (a * b) = 1 := by
  decide

/-- The normal Klein four-subgroup $V_4 \le A_4$. -/
def V4SubgroupA4 : Subgroup A4 where
  carrier := {σ : A4 | σ * σ = 1}
  one_mem' := mul_one 1
  mul_mem' {a b} ha hb := a4_involution_mul_closed a b ha hb
  inv_mem' {a} ha := by
    change a⁻¹ * a⁻¹ = 1
    calc
      a⁻¹ * a⁻¹ = (a * a)⁻¹ := (mul_inv_rev a a).symm
      _ = 1 := by rw [ha, inv_one]

instance instDecidableMemV4SubgroupA4 : DecidablePred (· ∈ V4SubgroupA4) :=
  fun σ => decEq (σ * σ) 1

/-- First double transposition $v_1 = (0\;1)(2\;3) \in A_4$. -/
def v1A4 : A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- Second double transposition $v_2 = (0\;2)(1\;3) \in A_4$. -/
def v2A4 : A4 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

theorem v12_mem_V4 :
    ∀ x : Multiplicative (ZMod 2 × ZMod 2),
      (((if (Multiplicative.toAdd x).1 = 0 then (1 : A4) else v1A4) *
        (if (Multiplicative.toAdd x).2 = 0 then (1 : A4) else v2A4)) *
       ((if (Multiplicative.toAdd x).1 = 0 then (1 : A4) else v1A4) *
        (if (Multiplicative.toAdd x).2 = 0 then (1 : A4) else v2A4))) = 1 := by
  decide

/-- Explicit map $\mathbb{Z}_2 \times \mathbb{Z}_2 \to V_4 \le A_4$. -/
def zmod2SqToV4 (x : Multiplicative (ZMod 2 × ZMod 2)) : ↥V4SubgroupA4 :=
  ⟨(if (Multiplicative.toAdd x).1 = 0 then 1 else v1A4) *
   (if (Multiplicative.toAdd x).2 = 0 then 1 else v2A4),
   v12_mem_V4 x⟩

theorem zmod2SqToV4_injective : Function.Injective zmod2SqToV4 := by
  change ∀ x y : Multiplicative (ZMod 2 × ZMod 2), zmod2SqToV4 x = zmod2SqToV4 y → x = y
  decide

theorem zmod2SqToV4_surjective : Function.Surjective zmod2SqToV4 := by
  change ∀ v : ↥V4SubgroupA4, ∃ x : Multiplicative (ZMod 2 × ZMod 2), zmod2SqToV4 x = v
  decide

theorem zmod2SqToV4_mul :
    ∀ x y : Multiplicative (ZMod 2 × ZMod 2),
      zmod2SqToV4 (x * y) = zmod2SqToV4 x * zmod2SqToV4 y := by
  decide

/-- Explicit multiplicative isomorphism $V_4 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ in $A_4$. -/
noncomputable def v4EquivZMod2Sq : ↥V4SubgroupA4 ≃* Multiplicative (ZMod 2 × ZMod 2) := by
  let hom : Multiplicative (ZMod 2 × ZMod 2) →* ↥V4SubgroupA4 :=
    { toFun := zmod2SqToV4
      map_one' := by decide
      map_mul' := zmod2SqToV4_mul }
  exact (MulEquiv.ofBijective hom ⟨zmod2SqToV4_injective, zmod2SqToV4_surjective⟩).symm

/-- $A_4$ contains a subgroup isomorphic to $\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
theorem hasElementaryAbelianSq_A4 : HasElementaryAbelianSq A4 :=
  ⟨2, Nat.prime_two, V4SubgroupA4, ⟨v4EquivZMod2Sq⟩⟩

/-- Key structural property of commuting non-identity elements in $A_4$: either they are conjugate
in $A_4$ (both involutions in $V_4 \setminus \{1\}$) or one is a power of the other (commuting
$3$-cycles). -/
theorem a4_commute_conj_or_pow :
    ∀ x y : A4, x * y = y * x → x ≠ 1 → y ≠ 1 →
      (∃ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 ∧ g * x.1 = y.1 * g) ∨
        (y = x ∨ y = x * x) := by
  decide

/-- **Main Theorem 3(a-i)**: Despite containing $V_4 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$, the
alternating group $A_4$ satisfies $\mathcal{CyCC}(A_4) = \mathcal{CCC}(A_4)$. -/
theorem cyccGraph_A4_eq_cccGraph_A4 : cyccGraph A4 = cccGraph A4 := by
  apply le_antisymm (cyccGraph_le_cccGraph A4)
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hcomm⟩
  by_cases hx1 : x = 1
  · subst hx1
    exact ⟨hne, 1, hx, y, hy, isCyclic_closure_one_left y⟩
  · by_cases hy1 : y = 1
    · subst hy1
      have hcyc1 : IsCyclic ↥(Subgroup.closure ({(1 : A4), x} : Set A4)) :=
        isCyclic_closure_one_left x
      exact ⟨hne, x, hx, 1, hy, (isCyclic_closure_pair_comm 1 x).mp hcyc1⟩
    · rcases a4_commute_conj_or_pow x y hcomm.eq hx1 hy1 with ⟨gPerm, hgsign, hgxPerm⟩ | hpow
      · let g : A4 := ⟨gPerm, Equiv.Perm.mem_alternatingGroup.mpr hgsign⟩
        have hgx : g * x = y * g := Subtype.ext hgxPerm
        have hconj : g * x * g⁻¹ = y := mul_inv_eq_iff_eq_mul.mpr hgx
        have hmkx : ConjClasses.mk x = C₁ := ConjClasses.mem_carrier_iff_mk_eq.mp hx
        have hmky : ConjClasses.mk y = C₂ := ConjClasses.mem_carrier_iff_mk_eq.mp hy
        have heq_mk : ConjClasses.mk x = ConjClasses.mk y :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, hconj⟩)
        exact False.elim (hne (hmkx.symm.trans (heq_mk.trans hmky)))
      · have hy_zpow : y ∈ Subgroup.zpowers x := by
          rcases hpow with hy_eq | hy_sq
          · rw [hy_eq]
            exact Subgroup.mem_zpowers x
          · rw [hy_sq]
            exact Subgroup.mem_zpowers_iff.mpr ⟨2, by simp [sq]⟩
        have hcl_eq : Subgroup.closure ({x, y} : Set A4) = Subgroup.zpowers x := by
          apply le_antisymm
          · rw [Subgroup.closure_le]
            intro u hu
            rcases Set.mem_insert_iff.mp hu with hu_x | hu_y
            · rw [hu_x]
              exact Subgroup.mem_zpowers x
            · rw [Set.mem_singleton_iff.mp hu_y]
              exact hy_zpow
          · rw [Subgroup.zpowers_le]
            exact Subgroup.subset_closure (Set.mem_insert x {y})
        have e : ↥(Subgroup.closure ({x, y} : Set A4)) ≃* ↥(Subgroup.zpowers x) :=
          MulEquiv.subgroupCongr hcl_eq
        exact ⟨hne, x, hx, y, hy, e.isCyclic.mpr inferInstance⟩

/-- Moreover, all Sylow subgroups of $A_4$ have orders $4 = 2^2$ and $3$ (hence are abelian), so
$\mathcal{CyCC}(A_4) = \mathcal{CCC}(A_4) = \mathcal{NCC}(A_4)$. -/
theorem cyccGraph_A4_eq_nccGraph_A4 : cyccGraph A4 = nccGraph A4 := by
  have hall_ab : ∀ (p : ℕ) [Fact p.Prime] (S : Sylow p A4), IsMulCommutative ↥(S : Subgroup A4) := by
    intro p hp S
    by_contra hnc
    have hp3 := prime_cube_le_card_of_isPGroup_of_not_comm hp.out S.isPGroup hnc
    have hdvd : Nat.card ↥(S : Subgroup A4) ∣ 12 := by
      rw [← card_A4]
      exact Subgroup.card_subgroup_dvd_card (S : Subgroup A4)
    obtain ⟨k, hk⟩ := S.isPGroup.exists_card_eq
    have hp2 : 2 ≤ p := hp.out.two_le
    rw [hk] at hp3 hdvd
    have hk3 : 3 ≤ k := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hp3
    have hp3_dvd12 : p ^ 3 ∣ 12 := (pow_dvd_pow p hk3).trans hdvd
    have hp3_le12 : p ^ 3 ≤ 12 := Nat.le_of_dvd (by norm_num) hp3_dvd12
    have hp_eq2 : p = 2 := by
      by_contra hne2
      have hp_ge3 : 3 ≤ p := by omega
      have h27 : 27 ≤ p ^ 3 :=
        calc
          27 = 3 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge3 3
      omega
    subst hp_eq2
    norm_num at hp3_dvd12
  rw [cyccGraph_A4_eq_cccGraph_A4, cccGraph_eq_nccGraph_of_all_sylow_abelian hall_ab]

/-! ### Sharp Minimality of Order $12$ for $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$ -/

/-- For every prime $p$, every element of $\mathrm{Multiplicative}(\mathbb{Z}_p \times \mathbb{Z}_p)$
has $p$-th power equal to $1$. -/
theorem zmod_prod_pow_prime_eq_one {p : ℕ} (x : Multiplicative (ZMod p × ZMod p)) :
    x ^ p = 1 := by
  change Multiplicative.ofAdd (p • Multiplicative.toAdd x) = Multiplicative.ofAdd (0, 0)
  congr 1
  ext <;> simp

/-- For every prime $p$, $\mathbb{Z}_p \times \mathbb{Z}_p$ is not cyclic. -/
theorem not_isCyclic_zmod_prod_prime {p : ℕ} (hp : p.Prime) :
    ¬ IsCyclic (Multiplicative (ZMod p × ZMod p)) := by
  intro hcyc
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Multiplicative (ZMod p × ZMod p))
  have hcard : Nat.card (Multiplicative (ZMod p × ZMod p)) = p * p := by
    simp
  have hdvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (zmod_prod_pow_prime_eq_one g)
  rw [hg, hcard] at hdvd
  have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hdvd
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- No commutative group containing $\mathbb{Z}_p \times \mathbb{Z}_p$ can satisfy
$\mathcal{CyCC}(G) = \mathcal{CCC}(G)$. -/
theorem not_cyccGraph_eq_cccGraph_of_comm_of_hasElementaryAbelianSq
    {G : Type*} [Group G] (hcomm : IsMulCommutative G) (hsq : HasElementaryAbelianSq G) :
    cyccGraph G ≠ cccGraph G := by
  intro heq
  rcases hsq with ⟨p, hp, H, ⟨e⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let aH : ↥H := e.symm (Multiplicative.ofAdd (1, 0))
  let bH : ↥H := e.symm (Multiplicative.ofAdd (0, 1))
  let a : G := aH.1
  let b : G := bH.1
  have hcomm_ab : Commute a (1 * b * 1⁻¹) := by
    rw [Commute, SemiconjBy]
    exact hcomm.is_comm.comm a _
  obtain ⟨y, hcyc_ab⟩ := (cyccGraph_eq_cccGraph_iff.mp heq) a b ⟨1, hcomm_ab⟩
  have hyb : y * b * y⁻¹ = b := by
    rw [hcomm.is_comm.comm y b, mul_assoc, mul_inv_cancel, mul_one]
  rw [hyb] at hcyc_ab
  have hcl_eq_H : Subgroup.closure ({a, b} : Set G) = H := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · exact aH.2
      · rw [Set.mem_singleton_iff.mp hu']
        exact bH.2
    · intro u hu
      let rs := Multiplicative.toAdd (e ⟨u, hu⟩)
      have hrs_eq : rs = rs.1.val • ((1 : ZMod p), (0 : ZMod p)) +
          rs.2.val • ((0 : ZMod p), (1 : ZMod p)) := by
        ext <;> simp
      have he_eq : e ⟨u, hu⟩ = e (aH ^ rs.1.val * bH ^ rs.2.val) := by
        rw [map_mul, map_pow, map_pow]
        have ha_val : e aH = Multiplicative.ofAdd (1, 0) := e.apply_symm_apply _
        have hb_val : e bH = Multiplicative.ofAdd (0, 1) := e.apply_symm_apply _
        rw [ha_val, hb_val]
        change Multiplicative.ofAdd rs =
          Multiplicative.ofAdd (rs.1.val • (1, 0) + rs.2.val • (0, 1))
        rw [← hrs_eq]
      have huH_eq : (⟨u, hu⟩ : ↥H) = aH ^ rs.1.val * bH ^ rs.2.val := e.injective he_eq
      have hu_eq : u = a ^ rs.1.val * b ^ rs.2.val := congrArg Subtype.val huH_eq
      rw [hu_eq]
      exact Subgroup.mul_mem _
        (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert a {b})) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))) _)
  have e_cl : ↥(Subgroup.closure ({a, b} : Set G)) ≃* Multiplicative (ZMod p × ZMod p) :=
    (MulEquiv.subgroupCongr hcl_eq_H).trans e
  exact not_isCyclic_zmod_prod_prime hp (e_cl.isCyclic.mp hcyc_ab)

/-- **Main Theorem 3(a-ii) (Minimum-Order Separation for $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$)**:
If $G$ is a finite group containing a subgroup isomorphic to $\mathbb{Z}_p \times \mathbb{Z}_p$
and satisfying $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$, then $|G| \ge 12$. -/
theorem min_order_cyccGraph_eq_cccGraph_with_elem_abelian_sq {G : Type*} [Group G] [Finite G]
    (hsq : HasElementaryAbelianSq G) (heq : cyccGraph G = cccGraph G) :
    12 ≤ Nat.card G := by
  classical
  by_contra hlt
  have hG_lt12 : Nat.card G < 12 := Nat.lt_of_not_ge hlt
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hnc : ¬ IsMulCommutative G :=
    fun hcomm => not_cyccGraph_eq_cccGraph_of_comm_of_hasElementaryAbelianSq hcomm hsq heq
  rcases hsq with ⟨p, hp, H, ⟨e⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hH_card : Nat.card ↥H = p ^ 2 := by
    rw [Nat.card_congr e.toEquiv]
    simp [sq]
  have hp2_dvd : p ^ 2 ∣ Nat.card G := by
    rw [← hH_card]
    exact Subgroup.card_subgroup_dvd_card H
  have hp2_le : p ^ 2 ≤ Nat.card G := Nat.le_of_dvd hG_pos hp2_dvd
  have hp_le3 : p ≤ 3 := by
    by_contra hp4
    have : 16 ≤ p ^ 2 := by nlinarith
    omega
  have hp_23 : p = 2 ∨ p = 3 := by
    have := hp.two_le
    omega
  rcases hp_23 with rfl | rfl
  · -- `p = 2`: `4 ∣ Nat.card G` and `0 < Nat.card G < 12` implies `Nat.card G ∈ {4, 8}`.
    have hG_48 : Nat.card G = 4 ∨ Nat.card G = 8 := by
      rcases hp2_dvd with ⟨m, hm⟩
      omega
    rcases hG_48 with hG4 | hG8
    · exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by omega))
    · obtain ⟨z, hzZ, hz_ne1, hz_sq⟩ := exists_central_involution_of_card_eight_not_comm hG8 hnc
      have hZ_card2 : Nat.card ↥(Subgroup.center G) = 2 := by
        obtain ⟨k, hk_pos, hkZ⟩ :=
          IsPGroup.card_center_eq_prime_pow (G := G) (p := 2) (n := 3) (by omega) (by norm_num)
        have hdvdZ : 2 ^ k ∣ 2 ^ 3 := by
          rw [← hkZ, show 2 ^ 3 = Nat.card G by omega]
          exact Subgroup.card_subgroup_dvd_card (Subgroup.center G)
        have hkle3 : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvdZ
        interval_cases k
        · simpa using hkZ
        · have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
          rw [hG8, hkZ] at hlag
          have hQ : Nat.card (G ⧸ Subgroup.center G) = 2 := by omega
          have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hQ
          exact False.elim (hnc (isMulCommutative_of_isCyclic_quotient_center_self G))
        · have htop : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ (by omega)
          refine False.elim (hnc ⟨⟨fun a b => ?_⟩⟩)
          have ha : a ∈ Subgroup.center G := by rw [htop]; trivial
          exact (Subgroup.mem_center_iff.mp ha b).symm
      have hH_not_le_Z : ¬ (H ≤ Subgroup.center G) := by
        intro hle
        have hle_card : Nat.card ↥H ≤ Nat.card ↥(Subgroup.center G) :=
          Subgroup.card_le_of_le hle
        omega
      have hex_s : ∃ s ∈ H, s ∉ Subgroup.center G := by
        by_contra hall
        apply hH_not_le_Z
        intro x hx
        by_contra hxZ
        exact hall ⟨x, hx, hxZ⟩
      rcases hex_s with ⟨s, hsH, hs_notZ⟩
      have hs_sq : s ^ 2 = 1 := by
        have he_sq : (e ⟨s, hsH⟩) ^ 2 = 1 := zmod_prod_pow_prime_eq_one (e ⟨s, hsH⟩)
        have hsH_sq : (⟨s, hsH⟩ : ↥H) ^ 2 = 1 :=
          e.injective (by rw [map_pow, he_sq, map_one])
        exact congrArg Subtype.val hsH_sq
      have hcomm_zs : Commute z (1 * s * 1⁻¹) := by
        rw [Commute, SemiconjBy]
        exact (Subgroup.mem_center_iff.mp hzZ _).symm
      obtain ⟨y, hcycK⟩ := (cyccGraph_eq_cccGraph_iff.mp heq) z s ⟨1, hcomm_zs⟩
      let s' : G := y * s * y⁻¹
      let K : Subgroup G := Subgroup.closure ({z, s'} : Set G)
      have : IsCyclic ↥K := hcycK
      have hs'_notZ : s' ∉ Subgroup.center G := by
        intro hs'Z
        have hsy : y⁻¹ * s' * y = s' := by
          rw [mul_assoc, ← Subgroup.mem_center_iff.mp hs'Z y, ← mul_assoc, inv_mul_cancel, one_mul]
        have hss' : y⁻¹ * s' * y = s := by
          dsimp [s']
          group
        rw [hss'] at hsy
        exact hs_notZ (hsy ▸ hs'Z)
      have hs'_ne1 : s' ≠ 1 := fun h1 => hs'_notZ (h1 ▸ Subgroup.one_mem _)
      have hs'_nez : s' ≠ z := fun hz => hs'_notZ (hz ▸ hzZ)
      have hs'_sq : s' ^ 2 = 1 := by
        dsimp [s']
        rw [conj_pow, hs_sq, mul_one, mul_inv_cancel]
      let _ : Fintype ↥K := Fintype.ofFinite ↥K
      let k1 : ↥K := 1
      let kz : ↥K := ⟨z, Subgroup.subset_closure (Set.mem_insert z {s'})⟩
      let ks : ↥K := ⟨s', Subgroup.subset_closure (Set.mem_insert_of_mem z (Set.mem_singleton s'))⟩
      let T3 : Finset ↥K := {k1, kz, ks}
      have hne_1z : k1 ≠ kz := fun h => hz_ne1 (congrArg Subtype.val h).symm
      have hne_1s : k1 ≠ ks := fun h => hs'_ne1 (congrArg Subtype.val h).symm
      have hne_zs : kz ≠ ks := fun h => hs'_nez (congrArg Subtype.val h).symm
      have hnot_z : kz ∉ ({ks} : Finset ↥K) := fun hm => hne_zs (Finset.mem_singleton.mp hm)
      have hnot_1 : k1 ∉ ({kz, ks} : Finset ↥K) := by
        intro hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact hne_1z h
        · exact hne_1s (Finset.mem_singleton.mp h)
      have hT3_card : T3.card = 3 := by
        dsimp [T3]
        rw [Finset.card_insert_of_notMem hnot_1, Finset.card_insert_of_notMem hnot_z,
          Finset.card_singleton]
      have hT3_sub : T3 ⊆ Finset.univ.filter (fun a : ↥K => a ^ 2 = 1) := by
        intro a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact one_pow 2
        · rcases Finset.mem_insert.mp ha' with rfl | ha''
          · exact Subtype.ext hz_sq
          · rw [Finset.mem_singleton.mp ha'']
            exact Subtype.ext hs'_sq
      have hle2 : (Finset.univ.filter (fun a : ↥K => a ^ 2 = 1)).card ≤ 2 :=
        IsCyclic.card_pow_eq_one_le (by norm_num : 0 < 2)
      have h3_le_2 : 3 ≤ 2 :=
        calc
          3 = T3.card := hT3_card.symm
          _ ≤ (Finset.univ.filter (fun a : ↥K => a ^ 2 = 1)).card := Finset.card_le_card hT3_sub
          _ ≤ 2 := hle2
      norm_num at h3_le_2
  · have hG9 : Nat.card G = 3 ^ 2 := by
      rcases hp2_dvd with ⟨m, hm⟩
      omega
    exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hG9)

end SeparationA4

/-! ## Separation 2: $\mathcal{CCC}(G) = \mathcal{NCC}(G)$ at Minimum Order $24$
($G = \mathrm{SL}_2(\mathbb{F}_3)$) -/

section SeparationSL2F3

abbrev SL2F3 : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

theorem fintypeCard_SL2F3 : Fintype.card SL2F3 = 24 := by
  decide

theorem card_SL2F3 : Nat.card SL2F3 = 24 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_SL2F3]

theorem sl2f3_q8_mul_closed :
    ∀ A B : SL2F3, isSD16Mat A.1 → isSD16Mat B.1 → isSD16Mat (A * B).1 := by
  decide

theorem sl2f3_q8_inv_closed :
    ∀ A : SL2F3, isSD16Mat A.1 → isSD16Mat (A⁻¹).1 := by
  decide

def Q8SubgroupSL2F3 : Subgroup SL2F3 where
  carrier := {A : SL2F3 | isSD16Mat A.1}
  one_mem' := Or.inl (by decide)
  mul_mem' {A B} hA hB := sl2f3_q8_mul_closed A B hA hB
  inv_mem' {A} hA := sl2f3_q8_inv_closed A hA

instance instDecidableMemQ8SubgroupSL2F3 : DecidablePred (· ∈ Q8SubgroupSL2F3) :=
  fun A => instDecidablePredIsSD16Mat A.1

theorem fintypeCard_Q8SubgroupSL2F3 : Fintype.card ↥Q8SubgroupSL2F3 = 8 := by
  decide

theorem card_Q8SubgroupSL2F3 : Nat.card ↥Q8SubgroupSL2F3 = 8 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_Q8SubgroupSL2F3]

/-- Explicit quaternion Sylow $2$-subgroup $P_0 \in \mathrm{Sylow}\;2\;\mathrm{SL}_2(\mathbb{F}_3)$
of order $8$. -/
noncomputable def sylow2SL2F3 : Sylow 2 SL2F3 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Sylow.ofCard Q8SubgroupSL2F3 (by
    have hfac : (Nat.card SL2F3).factorization 2 = 3 := by
      rw [card_SL2F3, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization_pow Nat.prime_two]
      simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    rw [card_Q8SubgroupSL2F3, hfac]
    norm_num)

theorem not_isMulCommutative_Q8SubgroupSL2F3 : ¬ IsMulCommutative ↥Q8SubgroupSL2F3 := by
  intro hcomm
  have hex : ∃ a b : ↥Q8SubgroupSL2F3, a * b ≠ b * a := by decide
  rcases hex with ⟨a, b, hne⟩
  exact hne (hcomm.is_comm.comm a b)

/-- $\mathrm{SL}_2(\mathbb{F}_3)$ possesses a non-commutative Sylow $2$-subgroup ($Q_8$ of
order $8$). -/
theorem exists_nonabelian_sylow_SL2F3 :
    ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p SL2F3),
      ¬ IsMulCommutative ↥(P : Subgroup SL2F3) := by
  refine ⟨2, ⟨Nat.prime_two⟩, sylow2SL2F3, ?_⟩
  change ¬ IsMulCommutative ↥Q8SubgroupSL2F3
  exact not_isMulCommutative_Q8SubgroupSL2F3

/-- Reference order-4 element $i_{\mathrm{SL}} = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{F}_3)$. -/
def iSL2F3 : SL2F3 :=
  ⟨fun i j => if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then 1 else 0), by decide⟩

/-- Classification of elements of $\mathrm{SL}_2(\mathbb{F}_3)$: every element is either central,
has order $4$, or has square of order $3$ with the same centralizer. -/
theorem sl2f3_element_trichotomy :
    ∀ x : SL2F3,
      (∀ y : SL2F3, x * y = y * x) ∨
      ((x * x) * (x * x) = 1 ∧ x * x ≠ 1) ∨
      ((x * x) * ((x * x) * (x * x)) = 1 ∧ x * x ≠ 1 ∧
        ∀ z : SL2F3, z * (x * x) = (x * x) * z → z * x = x * z) := by
  decide

/-- All $6$ elements of order $4$ in $\mathrm{SL}_2(\mathbb{F}_3)$ are conjugate to `iSL2F3`. -/
theorem sl2f3_ord4_conj_iSL :
    ∀ x : SL2F3, (x * x) * (x * x) = 1 → x * x ≠ 1 →
      ∃ g : SL2F3, g * iSL2F3 = x * g := by
  decide

/-- For any two non-commuting elements $u_1, u_2 \in \mathrm{SL}_2(\mathbb{F}_3)$ of order $3$,
their commutator $w = u_1 u_2 u_1^2 u_2^2$ satisfies $w^4 = 1$ and does not commute with $u_1$. -/
theorem sl2f3_ord3_commutator_witness :
    ∀ u₁ u₂ : SL2F3,
      u₁ * (u₁ * u₁) = 1 → u₂ * (u₂ * u₂) = 1 → u₁ * u₂ ≠ u₂ * u₁ →
      (((u₁ * u₂ * (u₁ * u₁) * (u₂ * u₂)) * (u₁ * u₂ * (u₁ * u₁) * (u₂ * u₂))) *
       ((u₁ * u₂ * (u₁ * u₁) * (u₂ * u₂)) * (u₁ * u₂ * (u₁ * u₁) * (u₂ * u₂))) = 1) ∧
      (u₁ * u₂ * (u₁ * u₁) * (u₂ * u₂)) * u₁ ≠ u₁ * (u₁ * u₂ * (u₁ * u₁) * (u₂ * u₂)) := by
  decide

/-- Helper: if a subgroup `K ≤ G` contains `a ∈ K` with `(a * a) * (a * a) = 1` and `b ∈ K` with
`b * (b * b) = 1`, `b ≠ 1`, and `a * b ≠ b * a`, then `K` cannot be nilpotent. -/
theorem not_isNilpotent_of_pow4_pow3_noncomm {G : Type*} [Group G] {K : Subgroup G}
    {a b : G} (haK : a ∈ K) (hbK : b ∈ K)
    (ha4 : (a * a) * (a * a) = 1) (hb3 : b * (b * b) = 1) (hb1 : b ≠ 1) (hnc : a * b ≠ b * a) :
    ¬ Group.IsNilpotent ↥K := by
  intro hnil
  have : Group.IsNilpotent ↥K := hnil
  let aK : ↥K := ⟨a, haK⟩
  let bK : ↥K := ⟨b, hbK⟩
  have ha_pow4 : a ^ 4 = 1 := by
    have h4 : a ^ 4 = (a * a) * (a * a) := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
    rwa [h4]
  have hb_pow3 : b ^ 3 = 1 := by
    have h3 : b ^ 3 = b * (b * b) := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, sq]
    rwa [h3]
  have ha_dvd4 : orderOf aK ∣ 4 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_dvd_of_pow_eq_one ha_pow4
  have hb_ord3 : orderOf bK = 3 := by
    rw [Subgroup.orderOf_mk]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime hb_pow3 hb1
  have hcop : (orderOf aK).Coprime (orderOf bK) := by
    rw [hb_ord3]
    exact (by decide : Nat.Coprime 4 3).coprime_dvd_left ha_dvd4
  have hcomm := Group.IsNilpotent.commute_of_orderOf_coprime hcop
  exact hnc (congrArg Subtype.val hcomm.eq)

/-- **Main Theorem 3(b-i)**: Despite having a non-commutative Sylow $2$-subgroup $Q_8$,
$\mathrm{SL}_2(\mathbb{F}_3)$ satisfies $\mathcal{CCC}(\mathrm{SL}_2(\mathbb{F}_3)) =
\mathcal{NCC}(\mathrm{SL}_2(\mathbb{F}_3))$. -/
theorem cccGraph_SL2F3_eq_nccGraph_SL2F3 : cccGraph SL2F3 = nccGraph SL2F3 := by
  apply le_antisymm (cccGraph_le_nccGraph SL2F3)
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hnil⟩
  by_cases hxy : x * y = y * x
  · exact ⟨hne, x, hx, y, hy, hxy⟩
  · let K : Subgroup SL2F3 := Subgroup.closure ({x, y} : Set SL2F3)
    have hxK : x ∈ K := Subgroup.subset_closure (Set.mem_insert x {y})
    have hyK : y ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
    have hx2K : x * x ∈ K := K.mul_mem hxK hxK
    have hy2K : y * y ∈ K := K.mul_mem hyK hyK
    rcases sl2f3_element_trichotomy x with hxZ | ⟨hx4, hx2_ne1⟩ | ⟨hx3, hx2_ne1, hx_cent⟩
    · exact False.elim (hxy (hxZ y))
    · rcases sl2f3_element_trichotomy y with hyZ | ⟨hy4, hy2_ne1⟩ | ⟨hy3, hy2_ne1, hy_cent⟩
      · exact False.elim (hxy (hyZ x).symm)
      · -- Both `x` and `y` have order `4`: both are conjugate to `iSL2F3`, hence to each other!
        obtain ⟨gx, hgx⟩ := sl2f3_ord4_conj_iSL x hx4 hx2_ne1
        obtain ⟨gy, hgy⟩ := sl2f3_ord4_conj_iSL y hy4 hy2_ne1
        have hconj_x : IsConj iSL2F3 x := isConj_iff.mpr ⟨gx, mul_inv_eq_iff_eq_mul.mpr hgx⟩
        have hconj_y : IsConj iSL2F3 y := isConj_iff.mpr ⟨gy, mul_inv_eq_iff_eq_mul.mpr hgy⟩
        have hmkx : ConjClasses.mk x = C₁ := ConjClasses.mem_carrier_iff_mk_eq.mp hx
        have hmky : ConjClasses.mk y = C₂ := ConjClasses.mem_carrier_iff_mk_eq.mp hy
        have heq_mk : ConjClasses.mk x = ConjClasses.mk y :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr (hconj_x.symm.trans hconj_y)
        exact False.elim (hne (hmkx.symm.trans (heq_mk.trans hmky)))
      · -- `x` has order `4` and `y^2` has order `3`: `x` cannot commute with `y^2`.
        have hnc1 : x * (y * y) ≠ (y * y) * x := fun hc => hxy (hy_cent x hc)
        exact False.elim
          (not_isNilpotent_of_pow4_pow3_noncomm hxK hy2K hx4 hy3 hy2_ne1 hnc1 hnil)
    · rcases sl2f3_element_trichotomy y with hyZ | ⟨hy4, hy2_ne1⟩ | ⟨hy3, _, hy_cent⟩
      · exact False.elim (hxy (hyZ x).symm)
      · -- `y` has order `4` and `x^2` has order `3`: `y` cannot commute with `x^2`.
        have hnc2 : y * (x * x) ≠ (x * x) * y := fun hc => hxy (hx_cent y hc).symm
        exact False.elim
          (not_isNilpotent_of_pow4_pow3_noncomm hyK hx2K hy4 hx3 hx2_ne1 hnc2 hnil)
      · -- Both `x^2` and `y^2` have order `3` and do not commute!
        have hnc_sq : (x * x) * (y * y) ≠ (y * y) * (x * x) := by
          intro hcsq
          have hcx : y * (x * x) = (x * x) * y := (hy_cent (x * x) hcsq).symm
          exact hxy (hx_cent y hcx).symm
        obtain ⟨hw4, hnc3⟩ := sl2f3_ord3_commutator_witness (x * x) (y * y) hx3 hy3 hnc_sq
        have hwK : (x * x) * (y * y) * ((x * x) * (x * x)) * ((y * y) * (y * y)) ∈ K :=
          K.mul_mem (K.mul_mem (K.mul_mem hx2K hy2K) (K.mul_mem hx2K hx2K))
            (K.mul_mem hy2K hy2K)
        exact False.elim
          (not_isNilpotent_of_pow4_pow3_noncomm hwK hx2K hw4 hx3 hx2_ne1 hnc3 hnil)

/-- Every commuting pair $(x, y)$ in $\mathrm{SL}_2(\mathbb{F}_3)$ lies inside the cyclic subgroup
generated by $z \in \{x, y, x y\}$. -/
theorem sl2f3_commute_common_generator :
    ∀ x y : SL2F3, x * y = y * x →
      ∃ z : SL2F3, (z = x ∨ z = y ∨ z = x * y) ∧
        (∃ a : Fin 6, z ^ a.val = x) ∧ (∃ b : Fin 6, z ^ b.val = y) := by
  decide

/-- Full collapse of all three graphs on $\mathrm{SL}_2(\mathbb{F}_3)$:
$\mathcal{CyCC}(\mathrm{SL}_2(\mathbb{F}_3)) = \mathcal{CCC}(\mathrm{SL}_2(\mathbb{F}_3)) =
\mathcal{NCC}(\mathrm{SL}_2(\mathbb{F}_3))$. -/
theorem cyccGraph_SL2F3_eq_cccGraph_SL2F3 : cyccGraph SL2F3 = cccGraph SL2F3 := by
  apply le_antisymm (cyccGraph_le_cccGraph SL2F3)
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hcomm⟩
  obtain ⟨z, hz_mem, ⟨a, ha⟩, ⟨b, hb⟩⟩ := sl2f3_commute_common_generator x y hcomm.eq
  have hcl_eq : Subgroup.closure ({x, y} : Set SL2F3) = Subgroup.zpowers z := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hu_x | hu_y
      · rw [hu_x]
        exact Subgroup.mem_zpowers_iff.mpr ⟨(a.val : ℤ), by simp [ha]⟩
      · rw [Set.mem_singleton_iff.mp hu_y]
        exact Subgroup.mem_zpowers_iff.mpr ⟨(b.val : ℤ), by simp [hb]⟩
    · rw [Subgroup.zpowers_le]
      rcases hz_mem with hz1 | hz2 | hz3
      · rw [hz1]
        exact Subgroup.subset_closure (Set.mem_insert x {y})
      · rw [hz2]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
      · rw [hz3]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure (Set.mem_insert x {y}))
          (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y)))
  have e : ↥(Subgroup.closure ({x, y} : Set SL2F3)) ≃* ↥(Subgroup.zpowers z) :=
    MulEquiv.subgroupCongr hcl_eq
  exact ⟨hne, x, hx, y, hy, e.isCyclic.mpr inferInstance⟩

theorem cyccGraph_SL2F3_eq_nccGraph_SL2F3 : cyccGraph SL2F3 = nccGraph SL2F3 :=
  cyccGraph_SL2F3_eq_cccGraph_SL2F3.trans cccGraph_SL2F3_eq_nccGraph_SL2F3

/-! ### Sharp Minimality of Order $24$ for $\mathcal{CCC}(G) = \mathcal{NCC}(G)$ with Non-Abelian
Sylow Subgroup -/

/-- **Main Theorem 3(b-ii) (Minimum-Order Separation for $\mathcal{CCC}(G) = \mathcal{NCC}(G)$)**:
If $G$ is a finite group possessing a non-commutative Sylow subgroup and satisfying
$\mathcal{CCC}(G) = \mathcal{NCC}(G)$, then $|G| \ge 24$. -/
theorem min_order_cccGraph_eq_nccGraph_with_nonabelian_sylow {G : Type*} [Group G] [Finite G]
    (hnsyl : ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), ¬ IsMulCommutative ↥(P : Subgroup G))
    (heq : cccGraph G = nccGraph G) :
    24 ≤ Nat.card G := by
  by_contra hlt
  have hG_lt24 : Nat.card G < 24 := Nat.lt_of_not_ge hlt
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  rcases hnsyl with ⟨p, hp, P, hP_nc⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp3_le_P : p ^ 3 ≤ Nat.card ↥(P : Subgroup G) :=
    prime_cube_le_card_of_isPGroup_of_not_comm hp.out P.isPGroup hP_nc
  obtain ⟨k, hkP⟩ := P.isPGroup.exists_card_eq
  have hk_ge3 : 3 ≤ k :=
    (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hkP ▸ hp3_le_P)
  have hp3_dvd_G : p ^ 3 ∣ Nat.card G := by
    have hp3_dvd_P : p ^ 3 ∣ Nat.card ↥(P : Subgroup G) := by
      rw [hkP]
      exact pow_dvd_pow p hk_ge3
    exact hp3_dvd_P.trans (Subgroup.card_subgroup_dvd_card (P : Subgroup G))
  have hp3_le_G : p ^ 3 ≤ Nat.card G := Nat.le_of_dvd hG_pos hp3_dvd_G
  have hp_eq2 : p = 2 := by
    by_contra hp_ne2
    have hp3 : 3 ≤ p := by omega
    have h27 : 27 ≤ p ^ 3 :=
      calc
        27 = 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    omega
  subst hp_eq2
  have hG_8_16 : Nat.card G = 2 ^ 3 ∨ Nat.card G = 2 ^ 4 := by
    rcases hp3_dvd_G with ⟨m, hm⟩
    omega
  have hG_pg : IsPGroup 2 G := by
    rcases hG_8_16 with h8 | h16
    · exact IsPGroup.of_card h8
    · exact IsPGroup.of_card h16
  have : Group.IsNilpotent G := hG_pg.isNilpotent
  have hG_comm : IsMulCommutative G := by
    refine ⟨⟨fun a b => ?_⟩⟩
    have hdom_ncc : ConjClasses.mk a ∈ dominantVertices (nccGraph G) := by
      rw [mem_dominantVertices_nccGraph_iff]
      intro h
      refine ⟨1, ?_⟩
      infer_instance
    rw [← heq, mem_dominantVertices_cccGraph_iff_mem_center] at hdom_ncc
    exact (Subgroup.mem_center_iff.mp hdom_ncc b).symm
  refine hP_nc ⟨⟨fun x y => Subtype.ext ?_⟩⟩
  exact hG_comm.is_comm.comm x.1 y.1

end SeparationSL2F3

end NilpotentConjugacyDominance
