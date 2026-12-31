module

public import NilpotentConjugacyDominance.Hierarchy

/-!
# Exact Dominance and Completeness Theory of the Cyclic Conjugacy Class Graph

This module formalizes the complete dominance and completeness theory at the left end
$\mathcal{CyCC}(G)$ of the conjugacy class graph hierarchy `(2)` of Cameron, Jannat, Nath, and
Sharafdini (*Expositiones Mathematicae* **42**(4) (2024), 125585):

* `cyclicizer G` and `cyclicizerSubgroup G`: the cyclicizer
  $\mathrm{Cyc}(G) := \{g \in G : \forall h \in G,\; \langle g, h \rangle \text{ is cyclic}\}$,
  together with a complete elementary proof (without the Fundamental Theorem of Finite Abelian
  Groups) that $\mathrm{Cyc}(G)$ is a central subgroup of every finite group $G$.
* `dominantVertices_cyccGraph_eq_cyclicizer` and `card_dominantVertices_cyccGraph_eq`:
  for every finite group $G$,
  $$\operatorname{DV}(\mathcal{CyCC}(G)) = \operatorname{Cl}(\mathrm{Cyc}(G))
    \quad\text{and}\quad
    |\operatorname{DV}(\mathcal{CyCC}(G))| = |\mathrm{Cyc}(G)|.$$
* `cyccGraph_complete_iff_isCyclic`: for every finite group $G$, $\mathcal{CyCC}(G)$ is complete
  if and only if $G$ is cyclic.
* Order-$8$ separation between $Q_8$ (`Q8Group`) and $D_8$ (`D8Group`): both non-commutative groups
  of order $8$ satisfy $|Z(G)| = |\operatorname{DV}(\mathcal{CCC}(G))| = 2$, yet
  $|\operatorname{DV}(\mathcal{CyCC}(Q_8))| = 2$ whereas
  $|\operatorname{DV}(\mathcal{CyCC}(D_8))| = 1$.
-/

@[expose] public section

namespace NilpotentConjugacyDominance

open Subgroup Matrix

/-! ## The Cyclicizer $\mathrm{Cyc}(G)$ and Proof that It Forms a Central Subgroup -/

section CyclicizerSubgroup

/-- The **cyclicizer** of a group $G$:
$\mathrm{Cyc}(G) := \{g \in G : \forall h \in G,\; \langle g, h \rangle \text{ is cyclic}\}$. -/
def cyclicizer (G : Type*) [Group G] : Set G :=
  {g : G | ∀ h : G, IsCyclic ↥(Subgroup.closure ({g, h} : Set G))}

theorem mem_cyclicizer_iff {G : Type*} [Group G] (g : G) :
    g ∈ cyclicizer G ↔ ∀ h : G, IsCyclic ↥(Subgroup.closure ({g, h} : Set G)) :=
  Iff.rfl

theorem one_mem_cyclicizer (G : Type*) [Group G] : (1 : G) ∈ cyclicizer G :=
  fun h => isCyclic_closure_one_left h

/-- Every element of $\mathrm{Cyc}(G)$ is central in $G$: $\mathrm{Cyc}(G) \subseteq Z(G)$. -/
theorem cyclicizer_subset_center (G : Type*) [Group G] :
    cyclicizer G ⊆ (Subgroup.center G : Set G) := by
  intro g hg
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  intro h
  have : IsCyclic ↥(Subgroup.closure ({g, h} : Set G)) := hg h
  have hcomm : Commute g h := (commute_iff_isMulCommutative_closure g h).mpr inferInstance
  exact hcomm.symm.eq

/-- Integer powers preserve membership in $\mathrm{Cyc}(G)$. -/
theorem zpow_mem_cyclicizer {G : Type*} [Group G] {g : G} (hg : g ∈ cyclicizer G) (m : ℤ) :
    g ^ m ∈ cyclicizer G := by
  intro h
  have hle : Subgroup.closure ({g ^ m, h} : Set G) ≤ Subgroup.closure ({g, h} : Set G) := by
    rw [Subgroup.closure_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu'
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert g {h})) m
    · rw [Set.mem_singleton_iff.mp hu']
      exact Subgroup.subset_closure (Set.mem_insert_of_mem g (Set.mem_singleton h))
  have : IsCyclic ↥(Subgroup.closure ({g, h} : Set G)) := hg h
  exact Subgroup.isCyclic_of_le hle

theorem pow_mem_cyclicizer {G : Type*} [Group G] {g : G} (hg : g ∈ cyclicizer G) (n : ℕ) :
    g ^ n ∈ cyclicizer G := by
  simpa using zpow_mem_cyclicizer hg (n : ℤ)

theorem inv_mem_cyclicizer {G : Type*} [Group G] {g : G} (hg : g ∈ cyclicizer G) :
    g⁻¹ ∈ cyclicizer G := by
  simpa using zpow_mem_cyclicizer hg (-1 : ℤ)

theorem primaryPart_mem_cyclicizer {G : Type*} [Group G] {g : G} (hg : g ∈ cyclicizer G) (p : ℕ) :
    primaryPart p g ∈ cyclicizer G :=
  pow_mem_cyclicizer hg (primaryExponent p (orderOf g))

private theorem pow_eq_one_of_dvd_orderOf {G : Type*} [Group G] {x : G} {m : ℕ}
    (hdvd : orderOf x ∣ m) : x ^ m = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [pow_mul, pow_orderOf_eq_one, one_pow]

/-- In a commutative two-generator subgroup `C = ⟨x, y⟩`, if `x ^ N = 1` and `y ^ N = 1`, then
every element `u ∈ C` satisfies `u ^ N = 1`. -/
private theorem forall_mem_closure_pow_eq_one {G : Type*} [Group G] {x y : G} {N : ℕ}
    [hcommC : IsMulCommutative ↥(Subgroup.closure ({x, y} : Set G))]
    (hx : x ^ N = 1) (hy : y ^ N = 1) :
    ∀ u ∈ Subgroup.closure ({x, y} : Set G), u ^ N = 1 := by
  let C : Subgroup G := Subgroup.closure ({x, y} : Set G)
  have hmem : ∀ u, u ∈ C → u ^ N = 1 := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem w hw =>
      rcases Set.mem_insert_iff.mp hw with hwx | hw'
      · rw [hwx]
        exact hx
      · rw [Set.mem_singleton_iff.mp hw']
        exact hy
    | one => exact one_pow N
    | mul a b ha hb iha ihb =>
      have hcomm_ab : Commute a b := by
        have heq := hcommC.is_comm.comm (⟨a, ha⟩ : ↥C) ⟨b, hb⟩
        exact congrArg Subtype.val heq
      rw [hcomm_ab.mul_pow, iha, ihb, mul_one]
    | inv a _ iha =>
      rw [inv_pow, iha, inv_one]
  exact hmem

/-- Helper: if `H₁ ≤ H₂` are subgroups of a finite group with `Nat.card ↥H₁ = Nat.card ↥H₂`, then
`H₁ = H₂`. -/
private theorem subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) (hcard : Nat.card ↥H₁ = Nat.card ↥H₂) :
    H₁ = H₂ := by
  apply le_antisymm hle
  let K : Subgroup ↥H₂ := H₁.comap H₂.subtype
  let e : ↥K ≃ ↥H₁ :=
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun v => ⟨⟨v.1, hle v.2⟩, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hKcard : Nat.card ↥K = Nat.card ↥H₂ := (Nat.card_congr e).trans hcard
  have hKtop : K = ⊤ := Subgroup.eq_top_of_card_eq K hKcard
  intro u hu
  have huK : (⟨u, hu⟩ : ↥H₂) ∈ K := by rw [hKtop]; trivial
  exact huK

/-- Product of two $p$-elements in $\mathrm{Cyc}(G)$ remains in $\mathrm{Cyc}(G)$ (in fact, lies
in the cyclic subgroup generated by whichever factor has larger order). -/
private theorem mul_mem_cyclicizer_of_prime_pow_both {G : Type*} [Group G] [Finite G]
    {p r s : ℕ} (hp : p.Prime) {a b : G}
    (ha : a ∈ cyclicizer G) (hb : b ∈ cyclicizer G)
    (har : a ^ (p ^ r) = 1) (hbs : b ^ (p ^ s) = 1) :
    a * b ∈ cyclicizer G ∧ (a * b) ^ (p ^ (r + s)) = 1 := by
  have haZ : a ∈ Subgroup.center G := cyclicizer_subset_center G ha
  have hcomm_ab : Commute a b := (Subgroup.mem_center_iff.mp haZ b).symm
  have hab_pow : (a * b) ^ (p ^ (r + s)) = 1 := by
    rw [hcomm_ab.mul_pow]
    have ha1 : a ^ (p ^ (r + s)) = 1 := by
      rw [pow_add, pow_mul, har, one_pow]
    have hb1 : b ^ (p ^ (r + s)) = 1 := by
      rw [add_comm, pow_add, pow_mul, hbs, one_pow]
    rw [ha1, hb1, mul_one]
  refine ⟨?_, hab_pow⟩
  let C : Subgroup G := Subgroup.closure ({a, b} : Set G)
  have hcycC : IsCyclic ↥C := ha b
  obtain ⟨w, hw⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C).mp hcycC
  have ha1 : a ^ (p ^ (r + s)) = 1 := by rw [pow_add, pow_mul, har, one_pow]
  have hb1 : b ^ (p ^ (r + s)) = 1 := by rw [add_comm, pow_add, pow_mul, hbs, one_pow]
  have hwC : w ∈ C := by
    rw [← hw]
    exact Subgroup.mem_zpowers w
  have hw_pow : w ^ (p ^ (r + s)) = 1 :=
    forall_mem_closure_pow_eq_one (x := a) (y := b) ha1 hb1 w hwC
  have hw_dvd : orderOf w ∣ p ^ (r + s) := orderOf_dvd_of_pow_eq_one hw_pow
  obtain ⟨γ, _, hord_w⟩ := (Nat.dvd_prime_pow hp).mp hw_dvd
  have haC : a ∈ C := Subgroup.subset_closure (Set.mem_insert a {b})
  have hbC : b ∈ C := Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have ha_le : Subgroup.zpowers a ≤ Subgroup.zpowers w := by
    rw [hw, Subgroup.zpowers_le]
    exact haC
  have hb_le : Subgroup.zpowers b ≤ Subgroup.zpowers w := by
    rw [hw, Subgroup.zpowers_le]
    exact hbC
  have ha_dvd : orderOf a ∣ p ^ γ := by
    rw [← hord_w, ← Nat.card_zpowers, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le ha_le
  have hb_dvd : orderOf b ∣ p ^ γ := by
    rw [← hord_w, ← Nat.card_zpowers, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hb_le
  obtain ⟨α, hα_le, hord_a⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
  obtain ⟨β, hβ_le, hord_b⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
  have hmax : α = γ ∨ β = γ := by
    by_contra hlt_both
    have hα_lt : α < γ := Nat.lt_of_le_of_ne hα_le (fun h => hlt_both (Or.inl h))
    have hβ_lt : β < γ := Nat.lt_of_le_of_ne hβ_le (fun h => hlt_both (Or.inr h))
    have hγ_pos : 1 ≤ γ := by omega
    have ha_prev : a ^ (p ^ (γ - 1)) = 1 := by
      apply pow_eq_one_of_dvd_orderOf
      rw [hord_a]
      exact pow_dvd_pow p (by omega)
    have hb_prev : b ^ (p ^ (γ - 1)) = 1 := by
      apply pow_eq_one_of_dvd_orderOf
      rw [hord_b]
      exact pow_dvd_pow p (by omega)
    have hw_prev : w ^ (p ^ (γ - 1)) = 1 :=
      forall_mem_closure_pow_eq_one (x := a) (y := b) ha_prev hb_prev w hwC
    have hw_le : orderOf w ≤ p ^ (γ - 1) :=
      orderOf_le_of_pow_eq_one (pow_pos hp.pos _) hw_prev
    have hlt_pow : p ^ (γ - 1) < p ^ γ := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  rcases hmax with rfl | rfl
  · have hza_eq : Subgroup.zpowers a = C := by
      rw [← hw]
      apply subgroup_eq_of_le_of_card_eq ha_le
      rw [Nat.card_zpowers, Nat.card_zpowers, hord_a, hord_w]
    have hab_mem : a * b ∈ Subgroup.zpowers a := by
      rw [hza_eq]
      exact C.mul_mem haC hbC
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hab_mem
    rw [← hm]
    exact zpow_mem_cyclicizer ha m
  · have hzb_eq : Subgroup.zpowers b = C := by
      rw [← hw]
      apply subgroup_eq_of_le_of_card_eq hb_le
      rw [Nat.card_zpowers, Nat.card_zpowers, hord_b, hord_w]
    have hab_mem : a * b ∈ Subgroup.zpowers b := by
      rw [hzb_eq]
      exact C.mul_mem haC hbC
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hab_mem
    rw [← hm]
    exact zpow_mem_cyclicizer hb m

/-- If `c₁` and `c₂` commute in a finite group and have coprime orders, then both `c₁` and `c₂`
are powers of `c₁ * c₂`. -/
private theorem mem_zpowers_mul_of_commute_of_coprime {G : Type*} [Group G] [Finite G]
    {c₁ c₂ : G} (hcomm : Commute c₁ c₂) (hcop : Nat.Coprime (orderOf c₁) (orderOf c₂)) :
    c₁ ∈ Subgroup.zpowers (c₁ * c₂) ∧ c₂ ∈ Subgroup.zpowers (c₁ * c₂) := by
  let e₁ := (Nat.chineseRemainder hcop 1 0).val
  let e₂ := (Nat.chineseRemainder hcop 0 1).val
  have he₁_1 : e₁ ≡ 1 [MOD orderOf c₁] := (Nat.chineseRemainder hcop 1 0).prop.1
  have he₁_2 : e₁ ≡ 0 [MOD orderOf c₂] := (Nat.chineseRemainder hcop 1 0).prop.2
  have he₂_1 : e₂ ≡ 0 [MOD orderOf c₁] := (Nat.chineseRemainder hcop 0 1).prop.1
  have he₂_2 : e₂ ≡ 1 [MOD orderOf c₂] := (Nat.chineseRemainder hcop 0 1).prop.2
  have hc₁_eq : (c₁ * c₂) ^ e₁ = c₁ := by
    rw [hcomm.mul_pow]
    have h1 : c₁ ^ e₁ = c₁ := by
      rw [← pow_mod_orderOf, show e₁ % orderOf c₁ = 1 % orderOf c₁ from he₁_1,
        pow_mod_orderOf, pow_one]
    have h2 : c₂ ^ e₁ = 1 :=
      pow_eq_one_of_dvd_orderOf (Nat.modEq_zero_iff_dvd.mp he₁_2)
    rw [h1, h2, mul_one]
  have hc₂_eq : (c₁ * c₂) ^ e₂ = c₂ := by
    rw [hcomm.mul_pow]
    have h1 : c₁ ^ e₂ = 1 :=
      pow_eq_one_of_dvd_orderOf (Nat.modEq_zero_iff_dvd.mp he₂_1)
    have h2 : c₂ ^ e₂ = c₂ := by
      rw [← pow_mod_orderOf, show e₂ % orderOf c₂ = 1 % orderOf c₂ from he₂_2,
        pow_mod_orderOf, pow_one]
    rw [h1, h2, one_mul]
  exact ⟨Subgroup.mem_zpowers_iff.mpr ⟨(e₁ : ℤ), by simp [hc₁_eq]⟩,
    Subgroup.mem_zpowers_iff.mpr ⟨(e₂ : ℤ), by simp [hc₂_eq]⟩⟩

/-- Product of a $p$-element `u ∈ Cyc(G)` and a $p'$-element `v ∈ Cyc(G)` remains in `Cyc(G)`. -/
private theorem mul_mem_cyclicizer_of_prime_pow_coprime {G : Type*} [Group G] [Finite G]
    {p r : ℕ} (hp : p.Prime) {u v : G}
    (hu : u ∈ cyclicizer G) (hv : v ∈ cyclicizer G)
    (hur : u ^ (p ^ r) = 1) (hvcop : Nat.Coprime p (orderOf v)) :
    u * v ∈ cyclicizer G := by
  intro h
  obtain ⟨k₁, k₂, _, hprod, hh₁_pow, hh₂_cop⟩ := coprime_primary_split hp h
  let h₁ := h ^ k₁
  let h₂ := h ^ k₂
  let C₁ : Subgroup G := Subgroup.closure ({u, h₁} : Set G)
  let C₂ : Subgroup G := Subgroup.closure ({v, h₂} : Set G)
  have hC₁_le : C₁ ≤ Subgroup.closure ({u, h} : Set G) := by
    rw [Subgroup.closure_le]
    intro w hw
    rcases Set.mem_insert_iff.mp hw with hwu | hw'
    · rw [hwu]
      exact Subgroup.subset_closure (Set.mem_insert u {h})
    · rw [Set.mem_singleton_iff.mp hw']
      exact Subgroup.pow_mem _
        (Subgroup.subset_closure (Set.mem_insert_of_mem u (Set.mem_singleton h))) k₁
  have hC₂_le : C₂ ≤ Subgroup.closure ({v, h} : Set G) := by
    rw [Subgroup.closure_le]
    intro w hw
    rcases Set.mem_insert_iff.mp hw with hwv | hw'
    · rw [hwv]
      exact Subgroup.subset_closure (Set.mem_insert v {h})
    · rw [Set.mem_singleton_iff.mp hw']
      exact Subgroup.pow_mem _
        (Subgroup.subset_closure (Set.mem_insert_of_mem v (Set.mem_singleton h))) k₂
  have hcyc₁ : IsCyclic ↥C₁ :=
    have : IsCyclic ↥(Subgroup.closure ({u, h} : Set G)) := hu h
    Subgroup.isCyclic_of_le hC₁_le
  have hcyc₂ : IsCyclic ↥C₂ :=
    have : IsCyclic ↥(Subgroup.closure ({v, h} : Set G)) := hv h
    Subgroup.isCyclic_of_le hC₂_le
  obtain ⟨c₁, hc₁⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C₁).mp hcyc₁
  obtain ⟨c₂, hc₂⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C₂).mp hcyc₂
  let s₁ := (orderOf h).factorization p
  have hu_rs : u ^ (p ^ (r + s₁)) = 1 := by rw [pow_add, pow_mul, hur, one_pow]
  have hh₁_rs : h₁ ^ (p ^ (r + s₁)) = 1 := by
    dsimp [h₁, s₁]
    rw [add_comm, pow_add, pow_mul, hh₁_pow, one_pow]
  have hc₁_mem : c₁ ∈ C₁ := by rw [← hc₁]; exact Subgroup.mem_zpowers c₁
  have hc₁_pow : c₁ ^ (p ^ (r + s₁)) = 1 :=
    forall_mem_closure_pow_eq_one (x := u) (y := h₁) hu_rs hh₁_rs c₁ hc₁_mem
  have hc₁_dvd : orderOf c₁ ∣ p ^ (r + s₁) := orderOf_dvd_of_pow_eq_one hc₁_pow
  let M := orderOf v * orderOf h₂
  have hv_M : v ^ M = 1 := by
    dsimp [M]
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have hh₂_M : h₂ ^ M = 1 := by
    dsimp [M]
    rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hc₂_mem : c₂ ∈ C₂ := by rw [← hc₂]; exact Subgroup.mem_zpowers c₂
  have hc₂_pow : c₂ ^ M = 1 :=
    forall_mem_closure_pow_eq_one (x := v) (y := h₂) hv_M hh₂_M c₂ hc₂_mem
  have hc₂_dvd : orderOf c₂ ∣ M := orderOf_dvd_of_pow_eq_one hc₂_pow
  have hcop_p_M : Nat.Coprime p M := hvcop.mul_right hh₂_cop
  have hcop_p_c₂ : Nat.Coprime p (orderOf c₂) := hcop_p_M.coprime_dvd_right hc₂_dvd
  have hcop_c₁_c₂ : Nat.Coprime (orderOf c₁) (orderOf c₂) :=
    (hcop_p_c₂.pow_left (r + s₁)).coprime_dvd_left hc₁_dvd
  have huZ : u ∈ Subgroup.center G := cyclicizer_subset_center G hu
  have hvZ : v ∈ Subgroup.center G := cyclicizer_subset_center G hv
  have hC₁_cent : C₁ ≤ Subgroup.centralizer ({v, h₂} : Set G) := by
    rw [Subgroup.closure_le]
    intro a ha b hb
    rcases Set.mem_insert_iff.mp ha with hau | ha'
    · rw [hau]
      exact Subgroup.mem_center_iff.mp huZ b
    · rw [Set.mem_singleton_iff.mp ha']
      rcases Set.mem_insert_iff.mp hb with hbv | hb'
      · rw [hbv]
        exact (Subgroup.mem_center_iff.mp hvZ h₁).symm
      · rw [Set.mem_singleton_iff.mp hb']
        exact (Commute.pow_pow_self h k₂ k₁).eq
  have hC₂_cent : C₂ ≤ Subgroup.centralizer ({c₁} : Set G) := by
    rw [Subgroup.closure_le]
    intro b hb a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact (hC₁_cent hc₁_mem b hb).symm
  have hcomm_c : Commute c₁ c₂ := hC₂_cent hc₂_mem c₁ (Set.mem_singleton c₁)
  obtain ⟨hc₁_z, hc₂_z⟩ := mem_zpowers_mul_of_commute_of_coprime hcomm_c hcop_c₁_c₂
  have hC₁_sub : C₁ ≤ Subgroup.zpowers (c₁ * c₂) := by
    rw [← hc₁, Subgroup.zpowers_le]
    exact hc₁_z
  have hC₂_sub : C₂ ≤ Subgroup.zpowers (c₁ * c₂) := by
    rw [← hc₂, Subgroup.zpowers_le]
    exact hc₂_z
  have huv_z : u * v ∈ Subgroup.zpowers (c₁ * c₂) :=
    Subgroup.mul_mem _
      (hC₁_sub (Subgroup.subset_closure (Set.mem_insert u {h₁})))
      (hC₂_sub (Subgroup.subset_closure (Set.mem_insert v {h₂})))
  have hh_z : h ∈ Subgroup.zpowers (c₁ * c₂) := by
    rw [← hprod]
    exact Subgroup.mul_mem _
      (hC₁_sub (Subgroup.subset_closure (Set.mem_insert_of_mem u (Set.mem_singleton h₁))))
      (hC₂_sub (Subgroup.subset_closure (Set.mem_insert_of_mem v (Set.mem_singleton h₂))))
  have hcl_sub : Subgroup.closure ({u * v, h} : Set G) ≤ Subgroup.zpowers (c₁ * c₂) := by
    rw [Subgroup.closure_le]
    intro w hw
    rcases Set.mem_insert_iff.mp hw with hwuv | hw'
    · rw [hwuv]
      exact huv_z
    · rw [Set.mem_singleton_iff.mp hw']
      exact hh_z
  exact Subgroup.isCyclic_of_le hcl_sub

/-- Multiplying any element `b ∈ Cyc(G)` on the left by a $p$-element `a ∈ Cyc(G)` stays in
`Cyc(G)`. -/
private theorem mul_mem_cyclicizer_of_prime_pow_left {G : Type*} [Group G] [Finite G]
    {p r : ℕ} (hp : p.Prime) {a b : G}
    (ha : a ∈ cyclicizer G) (hb : b ∈ cyclicizer G) (har : a ^ (p ^ r) = 1) :
    a * b ∈ cyclicizer G := by
  obtain ⟨k₁, k₂, _, hprod, hb₁_pow, hb₂_cop⟩ := coprime_primary_split hp b
  have hb₁ : b ^ k₁ ∈ cyclicizer G := pow_mem_cyclicizer hb k₁
  have hb₂ : b ^ k₂ ∈ cyclicizer G := pow_mem_cyclicizer hb k₂
  obtain ⟨hab₁_cyc, hab₁_pow⟩ :=
    mul_mem_cyclicizer_of_prime_pow_both hp ha hb₁ har hb₁_pow
  have hfull : (a * (b ^ k₁)) * (b ^ k₂) ∈ cyclicizer G :=
    mul_mem_cyclicizer_of_prime_pow_coprime hp hab₁_cyc hb₂ hab₁_pow hb₂_cop
  rwa [mul_assoc, hprod] at hfull

/-- In every finite group $G$, $\mathrm{Cyc}(G)$ is closed under multiplication. -/
theorem mul_mem_cyclicizer {G : Type*} [Group G] [Finite G]
    {a b : G} (ha : a ∈ cyclicizer G) (hb : b ∈ cyclicizer G) :
    a * b ∈ cyclicizer G := by
  let L := (orderOf a).primeFactors.toList
  have hfold : ∀ l : List ℕ, (∀ p ∈ l, p ∈ L) →
      (l.map (fun p => primaryPart p a)).prod * b ∈ cyclicizer G := by
    intro l hsub
    induction l with
    | nil =>
      simpa using hb
    | cons p tl ih =>
      simp only [List.map_cons, List.prod_cons, mul_assoc]
      have hpL : p ∈ L := hsub p List.mem_cons_self
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hpL)
      have htl : (tl.map (fun q => primaryPart q a)).prod * b ∈ cyclicizer G :=
        ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
      have hpa_cyc : primaryPart p a ∈ cyclicizer G := primaryPart_mem_cyclicizer ha p
      have hpa_pow : (primaryPart p a) ^ (p ^ ((orderOf a).factorization p)) = 1 :=
        primaryPart_pow_ordProj_eq_one hp a
      exact mul_mem_cyclicizer_of_prime_pow_left hp hpa_cyc htl hpa_pow
  have hres := hfold L (fun _ hp => hp)
  rwa [prod_primaryPart_eq_self a] at hres

/-- The **cyclicizer subgroup** $\mathrm{Cyc}(G) \le Z(G)$ of a finite group $G$. -/
def cyclicizerSubgroup (G : Type*) [Group G] [Finite G] : Subgroup G where
  carrier := cyclicizer G
  one_mem' := one_mem_cyclicizer G
  mul_mem' ha hb := mul_mem_cyclicizer ha hb
  inv_mem' ha := inv_mem_cyclicizer ha

theorem coe_cyclicizerSubgroup (G : Type*) [Group G] [Finite G] :
    (cyclicizerSubgroup G : Set G) = cyclicizer G :=
  rfl

theorem cyclicizerSubgroup_le_center (G : Type*) [Group G] [Finite G] :
    cyclicizerSubgroup G ≤ Subgroup.center G :=
  cyclicizer_subset_center G

end CyclicizerSubgroup

/-! ## Exact Dominant Vertex Set and Completeness Criterion for $\mathcal{CyCC}(G)$ -/

section CyCCDominanceAndCompleteness

/-- Element-level cyclic dominance theorem: in any finite group $G$,
$g^G \in \operatorname{DV}(\mathcal{CyCC}(G))$ if and only if $g \in \mathrm{Cyc}(G)$. -/
theorem mem_dominantVertices_cyccGraph_iff_mem_cyclicizer {G : Type*} [Group G] [Finite G]
    (g : G) :
    ConjClasses.mk g ∈ dominantVertices (cyccGraph G) ↔ g ∈ cyclicizer G := by
  constructor
  · intro hdom
    have hdom_ccc : ConjClasses.mk g ∈ dominantVertices (cccGraph G) :=
      dominantVertices_cyccGraph_subset_cccGraph G hdom
    have hgZ : g ∈ Subgroup.center G :=
      (mem_dominantVertices_cccGraph_iff_mem_center g).mp hdom_ccc
    intro h
    obtain ⟨x, hcyc⟩ := (mem_dominantVertices_cyccGraph_iff g).mp hdom h
    have hconj := (isCyclic_closure_pair_conj x⁻¹ g (x * h * x⁻¹)).mpr hcyc
    have hg_fix : x⁻¹ * g * (x⁻¹)⁻¹ = g := by
      have hcomm : g * x = x * g := (Subgroup.mem_center_iff.mp hgZ x).symm
      calc
        x⁻¹ * g * (x⁻¹)⁻¹ = x⁻¹ * (g * x) := by group
        _ = x⁻¹ * (x * g) := by rw [hcomm]
        _ = g := by group
    have hh_fix : x⁻¹ * (x * h * x⁻¹) * (x⁻¹)⁻¹ = h := by group
    rwa [hg_fix, hh_fix] at hconj
  · intro hg
    rw [mem_dominantVertices_cyccGraph_iff]
    intro h
    refine ⟨1, ?_⟩
    have h1 : (1 : G) * h * 1⁻¹ = h := by group
    rw [h1]
    exact hg h

/-- **Exact Cyclic Dominance Theorem**: for every finite group $G$,
$\operatorname{DV}(\mathcal{CyCC}(G)) = \operatorname{Cl}(\mathrm{Cyc}(G))$. -/
theorem dominantVertices_cyccGraph_eq_cyclicizer (G : Type*) [Group G] [Finite G] :
    dominantVertices (cyccGraph G) = ConjClasses.mk '' (cyclicizer G) := by
  ext C
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [mem_dominantVertices_cyccGraph_iff_mem_cyclicizer]
  constructor
  · intro hg
    exact ⟨g, hg, rfl⟩
  · rintro ⟨z, hz, heq⟩
    have hzZ : z ∈ Subgroup.center G := cyclicizer_subset_center G hz
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at heq
    obtain ⟨c, rfl⟩ := heq
    have hcz : c * z * c⁻¹ = z := by
      have hcomm : z * c⁻¹ = c⁻¹ * z := (Subgroup.mem_center_iff.mp hzZ c⁻¹).symm
      rw [mul_assoc, hcomm, ← mul_assoc, mul_inv_cancel, one_mul]
    rwa [hcz]

/-- Cardinality of $\operatorname{DV}(\mathcal{CyCC}(G))$ equals $|\mathrm{Cyc}(G)|$ because every
element of $\mathrm{Cyc}(G) \le Z(G)$ forms a singleton conjugacy class. -/
theorem card_dominantVertices_cyccGraph_eq (G : Type*) [Group G] [Finite G] :
    Nat.card ↥(dominantVertices (cyccGraph G)) = Nat.card ↥(cyclicizerSubgroup G) := by
  have heq : dominantVertices (cyccGraph G) = ConjClasses.mk '' (cyclicizerSubgroup G : Set G) :=
    dominantVertices_cyccGraph_eq_cyclicizer G
  let f : ↥(cyclicizerSubgroup G) → ↥(dominantVertices (cyccGraph G)) :=
    fun z => ⟨ConjClasses.mk z.1, by rw [heq]; exact ⟨z.1, z.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hmk : ConjClasses.mk a.1 = ConjClasses.mk b.1 := Subtype.ext_iff.mp hab
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
      obtain ⟨c, hc⟩ := hmk
      have haZ : a.1 ∈ Subgroup.center G := cyclicizerSubgroup_le_center G a.2
      have hca : c * a.1 * c⁻¹ = a.1 := by
        have hcomm : a.1 * c⁻¹ = c⁻¹ * a.1 := (Subgroup.mem_center_iff.mp haZ c⁻¹).symm
        rw [mul_assoc, hcomm, ← mul_assoc, mul_inv_cancel, one_mul]
      exact Subtype.ext (hca.symm.trans hc)
    · rintro ⟨C, hC⟩
      rw [heq] at hC
      rcases hC with ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- Analogous cardinality formula for $\mathcal{CCC}(G)$:
$|\operatorname{DV}(\mathcal{CCC}(G))| = |Z(G)|$. -/
theorem card_dominantVertices_cccGraph_eq (G : Type*) [Group G] [Finite G] :
    Nat.card ↥(dominantVertices (cccGraph G)) = Nat.card ↥(Subgroup.center G) := by
  have heq : dominantVertices (cccGraph G) = ConjClasses.mk '' (Subgroup.center G : Set G) :=
    dominantVertices_cccGraph_eq_center G
  let f : ↥(Subgroup.center G) → ↥(dominantVertices (cccGraph G)) :=
    fun z => ⟨ConjClasses.mk z.1, by rw [heq]; exact ⟨z.1, z.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hmk : ConjClasses.mk a.1 = ConjClasses.mk b.1 := Subtype.ext_iff.mp hab
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
      obtain ⟨c, hc⟩ := hmk
      have hca : c * a.1 * c⁻¹ = a.1 := by
        have hcomm : a.1 * c⁻¹ = c⁻¹ * a.1 := (Subgroup.mem_center_iff.mp a.2 c⁻¹).symm
        rw [mul_assoc, hcomm, ← mul_assoc, mul_inv_cancel, one_mul]
      exact Subtype.ext (hca.symm.trans hc)
    · rintro ⟨C, hC⟩
      rw [heq] at hC
      rcases hC with ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- **Completeness of $\mathcal{CyCC}(G)$**: for every finite group $G$, $\mathcal{CyCC}(G)$ is
complete if and only if $G$ is cyclic. -/
theorem cyccGraph_complete_iff_isCyclic (G : Type*) [Group G] [Finite G] :
    (∀ C₁ C₂ : ConjClasses G, C₁ ≠ C₂ → (cyccGraph G).Adj C₁ C₂) ↔ IsCyclic G := by
  constructor
  · intro hcomp
    have hall_cyc : ∀ x y : G, IsCyclic ↥(Subgroup.closure ({x, y} : Set G)) := by
      intro x y
      have hdom : ConjClasses.mk x ∈ dominantVertices (cyccGraph G) :=
        fun C hne => hcomp (ConjClasses.mk x) C hne.symm
      exact (mem_dominantVertices_cyccGraph_iff_mem_cyclicizer x).mp hdom y
    let _ : Fintype G := Fintype.ofFinite G
    have hne_univ : (Finset.univ : Finset G).Nonempty := ⟨1, Finset.mem_univ 1⟩
    obtain ⟨x, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun g : G => orderOf g) hne_univ
    rw [isCyclic_iff_exists_zpowers_eq_top]
    refine ⟨x, eq_top_iff.mpr fun y _ => ?_⟩
    have : IsCyclic ↥(Subgroup.closure ({x, y} : Set G)) := hall_cyc x y
    obtain ⟨z, hz⟩ :=
      (Subgroup.isCyclic_iff_exists_zpowers_eq (Subgroup.closure ({x, y} : Set G))).mp this
    have hx_le : Subgroup.zpowers x ≤ Subgroup.zpowers z := by
      rw [hz, Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert x {y})
    have hcard_le : Nat.card ↥(Subgroup.zpowers x) ≤ Nat.card ↥(Subgroup.zpowers z) :=
      Subgroup.card_le_of_le hx_le
    have hcard_ge : Nat.card ↥(Subgroup.zpowers z) ≤ Nat.card ↥(Subgroup.zpowers x) := by
      rw [Nat.card_zpowers, Nat.card_zpowers]
      exact hmax z (Finset.mem_univ z)
    have hzeq : Subgroup.zpowers x = Subgroup.zpowers z :=
      subgroup_eq_of_le_of_card_eq hx_le (le_antisymm hcard_le hcard_ge)
    rw [hzeq, hz]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
  · intro hcyc C₁ C₂ hne
    have : IsCyclic G := hcyc
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C₁
    obtain ⟨b, rfl⟩ := ConjClasses.exists_rep C₂
    rw [cyccGraph_adj_mk_iff]
    refine ⟨hne, 1, ?_⟩
    have h1 : (1 : G) * b * 1⁻¹ = b := by group
    rw [h1]
    infer_instance

end CyCCDominanceAndCompleteness

/-! ## Concrete Order-8 Separation: $Q_8$ vs $D_8$ -/

section Order8Separation

/-- The quaternion group $Q_8$ of order $8$, realized as `↥Q8SubgroupSL2F3`. -/
abbrev Q8Group : Type := ↥Q8SubgroupSL2F3

theorem card_Q8Group : Nat.card Q8Group = 8 :=
  card_Q8SubgroupSL2F3

/-- The central involution $-I = \mathrm{diag}(2, 2) \in Q_8$. -/
def negOneQ8 : Q8Group :=
  ⟨⟨fun i j => if i = j then 2 else 0, by decide⟩, Or.inl (by decide)⟩

theorem q8_elem_dichotomy :
    ∀ h : Q8Group, h = 1 ∨ h = negOneQ8 ∨ h * h = negOneQ8 := by
  decide

theorem q8_center_iff :
    ∀ z : Q8Group, (∀ h : Q8Group, h * z = z * h) ↔ (z = 1 ∨ z = negOneQ8) := by
  decide

theorem negOneQ8_ne_one : negOneQ8 ≠ (1 : Q8Group) := by
  decide

/-- In $Q_8$, the central involution $-1$ lies in $\mathrm{Cyc}(Q_8)$. -/
theorem negOneQ8_mem_cyclicizer : negOneQ8 ∈ cyclicizer Q8Group := by
  intro h
  rcases q8_elem_dichotomy h with rfl | rfl | hh2
  · have hswap := isCyclic_closure_pair_comm (1 : Q8Group) negOneQ8
    exact hswap.mp (isCyclic_closure_one_left negOneQ8)
  · exact isCyclic_closure_self_pair negOneQ8
  · have hle : Subgroup.closure ({negOneQ8, h} : Set Q8Group) ≤ Subgroup.zpowers h := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · rw [← hh2]
        exact Subgroup.mem_zpowers_iff.mpr ⟨2, by simp [sq]⟩
      · rw [Set.mem_singleton_iff.mp hu']
        exact Subgroup.mem_zpowers h
    exact Subgroup.isCyclic_of_le hle

theorem card_center_Q8Group : Nat.card ↥(Subgroup.center Q8Group) = 2 := by
  let S : Finset Q8Group := {1, negOneQ8}
  have hS : S.card = 2 := Finset.card_pair negOneQ8_ne_one.symm
  let f : ↥(Subgroup.center Q8Group) → ↥(S : Set Q8Group) := fun z =>
    ⟨z.1, by
      have hz := (q8_center_iff z.1).mp (Subgroup.mem_center_iff.mp z.2)
      simpa [S] using hz⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (congrArg (fun u : ↥(S : Set Q8Group) => u.1) hab), ?_⟩
    rintro ⟨z, hz⟩
    have hz' : z = 1 ∨ z = negOneQ8 := by simpa [S] using hz
    have hzZ : z ∈ Subgroup.center Q8Group :=
      Subgroup.mem_center_iff.mpr ((q8_center_iff z).mpr hz')
    exact ⟨⟨z, hzZ⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_coe_set_eq, Set.ncard_coe_finset, hS]

theorem cyclicizerSubgroup_Q8Group_eq_center :
    cyclicizerSubgroup Q8Group = Subgroup.center Q8Group := by
  apply le_antisymm (cyclicizerSubgroup_le_center Q8Group)
  intro z hz
  rcases (q8_center_iff z).mp (Subgroup.mem_center_iff.mp hz) with rfl | rfl
  · exact one_mem_cyclicizer Q8Group
  · exact negOneQ8_mem_cyclicizer

/-- In $Q_8$, $|\operatorname{DV}(\mathcal{CyCC}(Q_8))| = 2 =
|\operatorname{DV}(\mathcal{CCC}(Q_8))|$. -/
theorem card_dominantVertices_cyccGraph_Q8Group :
    Nat.card ↥(dominantVertices (cyccGraph Q8Group)) = 2 := by
  rw [card_dominantVertices_cyccGraph_eq, cyclicizerSubgroup_Q8Group_eq_center,
    card_center_Q8Group]

theorem card_dominantVertices_cccGraph_Q8Group :
    Nat.card ↥(dominantVertices (cccGraph Q8Group)) = 2 := by
  rw [card_dominantVertices_cccGraph_eq, card_center_Q8Group]

/-- The $180^\circ$ rotation `(0 2)(1 3)` of the square `Fin 4`. -/
def rot180Perm : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- The dihedral subgroup $D_8 \le S_4$ of symmetries of the square `0 - 1 - 2 - 3`, realized as
the centralizer of `rot180Perm = (0 2)(1 3)`. -/
def D8SubgroupPerm4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | σ * rot180Perm = rot180Perm * σ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b) * rot180Perm = rot180Perm * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := by
    change a⁻¹ * rot180Perm = rot180Perm * a⁻¹
    have h1 : a⁻¹ * (a * rot180Perm) * a⁻¹ = a⁻¹ * (rot180Perm * a) * a⁻¹ := by rw [ha]
    have h2 : rot180Perm * a⁻¹ = a⁻¹ * rot180Perm := by simpa [mul_assoc] using h1
    exact h2.symm

instance instDecidableMemD8SubgroupPerm4 : DecidablePred (· ∈ D8SubgroupPerm4) :=
  fun σ => decEq (σ * rot180Perm) (rot180Perm * σ)

/-- The dihedral group $D_8$ of order $8$. -/
abbrev D8Group : Type := ↥D8SubgroupPerm4

theorem fintypeCard_D8Group : Fintype.card D8Group = 8 := by
  decide

theorem card_D8Group : Nat.card D8Group = 8 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_D8Group]

theorem not_isMulCommutative_D8Group : ¬ IsMulCommutative D8Group := by
  intro hcomm
  have hex : ∃ a b : D8Group, a * b ≠ b * a := by decide
  rcases hex with ⟨a, b, hne⟩
  exact hne (hcomm.is_comm.comm a b)

/-- Central involution `rot180Perm = (0 2)(1 3)` in $D_8$. -/
def negOneD8 : D8Group :=
  ⟨rot180Perm, rfl⟩

/-- Non-central reflection `(0 2)` in $D_8$. -/
def reflD8 : D8Group :=
  ⟨Equiv.swap 0 2, by decide⟩

theorem d8_center_iff :
    ∀ z : D8Group, (∀ h : D8Group, h * z = z * h) ↔ (z = 1 ∨ z = negOneD8) := by
  decide

theorem negOneD8_ne_one : negOneD8 ≠ (1 : D8Group) := by
  decide

theorem reflD8_ne_one : reflD8 ≠ (1 : D8Group) := by
  decide

theorem reflD8_ne_negOneD8 : reflD8 ≠ negOneD8 := by
  decide

theorem negOneD8_sq : negOneD8 ^ 2 = 1 := by
  rw [sq]
  decide

theorem reflD8_sq : reflD8 ^ 2 = 1 := by
  rw [sq]
  decide

theorem card_center_D8Group : Nat.card ↥(Subgroup.center D8Group) = 2 := by
  let S : Finset D8Group := {1, negOneD8}
  have hS : S.card = 2 := Finset.card_pair negOneD8_ne_one.symm
  let f : ↥(Subgroup.center D8Group) → ↥(S : Set D8Group) := fun z =>
    ⟨z.1, by
      have hz := (d8_center_iff z.1).mp (Subgroup.mem_center_iff.mp z.2)
      simpa [S] using hz⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (congrArg (fun u : ↥(S : Set D8Group) => u.1) hab), ?_⟩
    rintro ⟨z, hz⟩
    have hz' : z = 1 ∨ z = negOneD8 := by simpa [S] using hz
    have hzZ : z ∈ Subgroup.center D8Group :=
      Subgroup.mem_center_iff.mpr ((d8_center_iff z).mpr hz')
    exact ⟨⟨z, hzZ⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_coe_set_eq, Set.ncard_coe_finset, hS]

/-- Unlike in $Q_8$, the central involution $z \in Z(D_8)$ does **not** belong to
$\mathrm{Cyc}(D_8)$ because $\langle z, s \rangle \cong V_4$ has three elements satisfying
$u^2 = 1$. -/
theorem negOneD8_notMem_cyclicizer : negOneD8 ∉ cyclicizer D8Group := by
  intro hcyc_all
  let K : Subgroup D8Group := Subgroup.closure ({negOneD8, reflD8} : Set D8Group)
  have : IsCyclic ↥K := hcyc_all reflD8
  let _ : Fintype ↥K := Fintype.ofFinite ↥K
  let k1 : ↥K := 1
  let kz : ↥K := ⟨negOneD8, Subgroup.subset_closure (Set.mem_insert negOneD8 {reflD8})⟩
  let ks : ↥K :=
    ⟨reflD8, Subgroup.subset_closure (Set.mem_insert_of_mem negOneD8 (Set.mem_singleton reflD8))⟩
  let T3 : Finset ↥K := {k1, kz, ks}
  have hne_1z : k1 ≠ kz := fun h => negOneD8_ne_one (congrArg Subtype.val h).symm
  have hne_1s : k1 ≠ ks := fun h => reflD8_ne_one (congrArg Subtype.val h).symm
  have hne_zs : kz ≠ ks := fun h => reflD8_ne_negOneD8 (congrArg Subtype.val h).symm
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
      · exact Subtype.ext negOneD8_sq
      · rw [Finset.mem_singleton.mp ha'']
        exact Subtype.ext reflD8_sq
  have hle2 : (Finset.univ.filter (fun a : ↥K => a ^ 2 = 1)).card ≤ 2 :=
    IsCyclic.card_pow_eq_one_le (by norm_num : 0 < 2)
  have h3_le_2 : 3 ≤ 2 :=
    calc
      3 = T3.card := hT3_card.symm
      _ ≤ (Finset.univ.filter (fun a : ↥K => a ^ 2 = 1)).card := Finset.card_le_card hT3_sub
      _ ≤ 2 := hle2
  norm_num at h3_le_2

theorem cyclicizerSubgroup_D8Group_eq_bot : cyclicizerSubgroup D8Group = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hzZ : z ∈ Subgroup.center D8Group := cyclicizerSubgroup_le_center D8Group hz
  rcases (d8_center_iff z).mp (Subgroup.mem_center_iff.mp hzZ) with rfl | rfl
  · exact Subgroup.one_mem ⊥
  · exact False.elim (negOneD8_notMem_cyclicizer hz)

/-- In $D_8$, $|\operatorname{DV}(\mathcal{CyCC}(D_8))| = 1 < 2 =
|\operatorname{DV}(\mathcal{CCC}(D_8))|$. -/
theorem card_dominantVertices_cyccGraph_D8Group :
    Nat.card ↥(dominantVertices (cyccGraph D8Group)) = 1 := by
  rw [card_dominantVertices_cyccGraph_eq, cyclicizerSubgroup_D8Group_eq_bot]
  exact Subgroup.card_bot

theorem card_dominantVertices_cccGraph_D8Group :
    Nat.card ↥(dominantVertices (cccGraph D8Group)) = 2 := by
  rw [card_dominantVertices_cccGraph_eq, card_center_D8Group]

end Order8Separation

end NilpotentConjugacyDominance
