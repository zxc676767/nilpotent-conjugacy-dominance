module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Conjugacy Class Graphs, Jordan's Lemma, and Baseline Dominance

This module formalizes the conjugacy class graphs of a group `G` from Section 1 and Section 2 of
Cameron, Jannat, Nath, and Sharafdini (*Expositiones Mathematicae* **42**(4) (2024), 125585):

* `cyccGraph G`: the cyclic conjugacy class graph $\mathcal{CyCC}(G)$.
* `cccGraph G`: the commuting conjugacy class graph $\mathcal{CCC}(G)$.
* `nccGraph G`: the nilpotent conjugacy class graph $\mathcal{NCC}(G)$.
* `dominantVertices Γ`: the set $DV(\Gamma)$ of vertices adjacent to every other vertex of $\Gamma$.
* `jordan_union_conjugates`: Jordan's theorem that no proper subgroup of a finite group meets
  every conjugacy class.
* `dominantVertices_cccGraph_eq_center`: Proposition 2.6 of Cameron et al., establishing
  $DV(\mathcal{CCC}(G)) = \operatorname{Cl}(Z(G))$.
* `hypercentre G` and `baerNilRadical G`: the upper-central hypercentre $Z_\infty(G)$ and the
  pairwise-nilpotent Baer set $\operatorname{Nil}(G)$, together with
  $\operatorname{Cl}(Z_\infty(G)) \subseteq \operatorname{Cl}(\operatorname{Nil}(G)) \subseteq
   DV(\mathcal{NCC}(G))$.
-/

@[expose] public section

namespace NilpotentConjugacyDominance

open commutatorElement Subgroup

/-! ## Two-generator subgroup commutativity and conjugation transport -/

section ClosureLemmas

variable {G : Type*} [Group G]

/-- Two elements `x, y : G` commute if and only if the subgroup `⟨x, y⟩` they generate is
commutative (`IsMulCommutative`). -/
theorem commute_iff_isMulCommutative_closure (x y : G) :
    Commute x y ↔ IsMulCommutative ↥(Subgroup.closure ({x, y} : Set G)) := by
  constructor
  · intro hxy
    have hle : Subgroup.closure ({x, y} : Set G) ≤
        Subgroup.centralizer (Subgroup.closure ({x, y} : Set G) : Set G) := by
      rw [Subgroup.closure_le]
      intro a ha b hb
      have ha' : a = x ∨ a = y := by simpa using ha
      have hcent : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.centralizer ({a} : Set G) := by
        rw [Subgroup.closure_le]
        intro c hc d hd
        have hc' : c = x ∨ c = y := by simpa using hc
        have hd' : d = a := by simpa using hd
        subst hd'
        rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
        · rfl
        · exact hxy.eq
        · exact hxy.symm.eq
        · rfl
      exact (hcent hb a (Set.mem_singleton a)).symm
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ?_⟩⟩
    change a * b = b * a
    exact hle hb a ha
  · intro hcomm
    have hx : x ∈ Subgroup.closure ({x, y} : Set G) :=
      Subgroup.subset_closure (Set.mem_insert x {y})
    have hy : y ∈ Subgroup.closure ({x, y} : Set G) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
    have heq := hcomm.is_comm.comm
      (⟨x, hx⟩ : ↥(Subgroup.closure ({x, y} : Set G))) ⟨y, hy⟩
    simpa [Commute, SemiconjBy] using congrArg Subtype.val heq

/-- Conjugation by `z : G` induces a multiplicative isomorphism between `⟨x, y⟩` and
`⟨z * x * z⁻¹, z * y * z⁻¹⟩`. -/
def closurePairConjEquiv (z x y : G) :
    ↥(Subgroup.closure ({x, y} : Set G)) ≃*
      ↥(Subgroup.closure ({z * x * z⁻¹, z * y * z⁻¹} : Set G)) := by
  let e : G ≃* G := MulAut.conj z
  have himg : (Subgroup.closure ({x, y} : Set G)).map e.toMonoidHom =
      Subgroup.closure ({z * x * z⁻¹, z * y * z⁻¹} : Set G) := by
    rw [MonoidHom.map_closure]
    congr 1
    ext u
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr rfl, rfl⟩
  exact (e.subgroupMap (Subgroup.closure ({x, y} : Set G))).trans (MulEquiv.subgroupCongr himg)

/-- Swapping the order of generators `{x, y}` vs `{y, x}` gives the identical subgroup and hence
a canonical multiplicative equivalence. -/
def closurePairSwapEquiv (x y : G) :
    ↥(Subgroup.closure ({x, y} : Set G)) ≃*
      ↥(Subgroup.closure ({y, x} : Set G)) :=
  MulEquiv.subgroupCongr (by rw [Set.pair_comm])

theorem isCyclic_closure_pair_comm (x y : G) :
    IsCyclic ↥(Subgroup.closure ({x, y} : Set G)) ↔
      IsCyclic ↥(Subgroup.closure ({y, x} : Set G)) :=
  (closurePairSwapEquiv x y).isCyclic

theorem isNilpotent_closure_pair_comm (x y : G) :
    Group.IsNilpotent ↥(Subgroup.closure ({x, y} : Set G)) ↔
      Group.IsNilpotent ↥(Subgroup.closure ({y, x} : Set G)) :=
  Group.isNilpotent_congr (closurePairSwapEquiv x y)

theorem isCyclic_closure_pair_conj (z x y : G) :
    IsCyclic ↥(Subgroup.closure ({z * x * z⁻¹, z * y * z⁻¹} : Set G)) ↔
      IsCyclic ↥(Subgroup.closure ({x, y} : Set G)) :=
  (closurePairConjEquiv z x y).isCyclic.symm

theorem isNilpotent_closure_pair_conj (z x y : G) :
    Group.IsNilpotent ↥(Subgroup.closure ({z * x * z⁻¹, z * y * z⁻¹} : Set G)) ↔
      Group.IsNilpotent ↥(Subgroup.closure ({x, y} : Set G)) :=
  (Group.isNilpotent_congr (closurePairConjEquiv z x y)).symm

theorem closure_one_left_eq_zpowers (y : G) :
    Subgroup.closure ({(1 : G), y} : Set G) = Subgroup.zpowers y := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hy
    · exact Subgroup.one_mem _
    · rw [Set.mem_singleton_iff.mp hy]
      exact Subgroup.mem_zpowers y
  · rw [Subgroup.zpowers_le]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem 1 (Set.mem_singleton y))

theorem closure_self_pair_eq_zpowers (g : G) :
    Subgroup.closure ({g, g} : Set G) = Subgroup.zpowers g := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with hu_eq | hu'
    · rw [hu_eq]
      exact Subgroup.mem_zpowers g
    · rw [Set.mem_singleton_iff.mp hu']
      exact Subgroup.mem_zpowers g
  · rw [Subgroup.zpowers_le]
    exact Subgroup.subset_closure (Set.mem_insert g {g})

theorem isCyclic_closure_one_left (y : G) :
    IsCyclic ↥(Subgroup.closure ({(1 : G), y} : Set G)) := by
  have e : ↥(Subgroup.closure ({(1 : G), y} : Set G)) ≃* ↥(Subgroup.zpowers y) :=
    MulEquiv.subgroupCongr (closure_one_left_eq_zpowers y)
  exact e.isCyclic.mpr inferInstance

theorem isCyclic_closure_self_pair (g : G) :
    IsCyclic ↥(Subgroup.closure ({g, g} : Set G)) := by
  have e : ↥(Subgroup.closure ({g, g} : Set G)) ≃* ↥(Subgroup.zpowers g) :=
    MulEquiv.subgroupCongr (closure_self_pair_eq_zpowers g)
  exact e.isCyclic.mpr inferInstance

theorem isNilpotent_closure_self_pair (g : G) :
    Group.IsNilpotent ↥(Subgroup.closure ({g, g} : Set G)) := by
  have : IsCyclic ↥(Subgroup.closure ({g, g} : Set G)) := isCyclic_closure_self_pair g
  infer_instance

end ClosureLemmas

/-! ## Conjugacy Class Graphs and Hierarchy `(2)` -/

section Graphs

/-- The cyclic conjugacy class graph $\mathcal{CyCC}(G)$ on `ConjClasses G`. -/
def cyccGraph (G : Type*) [Group G] : SimpleGraph (ConjClasses G) where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ x ∈ C₁.carrier, ∃ y ∈ C₂.carrier,
      IsCyclic ↥(Subgroup.closure ({x, y} : Set G))
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hcyc⟩ =>
    ⟨hne.symm, y, hy, x, hx, (isCyclic_closure_pair_comm x y).mp hcyc⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The commuting conjugacy class graph $\mathcal{CCC}(G)$ on `ConjClasses G`. -/
def cccGraph (G : Type*) [Group G] : SimpleGraph (ConjClasses G) where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ x ∈ C₁.carrier, ∃ y ∈ C₂.carrier, Commute x y
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hcomm⟩ =>
    ⟨hne.symm, y, hy, x, hx, hcomm.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The nilpotent conjugacy class graph $\mathcal{NCC}(G)$ on `ConjClasses G`. -/
def nccGraph (G : Type*) [Group G] : SimpleGraph (ConjClasses G) where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ x ∈ C₁.carrier, ∃ y ∈ C₂.carrier,
      Group.IsNilpotent ↥(Subgroup.closure ({x, y} : Set G))
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hnil⟩ =>
    ⟨hne.symm, y, hy, x, hx, (isNilpotent_closure_pair_comm x y).mp hnil⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The first inclusion in hierarchy `(2)`: $\mathcal{CyCC}(G) \subseteq \mathcal{CCC}(G)$. -/
theorem cyccGraph_le_cccGraph (G : Type*) [Group G] : cyccGraph G ≤ cccGraph G := by
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hcyc⟩
  have : IsCyclic ↥(Subgroup.closure ({x, y} : Set G)) := hcyc
  exact ⟨hne, x, hx, y, hy, (commute_iff_isMulCommutative_closure x y).mpr inferInstance⟩

/-- The second inclusion in hierarchy `(2)`: $\mathcal{CCC}(G) \subseteq \mathcal{NCC}(G)$. -/
theorem cccGraph_le_nccGraph (G : Type*) [Group G] : cccGraph G ≤ nccGraph G := by
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hcomm⟩
  have : IsMulCommutative ↥(Subgroup.closure ({x, y} : Set G)) :=
    (commute_iff_isMulCommutative_closure x y).mp hcomm
  exact ⟨hne, x, hx, y, hy, CommGroup.isNilpotent⟩

/-- The set $DV(\Gamma)$ of dominant vertices of a simple graph $\Gamma$: vertices adjacent to
all other vertices. -/
def dominantVertices {V : Type*} (Γ : SimpleGraph V) : Set V :=
  {v : V | ∀ w : V, w ≠ v → Γ.Adj v w}

theorem dominantVertices_mono {V : Type*} {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) :
    dominantVertices Γ₁ ⊆ dominantVertices Γ₂ :=
  fun _ hv w hw => h (hv w hw)

theorem dominantVertices_cyccGraph_subset_cccGraph (G : Type*) [Group G] :
    dominantVertices (cyccGraph G) ⊆ dominantVertices (cccGraph G) :=
  dominantVertices_mono (cyccGraph_le_cccGraph G)

theorem dominantVertices_cccGraph_subset_nccGraph (G : Type*) [Group G] :
    dominantVertices (cccGraph G) ⊆ dominantVertices (nccGraph G) :=
  dominantVertices_mono (cccGraph_le_nccGraph G)

/-- The identity conjugacy class `1^G` is always dominant in $\mathcal{CyCC}(G)$. -/
theorem one_mem_dominantVertices_cyccGraph (G : Type*) [Group G] :
    ConjClasses.mk (1 : G) ∈ dominantVertices (cyccGraph G) := by
  intro C hC
  obtain ⟨y, rfl⟩ := ConjClasses.exists_rep C
  exact ⟨hC.symm, 1, ConjClasses.mem_carrier_mk, y, ConjClasses.mem_carrier_mk,
    isCyclic_closure_one_left y⟩

theorem one_mem_dominantVertices_cccGraph (G : Type*) [Group G] :
    ConjClasses.mk (1 : G) ∈ dominantVertices (cccGraph G) :=
  dominantVertices_cyccGraph_subset_cccGraph G (one_mem_dominantVertices_cyccGraph G)

theorem one_mem_dominantVertices_nccGraph (G : Type*) [Group G] :
    ConjClasses.mk (1 : G) ∈ dominantVertices (nccGraph G) :=
  dominantVertices_cccGraph_subset_nccGraph G (one_mem_dominantVertices_cccGraph G)

end Graphs

/-! ## Conjugation-Invariance Lemmas (Cameron et al., Section 2) -/

section ConjugationInvariance

variable {G : Type*} [Group G]

/-- Edge-level conjugation invariance for $\mathcal{CyCC}(G)$. -/
theorem cyccGraph_adj_mk_iff (g h : G) :
    (cyccGraph G).Adj (ConjClasses.mk g) (ConjClasses.mk h) ↔
      ConjClasses.mk g ≠ ConjClasses.mk h ∧
        ∃ x : G, IsCyclic ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := by
  constructor
  · rintro ⟨hne, g', hg', h', hh', hcyc⟩
    have hg'' : IsConj g g' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hg')).symm
    have hh'' : IsConj h h' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hh')).symm
    obtain ⟨u, hu⟩ := isConj_iff.mp hg''
    obtain ⟨v, hv⟩ := isConj_iff.mp hh''
    subst hu hv
    refine ⟨hne, u⁻¹ * v, ?_⟩
    have hconj := (isCyclic_closure_pair_conj u⁻¹ (u * g * u⁻¹) (v * h * v⁻¹)).mpr hcyc
    have heq1 : u⁻¹ * (u * g * u⁻¹) * (u⁻¹)⁻¹ = g := by group
    have heq2 : u⁻¹ * (v * h * v⁻¹) * (u⁻¹)⁻¹ = (u⁻¹ * v) * h * (u⁻¹ * v)⁻¹ := by group
    rwa [heq1, heq2] at hconj
  · rintro ⟨hne, x, hcyc⟩
    refine ⟨hne, g, ConjClasses.mem_carrier_mk, x * h * x⁻¹, ?_, hcyc⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨x⁻¹, by group⟩

/-- Edge-level conjugation invariance for $\mathcal{CCC}(G)$. -/
theorem cccGraph_adj_mk_iff (g h : G) :
    (cccGraph G).Adj (ConjClasses.mk g) (ConjClasses.mk h) ↔
      ConjClasses.mk g ≠ ConjClasses.mk h ∧
        ∃ x : G, Commute g (x * h * x⁻¹) := by
  constructor
  · rintro ⟨hne, g', hg', h', hh', hcomm⟩
    have hg'' : IsConj g g' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hg')).symm
    have hh'' : IsConj h h' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hh')).symm
    obtain ⟨u, hu⟩ := isConj_iff.mp hg''
    obtain ⟨v, hv⟩ := isConj_iff.mp hh''
    subst hu hv
    refine ⟨hne, u⁻¹ * v, ?_⟩
    rw [Commute, SemiconjBy]
    calc
      g * ((u⁻¹ * v) * h * (u⁻¹ * v)⁻¹)
          = u⁻¹ * ((u * g * u⁻¹) * (v * h * v⁻¹)) * u := by group
      _ = u⁻¹ * ((v * h * v⁻¹) * (u * g * u⁻¹)) * u := by rw [hcomm.eq]
      _ = ((u⁻¹ * v) * h * (u⁻¹ * v)⁻¹) * g := by group
  · rintro ⟨hne, x, hcomm⟩
    refine ⟨hne, g, ConjClasses.mem_carrier_mk, x * h * x⁻¹, ?_, hcomm⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨x⁻¹, by group⟩

/-- Edge-level conjugation invariance for $\mathcal{NCC}(G)$. -/
theorem nccGraph_adj_mk_iff (g h : G) :
    (nccGraph G).Adj (ConjClasses.mk g) (ConjClasses.mk h) ↔
      ConjClasses.mk g ≠ ConjClasses.mk h ∧
        ∃ x : G, Group.IsNilpotent ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := by
  constructor
  · rintro ⟨hne, g', hg', h', hh', hnil⟩
    have hg'' : IsConj g g' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hg')).symm
    have hh'' : IsConj h h' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hh')).symm
    obtain ⟨u, hu⟩ := isConj_iff.mp hg''
    obtain ⟨v, hv⟩ := isConj_iff.mp hh''
    subst hu hv
    refine ⟨hne, u⁻¹ * v, ?_⟩
    have hconj := (isNilpotent_closure_pair_conj u⁻¹ (u * g * u⁻¹) (v * h * v⁻¹)).mpr hnil
    have heq1 : u⁻¹ * (u * g * u⁻¹) * (u⁻¹)⁻¹ = g := by group
    have heq2 : u⁻¹ * (v * h * v⁻¹) * (u⁻¹)⁻¹ = (u⁻¹ * v) * h * (u⁻¹ * v)⁻¹ := by group
    rwa [heq1, heq2] at hconj
  · rintro ⟨hne, x, hnil⟩
    refine ⟨hne, g, ConjClasses.mem_carrier_mk, x * h * x⁻¹, ?_, hnil⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨x⁻¹, by group⟩

/-- Exact element-level characterization of $g^G \in DV(\mathcal{CyCC}(G))$. -/
theorem mem_dominantVertices_cyccGraph_iff (g : G) :
    ConjClasses.mk g ∈ dominantVertices (cyccGraph G) ↔
      ∀ h : G, ∃ x : G, IsCyclic ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := by
  constructor
  · intro hdom h
    by_cases heq : ConjClasses.mk h = ConjClasses.mk g
    · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm)
      subst hc
      refine ⟨c⁻¹, ?_⟩
      have hsimp : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
      rw [hsimp]
      exact isCyclic_closure_self_pair g
    · exact ((cyccGraph_adj_mk_iff g h).mp (hdom (ConjClasses.mk h) heq)).2
  · intro hall C hne
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C
    exact (cyccGraph_adj_mk_iff g h).mpr ⟨hne.symm, hall h⟩

/-- Exact element-level characterization of $g^G \in DV(\mathcal{CCC}(G))$. -/
theorem mem_dominantVertices_cccGraph_iff (g : G) :
    ConjClasses.mk g ∈ dominantVertices (cccGraph G) ↔
      ∀ h : G, ∃ x : G, Commute g (x * h * x⁻¹) := by
  constructor
  · intro hdom h
    by_cases heq : ConjClasses.mk h = ConjClasses.mk g
    · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm)
      subst hc
      refine ⟨c⁻¹, ?_⟩
      have hsimp : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
      rw [hsimp]
    · exact ((cccGraph_adj_mk_iff g h).mp (hdom (ConjClasses.mk h) heq)).2
  · intro hall C hne
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C
    exact (cccGraph_adj_mk_iff g h).mpr ⟨hne.symm, hall h⟩

/-- Exact element-level characterization of $g^G \in DV(\mathcal{NCC}(G))$. -/
theorem mem_dominantVertices_nccGraph_iff (g : G) :
    ConjClasses.mk g ∈ dominantVertices (nccGraph G) ↔
      ∀ h : G, ∃ x : G, Group.IsNilpotent ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := by
  constructor
  · intro hdom h
    by_cases heq : ConjClasses.mk h = ConjClasses.mk g
    · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm)
      subst hc
      refine ⟨c⁻¹, ?_⟩
      have hsimp : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
      rw [hsimp]
      exact isNilpotent_closure_self_pair g
    · exact ((nccGraph_adj_mk_iff g h).mp (hdom (ConjClasses.mk h) heq)).2
  · intro hall C hne
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C
    exact (nccGraph_adj_mk_iff g h).mpr ⟨hne.symm, hall h⟩

end ConjugationInvariance

/-! ## Jordan's Union-of-Conjugates Lemma and Proposition 2.6 of Cameron et al. -/

section JordanAndCCC

/-- **Jordan's Union-of-Conjugates Lemma**: if a subgroup `H` of a finite group `G` meets every
conjugacy class of `G`, then `H = ⊤`. -/
theorem jordan_union_conjugates {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hcover : ∀ g : G, ∃ x : G, x * g * x⁻¹ ∈ H) : H = ⊤ := by
  classical
  cases nonempty_fintype G
  let Q := G ⧸ H
  let rep : Q → G := Quotient.out
  let piece : Q → Finset G := fun q =>
    (Finset.univ.image (fun h : H => rep q * (h : G) * (rep q)⁻¹)).erase 1
  have hpiece_le : ∀ q : Q, (piece q).card ≤ Fintype.card H - 1 := by
    intro q
    let S := Finset.univ.image (fun h : H => rep q * (h : G) * (rep q)⁻¹)
    have h1 : (1 : G) ∈ S := by
      refine Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩
      simp
    have hS : S.card = Fintype.card H := by
      refine Finset.card_image_of_injective _ ?_
      intro a b hab
      dsimp only at hab
      ext
      calc
        (a : G) = (rep q)⁻¹ * (rep q * (a : G) * (rep q)⁻¹) * rep q := by group
        _ = (rep q)⁻¹ * (rep q * (b : G) * (rep q)⁻¹) * rep q := by rw [hab]
        _ = (b : G) := by group
    have herase : (S.erase 1).card = Fintype.card H - 1 := by
      rw [Finset.card_erase_of_mem h1, hS]
    exact herase.le
  have huniv : (Finset.univ.erase (1 : G)) ⊆ Finset.univ.biUnion piece := by
    intro g hg
    have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
    obtain ⟨x, hx⟩ := hcover g
    let q : Q := QuotientGroup.mk (x⁻¹)
    have hq_rel : QuotientGroup.mk (rep q) = (QuotientGroup.mk (x⁻¹) : G ⧸ H) :=
      Quotient.out_eq q
    rw [QuotientGroup.eq] at hq_rel
    let u : G := (rep q)⁻¹ * x⁻¹
    have hu : u ∈ H := hq_rel
    have hxinv : x⁻¹ = rep q * u := by simp [u]
    have hx_eq : x = u⁻¹ * (rep q)⁻¹ := by
      calc
        x = (x⁻¹)⁻¹ := (inv_inv x).symm
        _ = (rep q * u)⁻¹ := by rw [hxinv]
        _ = u⁻¹ * (rep q)⁻¹ := mul_inv_rev (rep q) u
    have hmemH : u * (x * g * x⁻¹) * u⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hu hx) (H.inv_mem hu)
    have hval : rep q * (u * (x * g * x⁻¹) * u⁻¹) * (rep q)⁻¹ = g := by
      rw [hx_eq]
      group
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, ?_⟩
    refine Finset.mem_erase.mpr ⟨hg1, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨u * (x * g * x⁻¹) * u⁻¹, hmemH⟩, Finset.mem_univ _, hval⟩
  have hcard_G : Fintype.card G - 1 ≤ Fintype.card Q * (Fintype.card H - 1) := by
    calc
      Fintype.card G - 1 = (Finset.univ.erase (1 : G)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ]
      _ ≤ (Finset.univ.biUnion piece).card := Finset.card_le_card huniv
      _ ≤ ∑ q : Q, (piece q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : Q, (Fintype.card H - 1) := Finset.sum_le_sum (fun q _ => hpiece_le q)
      _ = Fintype.card Q * (Fintype.card H - 1) := by simp
  have hlag : Fintype.card G = Fintype.card Q * Fintype.card H := by
    simpa [Q, Nat.card_eq_fintype_card] using Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hQpos : 1 ≤ Fintype.card Q := Fintype.card_pos
  have hQ_le_G : Fintype.card Q ≤ Fintype.card G := by
    rw [hlag]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hineq : Fintype.card G - 1 ≤ Fintype.card G - Fintype.card Q := by
    have hmul_sub : Fintype.card Q * (Fintype.card H - 1) =
        Fintype.card Q * Fintype.card H - Fintype.card Q := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hmul_sub, ← hlag] at hcard_G
    exact hcard_G
  have hQ1 : Fintype.card Q = 1 := by omega
  have hcard_eq : Nat.card H = Nat.card G := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hlag, hQ1, one_mul]
  exact Subgroup.eq_top_of_card_eq H hcard_eq

/-- Element-level form of **Proposition 2.6 of Cameron et al.**: in a finite group `G`,
`g^G ∈ DV(CCC(G))` if and only if `g ∈ Z(G)`. -/
theorem mem_dominantVertices_cccGraph_iff_mem_center {G : Type*} [Group G] [Finite G] (g : G) :
    ConjClasses.mk g ∈ dominantVertices (cccGraph G) ↔ g ∈ Subgroup.center G := by
  rw [mem_dominantVertices_cccGraph_iff]
  constructor
  · intro hdom
    let H : Subgroup G := Subgroup.centralizer ({g} : Set G)
    have hcover : ∀ h : G, ∃ x : G, x * h * x⁻¹ ∈ H := by
      intro h
      obtain ⟨x, hx⟩ := hdom h
      refine ⟨x, ?_⟩
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hx.eq
    have htop : H = ⊤ := jordan_union_conjugates H hcover
    rw [Subgroup.mem_center_iff]
    intro h
    have hh : h ∈ H := by rw [htop]; trivial
    exact (hh g (Set.mem_singleton g)).symm
  · intro hg h
    refine ⟨1, ?_⟩
    simpa [Commute, SemiconjBy] using (Subgroup.mem_center_iff.mp hg h).symm

/-- **Proposition 2.6 of Cameron et al.**: the set of dominant vertices of $\mathcal{CCC}(G)$ is
precisely the set $\operatorname{Cl}(Z(G))$ of central conjugacy classes. -/
theorem dominantVertices_cccGraph_eq_center (G : Type*) [Group G] [Finite G] :
    dominantVertices (cccGraph G) = ConjClasses.mk '' (Subgroup.center G : Set G) := by
  ext C
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [mem_dominantVertices_cccGraph_iff_mem_center]
  constructor
  · intro hg
    exact ⟨g, hg, rfl⟩
  · rintro ⟨z, hz, heq⟩
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at heq
    obtain ⟨c, rfl⟩ := heq
    have hcz : c * z * c⁻¹ = z := by
      have hcomm : z * c⁻¹ = c⁻¹ * z := (Subgroup.mem_center_iff.mp hz c⁻¹).symm
      rw [mul_assoc, hcomm, ← mul_assoc, mul_inv_cancel, one_mul]
    rwa [hcz]

/-- **Theorem 2.3(a) of Cameron et al.**: $\mathcal{CCC}(G)$ is complete if and only if $G$ is
commutative. -/
theorem cccGraph_complete_iff_isMulCommutative (G : Type*) [Group G] [Finite G] :
    (∀ C₁ C₂ : ConjClasses G, C₁ ≠ C₂ → (cccGraph G).Adj C₁ C₂) ↔ IsMulCommutative G := by
  constructor
  · intro hcomp
    refine ⟨⟨fun a b => ?_⟩⟩
    have hdom : ConjClasses.mk a ∈ dominantVertices (cccGraph G) :=
      fun C hne => hcomp (ConjClasses.mk a) C hne.symm
    have ha : a ∈ Subgroup.center G :=
      (mem_dominantVertices_cccGraph_iff_mem_center a).mp hdom
    exact (Subgroup.mem_center_iff.mp ha b).symm
  · intro hcomm C₁ C₂ hne
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C₁
    obtain ⟨b, rfl⟩ := ConjClasses.exists_rep C₂
    have ha : a ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro x
      exact hcomm.is_comm.comm x a
    exact ((mem_dominantVertices_cccGraph_iff_mem_center a).mpr ha) (ConjClasses.mk b) hne.symm

end JordanAndCCC

/-! ## The Hypercentre $Z_\infty(G)$ and Baer Pairwise-Nilpotent Set $\operatorname{Nil}(G)$ -/

section Hypercentre

variable (G : Type*) [Group G]

/-- The **hypercentre** $Z_\infty(G) = \bigcup_{n \ge 0} Z_n(G)$ of a group `G`, defined as the
join (`iSup`) of all terms `Subgroup.upperCentralSeries G n` of the upper central series. -/
def hypercentre : Subgroup G :=
  ⨆ n : ℕ, Subgroup.upperCentralSeries G n

/-- The **Baer pairwise-nilpotent set** $\operatorname{Nil}(G) :=
\{g \in G : \langle g, h \rangle \text{ is nilpotent for all } h \in G\}$ (Cameron et al.,
Section 4). -/
def baerNilRadical : Set G :=
  {g : G | ∀ h : G, Group.IsNilpotent ↥(Subgroup.closure ({g, h} : Set G))}

variable {G}

theorem one_mem_baerNilRadical : (1 : G) ∈ baerNilRadical G := by
  intro h
  have : IsCyclic ↥(Subgroup.closure ({(1 : G), h} : Set G)) := isCyclic_closure_one_left h
  infer_instance

theorem mem_hypercentre_iff_exists_upperCentralSeries (g : G) :
    g ∈ hypercentre G ↔ ∃ n : ℕ, g ∈ Subgroup.upperCentralSeries G n := by
  rw [hypercentre]
  exact Subgroup.mem_iSup_of_directed (Subgroup.upperCentralSeries_mono G).directed_le

/-- Intersecting the ambient `k`-th upper central series term $Z_k(G)$ with any subgroup `K ≤ G`
lands inside $Z_k(K)$. -/
theorem comap_subtype_upperCentralSeries_le (K : Subgroup G) (k : ℕ) :
    (Subgroup.upperCentralSeries G k).comap K.subtype ≤ Subgroup.upperCentralSeries K k := by
  induction k with
  | zero =>
    intro x hx
    simp only [Subgroup.upperCentralSeries_zero, Subgroup.mem_comap, Subgroup.coe_subtype,
      Subgroup.mem_bot] at hx ⊢
    exact Subtype.ext hx
  | succ k ih =>
    intro x hx
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    apply ih
    simp only [Subgroup.mem_comap, Subgroup.coe_subtype] at hx ⊢
    rw [Subgroup.mem_upperCentralSeries_succ_iff] at hx
    simpa [commutatorElement_def] using hx (y : G)

/-- Every element `g ∈ Z_n(G)` generates a nilpotent subgroup (of class at most `n + 1`) with
every element `h : G`. -/
theorem isNilpotent_closure_of_mem_upperCentralSeries {n : ℕ} {g : G}
    (hg : g ∈ Subgroup.upperCentralSeries G n) (h : G) :
    Group.IsNilpotent ↥(Subgroup.closure ({g, h} : Set G)) := by
  let K : Subgroup G := Subgroup.closure ({g, h} : Set G)
  let N : Subgroup K := Subgroup.upperCentralSeries K n
  have hgK : g ∈ K := Subgroup.subset_closure (Set.mem_insert g {h})
  have hhK : h ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem g (Set.mem_singleton h))
  have hgN : (⟨g, hgK⟩ : K) ∈ N :=
    comap_subtype_upperCentralSeries_le K n hg
  let qh : K ⧸ N := QuotientGroup.mk ⟨h, hhK⟩
  have hK_zpow : ∀ u : G, (hu : u ∈ K) → QuotientGroup.mk' N ⟨u, hu⟩ ∈ Subgroup.zpowers qh := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem w hw =>
      rcases Set.mem_insert_iff.mp hw with hw_eq | hw'
      · have hweq : (⟨w, Subgroup.subset_closure hw⟩ : K) = ⟨g, hgK⟩ := Subtype.ext hw_eq
        have h1 : QuotientGroup.mk' N ⟨g, hgK⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hgN
        rw [hweq, h1]
        exact Subgroup.one_mem _
      · have hw_h : w = h := Set.mem_singleton_iff.mp hw'
        have hweq : (⟨w, Subgroup.subset_closure hw⟩ : K) = ⟨h, hhK⟩ := Subtype.ext hw_h
        rw [hweq]
        exact Subgroup.mem_zpowers qh
    | one =>
      change QuotientGroup.mk' N 1 ∈ Subgroup.zpowers qh
      rw [map_one]
      exact Subgroup.one_mem _
    | mul a b ha hb iha ihb =>
      change QuotientGroup.mk' N (⟨a, ha⟩ * ⟨b, hb⟩) ∈ Subgroup.zpowers qh
      rw [map_mul]
      exact Subgroup.mul_mem _ iha ihb
    | inv a ha iha =>
      change QuotientGroup.mk' N (⟨a, ha⟩⁻¹) ∈ Subgroup.zpowers qh
      rw [map_inv]
      exact Subgroup.inv_mem _ iha
  have htop : Subgroup.upperCentralSeries K (n + 1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    have hx : QuotientGroup.mk' N x ∈ Subgroup.zpowers qh := hK_zpow x.1 x.2
    have hy : QuotientGroup.mk' N y ∈ Subgroup.zpowers qh := hK_zpow y.1 y.2
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hcommQ : QuotientGroup.mk' N x * QuotientGroup.mk' N y =
        QuotientGroup.mk' N y * QuotientGroup.mk' N x := by
      rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]
    have hmap1 : QuotientGroup.mk' N ⁅x, y⁆ = 1 := by
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hcommQ]
      group
    exact (QuotientGroup.eq_one_iff ⁅x, y⁆).mp hmap1
  exact ⟨⟨n + 1, htop⟩⟩

/-- General inclusion $Z_\infty(G) \subseteq \operatorname{Nil}(G)$ for every group `G`. -/
theorem hypercentre_subset_baerNilRadical :
    (hypercentre G : Set G) ⊆ baerNilRadical G := by
  intro g hg h
  obtain ⟨n, hn⟩ := (mem_hypercentre_iff_exists_upperCentralSeries g).mp hg
  exact isNilpotent_closure_of_mem_upperCentralSeries hn h

/-- General inclusion $\operatorname{Cl}(\operatorname{Nil}(G)) \subseteq DV(\mathcal{NCC}(G))$. -/
theorem baerNilRadical_image_subset_dominantVertices_nccGraph :
    ConjClasses.mk '' baerNilRadical G ⊆ dominantVertices (nccGraph G) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_dominantVertices_nccGraph_iff]
  intro h
  refine ⟨1, ?_⟩
  have h1 : (1 : G) * h * 1⁻¹ = h := by group
  rw [h1]
  exact hg h

/-- General inclusion $\operatorname{Cl}(Z_\infty(G)) \subseteq DV(\mathcal{NCC}(G))$. -/
theorem hypercentre_image_subset_dominantVertices_nccGraph :
    ConjClasses.mk '' (hypercentre G : Set G) ⊆ dominantVertices (nccGraph G) :=
  (Set.image_mono hypercentre_subset_baerNilRadical).trans
    baerNilRadical_image_subset_dominantVertices_nccGraph

/-- A group has trivial hypercentre $Z_\infty(G) = \bot$ if and only if its centre is trivial
$Z(G) = \bot$. -/
theorem hypercentre_eq_bot_iff_center_eq_bot :
    hypercentre G = ⊥ ↔ Subgroup.center G = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff, ← Subgroup.upperCentralSeries_one, ← h, hypercentre]
    exact le_iSup (Subgroup.upperCentralSeries G) 1
  · intro hZ
    have hall : ∀ n : ℕ, Subgroup.upperCentralSeries G n = ⊥ := by
      intro n
      induction n with
      | zero => exact Subgroup.upperCentralSeries_zero G
      | succ n ih =>
        ext x
        rw [Subgroup.mem_upperCentralSeries_succ_iff, ih]
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          have hxc : x ∈ Subgroup.center G := by
            rw [Subgroup.mem_center_iff]
            intro y
            have hc := hx y
            rw [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc
            exact hc.symm
          rwa [hZ, Subgroup.mem_bot] at hxc
        · rintro rfl y
          simp
    simp [hypercentre, hall]

end Hypercentre

end NilpotentConjugacyDominance
