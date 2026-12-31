module

public import Mathlib.GroupTheory.Solvable
public import NilpotentConjugacyDominance.Cyclicizer

/-!
# Direct-Product Multiplicativity and Unbounded Zero-Hypercentre Dominance

This module formalizes **Extension 2**, answering how dominant vertices of conjugacy class graphs
behave under surjective homomorphisms and direct products, and proving that
$|\operatorname{DV}(\mathcal{NCC}(G))|$ is **completely unbounded** even among finite solvable
groups with trivial centre, trivial hypercentre $Z_\infty(G) = \bot$, and trivial Baer radical
$\operatorname{Nil}(G) = \{1\}$:

* `surjective_mem_dominantVertices_cyccGraph`, `surjective_mem_dominantVertices_cccGraph`,
  `surjective_mem_dominantVertices_nccGraph`: dominant conjugacy classes are preserved by every
  surjective group homomorphism $f : G \to* Q$.
* `conjClassesProdEquiv`, `mem_dominantVertices_nccGraph_prod_iff`,
  `dominantVertices_nccGraph_prod_equiv`, and `card_dominantVertices_nccGraph_prod`:
  canonical factorization
  $$\operatorname{DV}(\mathcal{NCC}(G_1 \times G_2)) \simeq
    \operatorname{DV}(\mathcal{NCC}(G_1)) \times \operatorname{DV}(\mathcal{NCC}(G_2))$$
  together with `center_prod_eq_bot`, `hypercentre_prod_eq_bot`, and `baerNilRadical_prod_eq`.
* `G144Pow m := Fin m → G144` and `iterated_G144_unbounded_dominance`: for every $m \in \mathbb{N}$,
  $G_{144}^m$ is a finite solvable group of order $144^m$ satisfying
  $$Z(G_{144}^m) = \bot,\quad Z_\infty(G_{144}^m) = \bot,\quad
    \operatorname{Nil}(G_{144}^m) = \{1\},\quad
    |\operatorname{DV}(\mathcal{NCC}(G_{144}^m))| = 2^m.$$
-/

@[expose] public section

namespace NilpotentConjugacyDominance

open Subgroup

/-! ## Subgroup Nilpotency and Surjective Homomorphism Preservation -/

section SurjectivePreservation

/-- Every subgroup `K` contained in a nilpotent subgroup `M` is nilpotent. -/
theorem isNilpotent_of_le {G : Type*} [Group G] {K M : Subgroup G}
    (hle : K ≤ M) [Group.IsNilpotent ↥M] : Group.IsNilpotent ↥K :=
  Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)

/-- Helper: a homomorphism `f : G →* Q` maps the two-generator subgroup `⟨a, b⟩` surjectively onto
`⟨f a, f b⟩`. -/
private def mapClosurePairHom {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (a b : G) :
    ↥(Subgroup.closure ({a, b} : Set G)) →*
      ↥(Subgroup.closure ({f a, f b} : Set Q)) where
  toFun u :=
    ⟨f u.1, by
      have himg : (Subgroup.closure ({a, b} : Set G)).map f =
          Subgroup.closure ({f a, f b} : Set Q) := by
        rw [MonoidHom.map_closure]
        simp
      rw [← himg]
      exact ⟨u.1, u.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.1 y.1)

private theorem mapClosurePairHom_surjective {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (a b : G) :
    Function.Surjective (mapClosurePairHom f a b) := by
  rintro ⟨v, hv⟩
  have himg : (Subgroup.closure ({a, b} : Set G)).map f =
      Subgroup.closure ({f a, f b} : Set Q) := by
    rw [MonoidHom.map_closure]
    simp
  rw [← himg] at hv
  rcases hv with ⟨u, hu, rfl⟩
  exact ⟨⟨u, hu⟩, rfl⟩

/-- Surjective group homomorphisms preserve dominant classes of $\mathcal{CyCC}$. -/
theorem surjective_mem_dominantVertices_cyccGraph {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) {g : G}
    (hg : ConjClasses.mk g ∈ dominantVertices (cyccGraph G)) :
    ConjClasses.mk (f g) ∈ dominantVertices (cyccGraph Q) := by
  rw [mem_dominantVertices_cyccGraph_iff] at hg ⊢
  intro q
  obtain ⟨h, rfl⟩ := hf q
  obtain ⟨x, hcyc⟩ := hg h
  have : IsCyclic ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := hcyc
  have hcyc_img : IsCyclic ↥(Subgroup.closure ({f g, f (x * h * x⁻¹)} : Set Q)) :=
    isCyclic_of_surjective (mapClosurePairHom f g (x * h * x⁻¹))
      (mapClosurePairHom_surjective f g (x * h * x⁻¹))
  refine ⟨f x, ?_⟩
  have hmap_conj : f (x * h * x⁻¹) = f x * f h * (f x)⁻¹ := by
    simp [map_mul, map_inv]
  rwa [← hmap_conj]

/-- Surjective group homomorphisms preserve dominant classes of $\mathcal{CCC}$. -/
theorem surjective_mem_dominantVertices_cccGraph {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) {g : G}
    (hg : ConjClasses.mk g ∈ dominantVertices (cccGraph G)) :
    ConjClasses.mk (f g) ∈ dominantVertices (cccGraph Q) := by
  rw [mem_dominantVertices_cccGraph_iff] at hg ⊢
  intro q
  obtain ⟨h, rfl⟩ := hf q
  obtain ⟨x, hcomm⟩ := hg h
  refine ⟨f x, ?_⟩
  rw [Commute, SemiconjBy]
  calc
    f g * (f x * f h * (f x)⁻¹) = f (g * (x * h * x⁻¹)) := by simp [map_mul, map_inv]
    _ = f ((x * h * x⁻¹) * g) := by rw [hcomm.eq]
    _ = (f x * f h * (f x)⁻¹) * f g := by simp [map_mul, map_inv]

/-- Surjective group homomorphisms preserve dominant classes of $\mathcal{NCC}$. -/
theorem surjective_mem_dominantVertices_nccGraph {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) {g : G}
    (hg : ConjClasses.mk g ∈ dominantVertices (nccGraph G)) :
    ConjClasses.mk (f g) ∈ dominantVertices (nccGraph Q) := by
  rw [mem_dominantVertices_nccGraph_iff] at hg ⊢
  intro q
  obtain ⟨h, rfl⟩ := hf q
  obtain ⟨x, hnil⟩ := hg h
  have : Group.IsNilpotent ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := hnil
  have hnil_img : Group.IsNilpotent ↥(Subgroup.closure ({f g, f (x * h * x⁻¹)} : Set Q)) :=
    Group.nilpotent_of_surjective (mapClosurePairHom f g (x * h * x⁻¹))
      (mapClosurePairHom_surjective f g (x * h * x⁻¹))
  refine ⟨f x, ?_⟩
  have hmap_conj : f (x * h * x⁻¹) = f x * f h * (f x)⁻¹ := by
    simp [map_mul, map_inv]
  rwa [← hmap_conj]

end SurjectivePreservation

/-! ## Binary Direct-Product Factorization of Conjugacy Classes and $\operatorname{DV}(\mathcal{NCC})$ -/

section BinaryDirectProducts

/-- Induced map on conjugacy classes from a group homomorphism `f : G →* Q`. -/
noncomputable def conjClassesMap {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (C : ConjClasses G) : ConjClasses Q :=
  ConjClasses.mk (f (Classical.choose (ConjClasses.exists_rep C)))

@[simp]
theorem conjClassesMap_mk {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (g : G) :
    conjClassesMap f (ConjClasses.mk g) = ConjClasses.mk (f g) := by
  dsimp [conjClassesMap]
  have hrep : ConjClasses.mk (Classical.choose (ConjClasses.exists_rep (ConjClasses.mk g))) =
      ConjClasses.mk g :=
    Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g))
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hrep)
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨f c, ?_⟩
  calc
    f c * f (Classical.choose (ConjClasses.exists_rep (ConjClasses.mk g))) * (f c)⁻¹
        = f (c * Classical.choose (ConjClasses.exists_rep (ConjClasses.mk g)) * c⁻¹) := by
          simp [map_mul, map_inv]
    _ = f g := by rw [hc]

theorem isConj_prod_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (a b : G₁ × G₂) :
    IsConj a b ↔ IsConj a.1 b.1 ∧ IsConj a.2 b.2 := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨c.1, congrArg Prod.fst hc⟩, ⟨c.2, congrArg Prod.snd hc⟩⟩
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂⟩

/-- Canonical bijection $\operatorname{Cl}(G_1 \times G_2) \simeq
\operatorname{Cl}(G_1) \times \operatorname{Cl}(G_2)$. -/
noncomputable def conjClassesProdEquiv (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    ConjClasses (G₁ × G₂) ≃ ConjClasses G₁ × ConjClasses G₂ where
  toFun C := (conjClassesMap (MonoidHom.fst G₁ G₂) C, conjClassesMap (MonoidHom.snd G₁ G₂) C)
  invFun P :=
    ConjClasses.mk
      (Classical.choose (ConjClasses.exists_rep P.1),
       Classical.choose (ConjClasses.exists_rep P.2))
  left_inv C := by
    obtain ⟨⟨g₁, g₂⟩, rfl⟩ := ConjClasses.exists_rep C
    simp only [conjClassesMap_mk, MonoidHom.fst_apply, MonoidHom.snd_apply]
    have h1 := Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g₁))
    have h2 := Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g₂))
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_prod_iff]
    exact ⟨ConjClasses.mk_eq_mk_iff_isConj.mp h1, ConjClasses.mk_eq_mk_iff_isConj.mp h2⟩
  right_inv P := by
    rcases P with ⟨C₁, C₂⟩
    simp only [conjClassesMap_mk, MonoidHom.fst_apply, MonoidHom.snd_apply]
    exact Prod.ext (Classical.choose_spec (ConjClasses.exists_rep C₁))
      (Classical.choose_spec (ConjClasses.exists_rep C₂))

@[simp]
theorem conjClassesProdEquiv_mk {G₁ G₂ : Type*} [Group G₁] [Group G₂] (g₁ : G₁) (g₂ : G₂) :
    conjClassesProdEquiv G₁ G₂ (ConjClasses.mk (g₁, g₂)) =
      (ConjClasses.mk g₁, ConjClasses.mk g₂) := by
  simp [conjClassesProdEquiv]

/-- **Direct-Product Characterization of $\operatorname{DV}(\mathcal{NCC}(G_1 \times G_2))$**:
$(g_1, g_2)^{G_1 \times G_2} \in \operatorname{DV}(\mathcal{NCC}(G_1 \times G_2))$ if and only if
$g_1^{G_1} \in \operatorname{DV}(\mathcal{NCC}(G_1))$ and
$g_2^{G_2} \in \operatorname{DV}(\mathcal{NCC}(G_2))$. -/
theorem mem_dominantVertices_nccGraph_prod_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (g₁ : G₁) (g₂ : G₂) :
    ConjClasses.mk (g₁, g₂) ∈ dominantVertices (nccGraph (G₁ × G₂)) ↔
      ConjClasses.mk g₁ ∈ dominantVertices (nccGraph G₁) ∧
      ConjClasses.mk g₂ ∈ dominantVertices (nccGraph G₂) := by
  constructor
  · intro hdom
    exact ⟨surjective_mem_dominantVertices_nccGraph (MonoidHom.fst G₁ G₂) Prod.fst_surjective hdom,
      surjective_mem_dominantVertices_nccGraph (MonoidHom.snd G₁ G₂) Prod.snd_surjective hdom⟩
  · rintro ⟨hd₁, hd₂⟩
    rw [mem_dominantVertices_nccGraph_iff] at hd₁ hd₂ ⊢
    rintro ⟨h₁, h₂⟩
    obtain ⟨x₁, hnil₁⟩ := hd₁ h₁
    obtain ⟨x₂, hnil₂⟩ := hd₂ h₂
    let K₁ : Subgroup G₁ := Subgroup.closure ({g₁, x₁ * h₁ * x₁⁻¹} : Set G₁)
    let K₂ : Subgroup G₂ := Subgroup.closure ({g₂, x₂ * h₂ * x₂⁻¹} : Set G₂)
    have : Group.IsNilpotent ↥K₁ := hnil₁
    have : Group.IsNilpotent ↥K₂ := hnil₂
    let φ : (↥K₁ × ↥K₂) →* G₁ × G₂ :=
      { toFun := fun uv => (uv.1.1, uv.2.1)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have : Group.IsNilpotent ↥φ.range :=
      Group.nilpotent_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
    refine ⟨(x₁, x₂), ?_⟩
    have hle : Subgroup.closure
        ({(g₁, g₂), (x₁, x₂) * (h₁, h₂) * (x₁, x₂)⁻¹} : Set (G₁ × G₂)) ≤ φ.range := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hug | hu'
      · rw [hug]
        exact ⟨(⟨g₁, Subgroup.subset_closure (Set.mem_insert g₁ _)⟩,
          ⟨g₂, Subgroup.subset_closure (Set.mem_insert g₂ _)⟩), rfl⟩
      · rw [Set.mem_singleton_iff.mp hu']
        exact ⟨(⟨x₁ * h₁ * x₁⁻¹,
            Subgroup.subset_closure (Set.mem_insert_of_mem g₁ (Set.mem_singleton _))⟩,
          ⟨x₂ * h₂ * x₂⁻¹,
            Subgroup.subset_closure (Set.mem_insert_of_mem g₂ (Set.mem_singleton _))⟩), rfl⟩
    exact isNilpotent_of_le hle

/-- Canonical equivalence
$\operatorname{DV}(\mathcal{NCC}(G_1 \times G_2)) \simeq
 \operatorname{DV}(\mathcal{NCC}(G_1)) \times \operatorname{DV}(\mathcal{NCC}(G_2))$. -/
noncomputable def dominantVertices_nccGraph_prod_equiv (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    ↥(dominantVertices (nccGraph (G₁ × G₂))) ≃
      ↥(dominantVertices (nccGraph G₁)) × ↥(dominantVertices (nccGraph G₂)) where
  toFun C :=
    ⟨⟨(conjClassesProdEquiv G₁ G₂ C.1).1, by
        obtain ⟨⟨g₁, g₂⟩, hg⟩ := ConjClasses.exists_rep C.1
        have hC := C.2
        rw [← hg] at hC ⊢
        rw [conjClassesProdEquiv_mk]
        exact ((mem_dominantVertices_nccGraph_prod_iff g₁ g₂).mp hC).1⟩,
     ⟨(conjClassesProdEquiv G₁ G₂ C.1).2, by
        obtain ⟨⟨g₁, g₂⟩, hg⟩ := ConjClasses.exists_rep C.1
        have hC := C.2
        rw [← hg] at hC ⊢
        rw [conjClassesProdEquiv_mk]
        exact ((mem_dominantVertices_nccGraph_prod_iff g₁ g₂).mp hC).2⟩⟩
  invFun P :=
    ⟨(conjClassesProdEquiv G₁ G₂).symm (P.1.1, P.2.1), by
      obtain ⟨g₁, hg₁⟩ := ConjClasses.exists_rep P.1.1
      obtain ⟨g₂, hg₂⟩ := ConjClasses.exists_rep P.2.1
      have h1 := P.1.2
      have h2 := P.2.2
      rw [← hg₁] at h1
      rw [← hg₂] at h2
      have hsymm : (conjClassesProdEquiv G₁ G₂).symm (P.1.1, P.2.1) = ConjClasses.mk (g₁, g₂) := by
        apply (conjClassesProdEquiv G₁ G₂).injective
        rw [Equiv.apply_symm_apply, conjClassesProdEquiv_mk, hg₁, hg₂]
      rw [hsymm]
      exact (mem_dominantVertices_nccGraph_prod_iff g₁ g₂).mpr ⟨h1, h2⟩⟩
  left_inv C := Subtype.ext ((conjClassesProdEquiv G₁ G₂).left_inv C.1)
  right_inv P := by
    rcases P with ⟨C₁, C₂⟩
    have h := (conjClassesProdEquiv G₁ G₂).right_inv (C₁.1, C₂.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- Multiplicativity of $|\operatorname{DV}(\mathcal{NCC}(G))|$ under direct products:
$|\operatorname{DV}(\mathcal{NCC}(G_1 \times G_2))| =
 |\operatorname{DV}(\mathcal{NCC}(G_1))| \cdot |\operatorname{DV}(\mathcal{NCC}(G_2))|$. -/
theorem card_dominantVertices_nccGraph_prod (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    Nat.card ↥(dominantVertices (nccGraph (G₁ × G₂))) =
      Nat.card ↥(dominantVertices (nccGraph G₁)) *
      Nat.card ↥(dominantVertices (nccGraph G₂)) :=
  (Nat.card_congr (dominantVertices_nccGraph_prod_equiv G₁ G₂)).trans (Nat.card_prod _ _)

theorem mem_center_prod_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (g₁ : G₁) (g₂ : G₂) :
    (g₁, g₂) ∈ Subgroup.center (G₁ × G₂) ↔
      g₁ ∈ Subgroup.center G₁ ∧ g₂ ∈ Subgroup.center G₂ := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h
    refine ⟨fun x₁ => congrArg Prod.fst (h (x₁, 1)),
      fun x₂ => congrArg Prod.snd (h (1, x₂))⟩
  · rintro ⟨h₁, h₂⟩ ⟨x₁, x₂⟩
    exact Prod.ext (h₁ x₁) (h₂ x₂)

theorem center_prod_eq_bot {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : Subgroup.center G₁ = ⊥) (h₂ : Subgroup.center G₂ = ⊥) :
    Subgroup.center (G₁ × G₂) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨g₁, g₂⟩ hg
  obtain ⟨hg₁, hg₂⟩ := (mem_center_prod_iff g₁ g₂).mp hg
  rw [h₁, Subgroup.mem_bot] at hg₁
  rw [h₂, Subgroup.mem_bot] at hg₂
  subst hg₁ hg₂
  exact Subgroup.one_mem ⊥

theorem hypercentre_prod_eq_bot {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : hypercentre G₁ = ⊥) (h₂ : hypercentre G₂ = ⊥) :
    hypercentre (G₁ × G₂) = ⊥ := by
  rw [hypercentre_eq_bot_iff_center_eq_bot] at h₁ h₂ ⊢
  exact center_prod_eq_bot h₁ h₂

/-- The Baer pairwise-nilpotent radical factors across direct products:
$\operatorname{Nil}(G_1 \times G_2) = \operatorname{Nil}(G_1) \times \operatorname{Nil}(G_2)$. -/
theorem baerNilRadical_prod_eq (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    baerNilRadical (G₁ × G₂) = baerNilRadical G₁ ×ˢ baerNilRadical G₂ := by
  ext ⟨g₁, g₂⟩
  simp only [baerNilRadical, Set.mem_prod, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun h₁ => ?_, fun h₂ => ?_⟩
    · have : Group.IsNilpotent ↥(Subgroup.closure ({(g₁, g₂), (h₁, (1 : G₂))} : Set (G₁ × G₂))) :=
        h (h₁, 1)
      exact Group.nilpotent_of_surjective
        (mapClosurePairHom (MonoidHom.fst G₁ G₂) (g₁, g₂) (h₁, 1))
        (mapClosurePairHom_surjective (MonoidHom.fst G₁ G₂) (g₁, g₂) (h₁, 1))
    · have : Group.IsNilpotent ↥(Subgroup.closure ({(g₁, g₂), ((1 : G₁), h₂)} : Set (G₁ × G₂))) :=
        h (1, h₂)
      exact Group.nilpotent_of_surjective
        (mapClosurePairHom (MonoidHom.snd G₁ G₂) (g₁, g₂) (1, h₂))
        (mapClosurePairHom_surjective (MonoidHom.snd G₁ G₂) (g₁, g₂) (1, h₂))
  · rintro ⟨hd₁, hd₂⟩ ⟨h₁, h₂⟩
    let K₁ : Subgroup G₁ := Subgroup.closure ({g₁, h₁} : Set G₁)
    let K₂ : Subgroup G₂ := Subgroup.closure ({g₂, h₂} : Set G₂)
    have : Group.IsNilpotent ↥K₁ := hd₁ h₁
    have : Group.IsNilpotent ↥K₂ := hd₂ h₂
    let φ : (↥K₁ × ↥K₂) →* G₁ × G₂ :=
      { toFun := fun uv => (uv.1.1, uv.2.1)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have : Group.IsNilpotent ↥φ.range :=
      Group.nilpotent_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
    have hle : Subgroup.closure ({(g₁, g₂), (h₁, h₂)} : Set (G₁ × G₂)) ≤ φ.range := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hug | hu'
      · rw [hug]
        exact ⟨(⟨g₁, Subgroup.subset_closure (Set.mem_insert g₁ _)⟩,
          ⟨g₂, Subgroup.subset_closure (Set.mem_insert g₂ _)⟩), rfl⟩
      · rw [Set.mem_singleton_iff.mp hu']
        exact ⟨(⟨h₁, Subgroup.subset_closure (Set.mem_insert_of_mem g₁ (Set.mem_singleton h₁))⟩,
          ⟨h₂, Subgroup.subset_closure (Set.mem_insert_of_mem g₂ (Set.mem_singleton h₂))⟩), rfl⟩
    exact isNilpotent_of_le hle

end BinaryDirectProducts

/-! ## Finite Indexed Powers and Unbounded Zero-Hypercentre Dominance on $G_{144}^m$ -/

section IteratedG144

theorem isConj_pi_iff {ι : Type*} {H : Type*} [Group H] (a b : ι → H) :
    IsConj a b ↔ ∀ i : ι, IsConj (a i) (b i) := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩ i
    exact ⟨c i, congrFun hc i⟩
  · intro hall
    exact ⟨fun i => Classical.choose (hall i), funext fun i => Classical.choose_spec (hall i)⟩

/-- Canonical bijection $\operatorname{Cl}(H^\iota) \simeq (\operatorname{Cl}(H))^\iota$ for any
index type $\iota$. -/
noncomputable def conjClassesPiEquiv (ι : Type*) (H : Type*) [Group H] :
    ConjClasses (ι → H) ≃ (ι → ConjClasses H) where
  toFun C i := conjClassesMap (Pi.evalMonoidHom (fun _ : ι => H) i) C
  invFun f := ConjClasses.mk (fun i => Classical.choose (ConjClasses.exists_rep (f i)))
  left_inv C := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    simp only [conjClassesMap_mk, Pi.evalMonoidHom_apply]
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_pi_iff]
    intro i
    exact ConjClasses.mk_eq_mk_iff_isConj.mp
      (Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk (g i))))
  right_inv f := by
    ext i
    simp only [conjClassesMap_mk, Pi.evalMonoidHom_apply]
    exact Classical.choose_spec (ConjClasses.exists_rep (f i))

@[simp]
theorem conjClassesPiEquiv_mk {ι : Type*} {H : Type*} [Group H] (g : ι → H) :
    conjClassesPiEquiv ι H (ConjClasses.mk g) = fun i => ConjClasses.mk (g i) := by
  ext i
  simp [conjClassesPiEquiv]

private theorem evalMonoidHom_surjective {ι : Type*} [DecidableEq ι] {H : Type*} [Group H]
    (i : ι) : Function.Surjective (Pi.evalMonoidHom (fun _ : ι => H) i) := by
  intro y
  refine ⟨Function.update (1 : ι → H) i y, ?_⟩
  simp

/-- Factorization of dominant classes of $\mathcal{NCC}(H^\iota)$ for any finite index type
$\iota$. -/
theorem mem_dominantVertices_nccGraph_pi_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    {H : Type*} [Group H] (g : ι → H) :
    ConjClasses.mk g ∈ dominantVertices (nccGraph (ι → H)) ↔
      ∀ i : ι, ConjClasses.mk (g i) ∈ dominantVertices (nccGraph H) := by
  constructor
  · intro hdom i
    exact surjective_mem_dominantVertices_nccGraph
      (Pi.evalMonoidHom (fun _ : ι => H) i) (evalMonoidHom_surjective i) hdom
  · intro hall
    rw [mem_dominantVertices_nccGraph_iff]
    intro h
    have hex : ∀ i : ι, ∃ x : H,
        Group.IsNilpotent ↥(Subgroup.closure ({g i, x * h i * x⁻¹} : Set H)) :=
      fun i => (mem_dominantVertices_nccGraph_iff (g i)).mp (hall i) (h i)
    let x : ι → H := fun i => Classical.choose (hex i)
    let K : ι → Subgroup H := fun i =>
      Subgroup.closure ({g i, x i * h i * (x i)⁻¹} : Set H)
    have hnil_each : ∀ i : ι, Group.IsNilpotent ↥(K i) :=
      fun i => Classical.choose_spec (hex i)
    let ψ : (∀ i : ι, ↥(K i)) →* (ι → H) :=
      { toFun := fun u i => (u i).1
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have : Group.IsNilpotent (∀ i : ι, ↥(K i)) := Group.isNilpotent_pi
    have : Group.IsNilpotent ↥ψ.range :=
      Group.nilpotent_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
    refine ⟨x, ?_⟩
    have hle : Subgroup.closure ({g, x * h * x⁻¹} : Set (ι → H)) ≤ ψ.range := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hug | hu'
      · rw [hug]
        exact ⟨fun i => ⟨g i, Subgroup.subset_closure (Set.mem_insert (g i) _)⟩, rfl⟩
      · rw [Set.mem_singleton_iff.mp hu']
        exact ⟨fun i => ⟨x i * h i * (x i)⁻¹,
          Subgroup.subset_closure (Set.mem_insert_of_mem (g i) (Set.mem_singleton _))⟩, rfl⟩
    exact isNilpotent_of_le hle

/-- Canonical equivalence
$\operatorname{DV}(\mathcal{NCC}(H^\iota)) \simeq (\operatorname{DV}(\mathcal{NCC}(H)))^\iota$
for any finite index type $\iota$. -/
noncomputable def dominantVertices_nccGraph_pi_equiv (ι : Type*) [Finite ι] [DecidableEq ι]
    (H : Type*) [Group H] :
    ↥(dominantVertices (nccGraph (ι → H))) ≃
      (ι → ↥(dominantVertices (nccGraph H))) where
  toFun C i :=
    ⟨conjClassesPiEquiv ι H C.1 i, by
      obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.1
      have hC := C.2
      rw [← hg] at hC ⊢
      rw [conjClassesPiEquiv_mk]
      exact (mem_dominantVertices_nccGraph_pi_iff g).mp hC i⟩
  invFun f :=
    ⟨(conjClassesPiEquiv ι H).symm (fun i => (f i).1), by
      let g : ι → H := fun i => Classical.choose (ConjClasses.exists_rep (f i).1)
      have hg : ∀ i : ι, ConjClasses.mk (g i) = (f i).1 :=
        fun i => Classical.choose_spec (ConjClasses.exists_rep (f i).1)
      have hsymm : (conjClassesPiEquiv ι H).symm (fun i => (f i).1) = ConjClasses.mk g := by
        apply (conjClassesPiEquiv ι H).injective
        rw [Equiv.apply_symm_apply, conjClassesPiEquiv_mk]
        ext i
        exact (hg i).symm
      rw [hsymm]
      refine (mem_dominantVertices_nccGraph_pi_iff g).mpr fun i => ?_
      rw [hg i]
      exact (f i).2⟩
  left_inv C := Subtype.ext ((conjClassesPiEquiv ι H).left_inv C.1)
  right_inv f := by
    ext i
    exact congrFun ((conjClassesPiEquiv ι H).right_inv (fun j => (f j).1)) i

/-- Every finite indexed power `Fin m → H` of a solvable group `H` is solvable. -/
instance instIsSolvableFinPi {H : Type*} [Group H] [Group.IsSolvable H] (m : ℕ) :
    Group.IsSolvable (Fin m → H) := by
  induction m with
  | zero =>
    infer_instance
  | succ m ih =>
    let tailInsert : (Fin m → H) →* (Fin (m + 1) → H) :=
      { toFun := fun u i => if h : i = 0 then 1 else u (i.pred h)
        map_one' := by
          ext i
          by_cases h : i = 0 <;> simp [h]
        map_mul' := fun a b => by
          ext i
          by_cases h : i = 0 <;> simp [h] }
    let headEval : (Fin (m + 1) → H) →* H := Pi.evalMonoidHom (fun _ : Fin (m + 1) => H) 0
    have hker : headEval.ker ≤ tailInsert.range := by
      intro x hx
      have hx0 : x 0 = 1 := hx
      refine ⟨fun j => x j.succ, ?_⟩
      ext i
      dsimp [tailInsert]
      by_cases hi : i = 0
      · subst hi
        exact hx0.symm
      · simp [hi, Fin.succ_pred]
    exact Group.isSolvable_of_ker_le_range tailInsert headEval hker

/-- $G_{144} = \mathbb{F}_3^2 \rtimes SD_{16}$ is solvable (an extension of the elementary abelian
translation group $\mathbb{F}_3^2$ by the $2$-group $SD_{16}$). -/
instance instIsSolvableG144 : Group.IsSolvable G144 := by
  have hP2 : IsPGroup 2 ↥SD16Subgroup :=
    IsPGroup.of_card (show Nat.card ↥SD16Subgroup = 2 ^ 4 by rw [card_SD16Subgroup]; norm_num)
  have : Group.IsNilpotent ↥SD16Subgroup := hP2.isNilpotent
  have hker : (AffineGroup.projHom 3 2 SD16Subgroup).ker ≤
      (AffineGroup.transHom 3 2 SD16Subgroup).range := by
    intro x hx
    have hxm : x.m = 1 := hx
    refine ⟨Multiplicative.ofAdd x.v, ?_⟩
    ext1
    · rfl
    · exact hxm.symm
  exact Group.isSolvable_of_ker_le_range
    (AffineGroup.transHom 3 2 SD16Subgroup)
    (AffineGroup.projHom 3 2 SD16Subgroup) hker

/-- The $m$-fold direct power $G_{144}^m$ (`Fin m → G144`). -/
abbrev G144Pow (m : ℕ) : Type := Fin m → G144

instance instIsSolvableG144Pow (m : ℕ) : Group.IsSolvable (G144Pow m) :=
  inferInstance

theorem card_G144Pow (m : ℕ) : Nat.card (G144Pow m) = 144 ^ m := by
  have h144 : Fintype.card G144 = 144 := by
    rw [← Nat.card_eq_fintype_card, card_G144]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, h144, Fintype.card_fin]

theorem center_G144Pow_eq_bot (m : ℕ) : Subgroup.center (G144Pow m) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  funext i
  have hiZ : g i ∈ Subgroup.center G144 := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hcomm := Subgroup.mem_center_iff.mp hg (Function.update (1 : G144Pow m) i x)
    have hval := congrFun hcomm i
    simpa using hval
  rw [center_G144_eq_bot, Subgroup.mem_bot] at hiZ
  exact hiZ

theorem hypercentre_G144Pow_eq_bot (m : ℕ) : hypercentre (G144Pow m) = ⊥ :=
  (hypercentre_eq_bot_iff_center_eq_bot).mpr (center_G144Pow_eq_bot m)

theorem baerNilRadical_G144Pow_eq_singleton_one (m : ℕ) :
    baerNilRadical (G144Pow m) = {1} := by
  apply Set.Subset.antisymm
  · intro g hg
    rw [Set.mem_singleton_iff]
    funext i
    have hi : g i ∈ baerNilRadical G144 := by
      intro h
      let h_pi : G144Pow m := Function.update (1 : G144Pow m) i h
      have : Group.IsNilpotent ↥(Subgroup.closure ({g, h_pi} : Set (G144Pow m))) := hg h_pi
      have hnil_img := Group.nilpotent_of_surjective
        (mapClosurePairHom (Pi.evalMonoidHom (fun _ : Fin m => G144) i) g h_pi)
        (mapClosurePairHom_surjective (Pi.evalMonoidHom (fun _ : Fin m => G144) i) g h_pi)
      have hpi_i : h_pi i = h := by simp [h_pi]
      change Group.IsNilpotent ↥(Subgroup.closure ({g i, h_pi i} : Set G144)) at hnil_img
      rwa [hpi_i] at hnil_img
    rw [baerNilRadical_G144_eq_singleton_one, Set.mem_singleton_iff] at hi
    exact hi
  · intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact one_mem_baerNilRadical

/-- The number of dominant vertices of $\mathcal{NCC}(G_{144}^m)$ is $2^m$. -/
theorem card_dominantVertices_nccGraph_G144Pow (m : ℕ) :
    Nat.card ↥(dominantVertices (nccGraph (G144Pow m))) = 2 ^ m := by
  rw [Nat.card_congr (dominantVertices_nccGraph_pi_equiv (Fin m) G144)]
  have : Finite (ConjClasses G144) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.exists_rep
  let _ : Fintype ↥(dominantVertices (nccGraph G144)) :=
    Fintype.ofFinite ↥(dominantVertices (nccGraph G144))
  have h2 : Fintype.card ↥(dominantVertices (nccGraph G144)) = 2 := by
    rw [← Nat.card_eq_fintype_card, card_dominantVertices_nccGraph_G144]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, h2, Fintype.card_fin]

/-- **Unbounded Zero-Hypercentre Dominance Theorem**: for every $m \in \mathbb{N}$, the finite
solvable group $G_{144}^m$ of order $144^m$ has trivial centre, trivial hypercentre, and trivial
Baer nilpotent radical, yet $|\operatorname{DV}(\mathcal{NCC}(G_{144}^m))| = 2^m$. -/
theorem iterated_G144_unbounded_dominance (m : ℕ) :
    Group.IsSolvable (G144Pow m) ∧
    Nat.card (G144Pow m) = 144 ^ m ∧
    Subgroup.center (G144Pow m) = ⊥ ∧
    hypercentre (G144Pow m) = ⊥ ∧
    baerNilRadical (G144Pow m) = {1} ∧
    Nat.card ↥(dominantVertices (nccGraph (G144Pow m))) = 2 ^ m :=
  ⟨instIsSolvableG144Pow m,
   card_G144Pow m,
   center_G144Pow_eq_bot m,
   hypercentre_G144Pow_eq_bot m,
   baerNilRadical_G144Pow_eq_singleton_one m,
   card_dominantVertices_nccGraph_G144Pow m⟩

end IteratedG144

end NilpotentConjugacyDominance
