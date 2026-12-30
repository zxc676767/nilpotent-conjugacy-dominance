module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Notation
public import NilpotentConjugacyDominance.Characterization

/-!
# The 144-Element Affine Counterexample $G_{144} = \mathbb{F}_3^2 \rtimes SD_{16}$ and Minimality

This module proves **Main Theorem 2**, resolving **Problem 2.5** (`Prob-DV-set`) in the negative
for the hypercentre heuristic $DV(\mathcal{NCC}(G)) \stackrel{?}{=}
\operatorname{Cl}(\operatorname{Nil}(G))$, resolving the $\mathcal{NCC}$-analogue of **Problem 6.1**
(`size-DV`), and establishing the **Affine Orbit–Stabilizer Minimality Theorem**:

1. `AffineGroup q d P`: the affine semidirect product $\mathbb{F}_q^d \rtimes P$ for any subgroup
   $P \le \mathrm{GL}_d(\mathbb{F}_q)$.
2. `SD16Subgroup` and `G144`: the Sylow $2$-subgroup $SD_{16} = \mathrm{CO}_2(\mathbb{F}_3) \le
   \mathrm{GL}_2(\mathbb{F}_3)$ of order $16$ and the $144$-element group
   $G_{144} = \mathbb{F}_3^2 \rtimes SD_{16}$.
3. `center_G144_eq_bot`, `hypercentre_G144_eq_bot`, `baerNilRadical_G144_eq_singleton_one`:
   $Z(G_{144}) = Z_\infty(G_{144}) = \operatorname{Nil}(G_{144}) = \{1\}$.
4. `reflS_mem_dominantVertices_nccGraph` and `dominantVertices_nccGraph_G144_eq`:
   the reflection conjugacy class $(0, s)^{G_{144}}$ is dominant in $\mathcal{NCC}(G_{144})$, and
   $DV(\mathcal{NCC}(G_{144})) = \{1^{G_{144}}, (0, s)^{G_{144}}\}$ has cardinality exactly $2$.
5. `affine_orbit_stabilizer_minimality`: across **all** primes $p \neq q$, dimensions $d \ge 1$,
   and $p$-subgroups $P \le \mathrm{GL}_d(\mathbb{F}_q)$ with $Z(\mathbb{F}_q^d \rtimes P) = \{1\}$
   and $DV(\mathcal{NCC}(\mathbb{F}_q^d \rtimes P)) \neq \{1^G\}$, one has
   $|\mathbb{F}_q^d \rtimes P| \ge 144$.
-/

@[expose] public section

namespace NilpotentConjugacyDominance

open Subgroup Matrix
open scoped Pointwise

/-! ## Isomorphism Transport Helpers -/

section MulEquivTransport

/-- An injective `MonoidHom` induces a multiplicative isomorphism onto its range. -/
noncomputable def rangeMulEquivOfInjective {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) : A ≃* ↥f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

theorem mulEquiv_mem_dominantVertices_nccGraph_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (g : G₁) :
    ConjClasses.mk (e g) ∈ dominantVertices (nccGraph G₂) ↔
      ConjClasses.mk g ∈ dominantVertices (nccGraph G₁) := by
  rw [mem_dominantVertices_nccGraph_iff, mem_dominantVertices_nccGraph_iff]
  constructor
  · intro hdom h
    obtain ⟨x₂, hnil₂⟩ := hdom (e h)
    refine ⟨e.symm x₂, ?_⟩
    have himg : (Subgroup.closure ({g, e.symm x₂ * h * (e.symm x₂)⁻¹} : Set G₁)).map e.toMonoidHom =
        Subgroup.closure ({e g, x₂ * e h * x₂⁻¹} : Set G₂) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext u
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · right
          simp [map_mul, map_inv]
      · rintro (rfl | rfl)
        · exact ⟨g, Or.inl rfl, rfl⟩
        · refine ⟨e.symm x₂ * h * (e.symm x₂)⁻¹, Or.inr rfl, ?_⟩
          simp [map_mul, map_inv]
    let eqv : ↥(Subgroup.closure ({g, e.symm x₂ * h * (e.symm x₂)⁻¹} : Set G₁)) ≃*
        ↥(Subgroup.closure ({e g, x₂ * e h * x₂⁻¹} : Set G₂)) :=
      (e.subgroupMap _).trans (MulEquiv.subgroupCongr himg)
    exact (Group.isNilpotent_congr eqv).mpr hnil₂
  · intro hdom h₂
    obtain ⟨x₁, hnil₁⟩ := hdom (e.symm h₂)
    refine ⟨e x₁, ?_⟩
    have himg : (Subgroup.closure ({g, x₁ * e.symm h₂ * x₁⁻¹} : Set G₁)).map e.toMonoidHom =
        Subgroup.closure ({e g, e x₁ * h₂ * (e x₁)⁻¹} : Set G₂) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext u
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · right
          simp [map_mul, map_inv]
      · rintro (rfl | rfl)
        · exact ⟨g, Or.inl rfl, rfl⟩
        · refine ⟨x₁ * e.symm h₂ * x₁⁻¹, Or.inr rfl, ?_⟩
          simp [map_mul, map_inv]
    let eqv : ↥(Subgroup.closure ({g, x₁ * e.symm h₂ * x₁⁻¹} : Set G₁)) ≃*
        ↥(Subgroup.closure ({e g, e x₁ * h₂ * (e x₁)⁻¹} : Set G₂)) :=
      (e.subgroupMap _).trans (MulEquiv.subgroupCongr himg)
    exact (Group.isNilpotent_congr eqv).mp hnil₁

end MulEquivTransport

/-! ## Generic Affine Semidirect Product $\mathbb{F}_q^d \rtimes P$ -/

section AffineSemidirect

/-- The affine semidirect product $\mathbb{F}_q^d \rtimes P$ associated with a subgroup
$P \le \mathrm{GL}_d(\mathbb{Z}/q\mathbb{Z})$. -/
@[ext]
structure AffineGroup (q d : ℕ) [NeZero q]
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q))) where
  v : Fin d → ZMod q
  m : ↥P
deriving DecidableEq

namespace AffineGroup

variable {q d : ℕ} [NeZero q]
  {P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q))}

/-- Underlying equivalence with the Cartesian product `(Fin d → ZMod q) × ↥P`. -/
def equivProd (q d : ℕ) [NeZero q]
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q))) :
    AffineGroup q d P ≃ (Fin d → ZMod q) × ↥P where
  toFun g := (g.v, g.m)
  invFun vm := ⟨vm.1, vm.2⟩
  left_inv g := by cases g; rfl
  right_inv vm := by cases vm; rfl

instance instFinite : Finite (AffineGroup q d P) :=
  Finite.of_equiv _ (equivProd q d P).symm

instance instFintype [Fintype ↥P] : Fintype (AffineGroup q d P) :=
  Fintype.ofEquiv _ (equivProd q d P).symm

instance instOne : One (AffineGroup q d P) where
  one := ⟨0, 1⟩

instance instMul : Mul (AffineGroup q d P) where
  mul a b := ⟨a.v + Matrix.mulVec a.m.1.val b.v, a.m * b.m⟩

instance instInv : Inv (AffineGroup q d P) where
  inv a := ⟨-(Matrix.mulVec (a.m⁻¹).1.val a.v), a.m⁻¹⟩

@[simp] theorem one_v : (1 : AffineGroup q d P).v = 0 := rfl
@[simp] theorem one_m : (1 : AffineGroup q d P).m = 1 := rfl
@[simp] theorem mul_v (a b : AffineGroup q d P) :
    (a * b).v = a.v + Matrix.mulVec a.m.1.val b.v := rfl
@[simp] theorem mul_m (a b : AffineGroup q d P) : (a * b).m = a.m * b.m := rfl
@[simp] theorem inv_v (a : AffineGroup q d P) :
    (a⁻¹).v = -(Matrix.mulVec (a.m⁻¹).1.val a.v) := rfl
@[simp] theorem inv_m (a : AffineGroup q d P) : (a⁻¹).m = a.m⁻¹ := rfl

instance instGroup : Group (AffineGroup q d P) where
  mul_assoc a b c := by
    ext1
    · simp only [mul_v, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
      rfl
    · exact mul_assoc a.m b.m c.m
  one_mul a := by
    ext1
    · simp [Matrix.one_mulVec]
    · exact one_mul a.m
  mul_one a := by
    ext1
    · simp [Matrix.mulVec_zero]
    · exact mul_one a.m
  inv_mul_cancel a := by
    ext1
    · simp
    · exact inv_mul_cancel a.m

theorem card_eq (q d : ℕ) [NeZero q]
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q))) :
    Nat.card (AffineGroup q d P) = q ^ d * Nat.card ↥P := by
  rw [Nat.card_congr (equivProd q d P), Nat.card_prod]
  simp

/-- Canonical projection $\mathbb{F}_q^d \rtimes P \to P$. -/
def projHom (q d : ℕ) [NeZero q]
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q))) :
    AffineGroup q d P →* ↥P where
  toFun g := g.m
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Canonical translation embedding $\mathbb{F}_q^d \hookrightarrow \mathbb{F}_q^d \rtimes P$. -/
def transHom (q d : ℕ) [NeZero q]
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q))) :
    Multiplicative (Fin d → ZMod q) →* AffineGroup q d P where
  toFun v := ⟨Multiplicative.toAdd v, 1⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext1
    · simp [Matrix.one_mulVec]
    · simp

/-- Canonical linear embedding $P \hookrightarrow \mathbb{F}_q^d \rtimes P$. -/
def linHom (q d : ℕ) [NeZero q]
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q))) :
    ↥P →* AffineGroup q d P where
  toFun m := ⟨0, m⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext1
    · simp [Matrix.mulVec_zero]
    · rfl

theorem transHom_injective : Function.Injective (transHom q d P) := by
  intro a b hab
  exact Multiplicative.toAdd.injective (congrArg AffineGroup.v hab)

theorem linHom_injective : Function.Injective (linHom q d P) := by
  intro a b hab
  exact congrArg AffineGroup.m hab

theorem range_transHom_eq_ker_projHom :
    (transHom q d P).range = (projHom q d P).ker := by
  ext g
  constructor
  · rintro ⟨v, rfl⟩
    rfl
  · intro hg
    refine ⟨Multiplicative.ofAdd g.v, ?_⟩
    ext1
    · rfl
    · exact hg.symm

/-- Every conjugate of a pure translation `⟨w, 1⟩` in `AffineGroup q d P` is `⟨N w, 1⟩` where
`N = x.m`. -/
theorem conj_trans (x : AffineGroup q d P) (w : Fin d → ZMod q) :
    x * ⟨w, 1⟩ * x⁻¹ = ⟨Matrix.mulVec x.m.1.val w, 1⟩ := by
  ext1
  · have hmul : x.m.1.val * (x.m⁻¹).1.val = 1 := by
      have hm : (x.m : Matrix.GeneralLinearGroup (Fin d) (ZMod q)) * (x.m⁻¹ : _) = 1 :=
        Subgroup.coe_mul P x.m x.m⁻¹ ▸ congrArg Subtype.val (mul_inv_cancel x.m)
      exact congrArg Units.val hm
    change (x.v + Matrix.mulVec x.m.1.val w) +
        Matrix.mulVec (x.m * 1).1.val (-(Matrix.mulVec (x.m⁻¹).1.val x.v)) =
      Matrix.mulVec x.m.1.val w
    rw [mul_one, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    abel_nf
  · simp

/-- An element `⟨v, m⟩` commutes with a pure translation `⟨w, 1⟩` if and only if `m` fixes `w`. -/
theorem commute_trans_iff (v w : Fin d → ZMod q) (m : ↥P) :
    Commute (⟨v, m⟩ : AffineGroup q d P) ⟨w, 1⟩ ↔ Matrix.mulVec m.1.val w = w := by
  rw [Commute, SemiconjBy, AffineGroup.ext_iff]
  simp only [mul_v, mul_m, mul_one, one_mul, Subgroup.coe_one, Units.val_one,
    Matrix.one_mulVec, and_true]
  constructor
  · intro h
    have h' : v + Matrix.mulVec m.1.val w = v + w := by
      rw [h, add_comm]
    exact add_left_cancel h'
  · intro h
    rw [h, add_comm]

/-- Any pure translation `⟨v, 1⟩` in `AffineGroup 3 2 P` satisfies `⟨v, 1⟩ ^ 3 = 1`. -/
theorem trans_pow_three_eq_one {P₃ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))}
    (v : Fin 2 → ZMod 3) : (⟨v, 1⟩ : AffineGroup 3 2 P₃) ^ 3 = 1 := by
  rw [pow_succ, sq]
  ext1
  · ext i
    simp only [mul_v, mul_m, mul_one, Subgroup.coe_one, Units.val_one, Matrix.one_mulVec, one_v,
      Pi.add_apply, Pi.zero_apply]
    have h3 : (3 : ZMod 3) = 0 := rfl
    calc
      (v i + v i) + v i = (3 : ZMod 3) * v i := by ring
      _ = 0 * v i := by rw [h3]
      _ = 0 := zero_mul _
  · simp

/-- Conjugating `P ≤ GL_d(𝔽_q)` by `B ∈ GL_d(𝔽_q)` induces a group isomorphism
`AffineGroup q d P ≃* AffineGroup q d (MulAut.conj B • P)`. -/
def conjLinearEquiv (B : Matrix.GeneralLinearGroup (Fin d) (ZMod q)) :
    AffineGroup q d P ≃* AffineGroup q d (MulAut.conj B • P) where
  toFun g :=
    ⟨Matrix.mulVec B.val g.v,
     ⟨MulAut.conj B g.m.1, Subgroup.smul_mem_pointwise_smul g.m.1 (MulAut.conj B) P g.m.2⟩⟩
  invFun g' :=
    ⟨Matrix.mulVec (B⁻¹).val g'.v,
     ⟨(MulAut.conj B).symm g'.m.1, by
       rcases g'.m with ⟨m', ⟨m₀, hm₀, hm_eq⟩⟩
       have hcancel : (MulAut.conj B).symm m' = m₀ :=
         (MulAut.conj B).symm_apply_eq.mpr hm_eq.symm
       rwa [hcancel]⟩⟩
  left_inv g := by
    ext1
    · simp [Matrix.mulVec_mulVec]
    · ext1
      dsimp
      group
  right_inv g' := by
    ext1
    · simp [Matrix.mulVec_mulVec]
    · ext1
      dsimp
      group
  map_mul' a b := by
    ext1
    · simp only [mul_v, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      congr 2
      change B.val * a.m.1.val = (B * a.m.1 * B⁻¹).val * B.val
      simp [mul_assoc]
    · ext1
      simp [map_mul]

end AffineGroup

end AffineSemidirect

/-! ## Explicit Construction of $SD_{16} = \mathrm{CO}_2(\mathbb{F}_3)$ and $G_{144}$ -/

section G144Construction

/-- Decidable predicate characterizing the $16$ conformal orthogonal matrices
$M \in \mathrm{Mat}_{2 \times 2}(\mathbb{F}_3)$ satisfying $M^T M = \pm I$. -/
def isSD16Mat (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Prop :=
  M.transpose * M = 1 ∨ M.transpose * M = -1

instance instDecidablePredIsSD16Mat : DecidablePred isSD16Mat :=
  fun _ => instDecidableOr

/-- Explicit reflection matrix $s = \mathrm{diag}(1, 2) \in \mathrm{Mat}_{2 \times 2}(\mathbb{F}_3)$
defined directly as a function for fast kernel reduction. -/
def sMatF3 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  fun i j => if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)

/-- Right-inverse identity on $2 \times 2$ matrices over $\mathbb{F}_3$: if $M^T M = I$, then
$M M^T = I$. -/
theorem sd16Mat_mul_transpose_of_pos :
    ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3), M.transpose * M = 1 → M * M.transpose = 1 := by
  decide

/-- Right-inverse identity on $2 \times 2$ matrices over $\mathbb{F}_3$: if $M^T M = -I$, then
$M (-M^T) = I$. -/
theorem sd16Mat_mul_neg_transpose_of_neg :
    ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3), M.transpose * M = -1 → M * (-M.transpose) = 1 := by
  decide

/-- The Sylow $2$-subgroup $SD_{16} \le \mathrm{GL}_2(\mathbb{F}_3)$ of order $16$, realized as
all invertible matrices $M \in \mathrm{GL}_2(\mathbb{F}_3)$ with $M^T M = \pm I$. -/
def SD16Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) where
  carrier := {M | isSD16Mat M.val}
  one_mem' := Or.inl (by simp)
  mul_mem' {A B} hA hB := by
    change isSD16Mat (A.val * B.val)
    unfold isSD16Mat at hA hB ⊢
    rw [Matrix.transpose_mul]
    have hassoc : B.val.transpose * A.val.transpose * (A.val * B.val) =
        B.val.transpose * (A.val.transpose * A.val) * B.val := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
    · left; rw [hA1, Matrix.mul_one, hB1]
    · right; rw [hA1, Matrix.mul_one, hB2]
    · right; rw [hA2, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hB1]
    · left; rw [hA2, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hB2, neg_neg]
  inv_mem' {A} hA := by
    change isSD16Mat (A⁻¹).val
    unfold isSD16Mat at hA ⊢
    rcases hA with hA1 | hA2
    · have hinv : (A⁻¹).val = A.val.transpose := by
        calc
          (A⁻¹).val = (A.val.transpose * A.val) * (A⁻¹).val := by rw [hA1, Matrix.one_mul]
          _ = A.val.transpose * (A.val * (A⁻¹).val) := by rw [Matrix.mul_assoc]
          _ = A.val.transpose := by simp
      left
      rw [hinv, Matrix.transpose_transpose]
      exact sd16Mat_mul_transpose_of_pos A.val hA1
    · have hinv : (A⁻¹).val = -A.val.transpose := by
        calc
          (A⁻¹).val = -((-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) * (A⁻¹).val) := by simp
          _ = -((A.val.transpose * A.val) * (A⁻¹).val) := by rw [hA2]
          _ = -(A.val.transpose * (A.val * (A⁻¹).val)) := by rw [Matrix.mul_assoc]
          _ = -A.val.transpose := by simp
      right
      rw [hinv, Matrix.transpose_neg, Matrix.transpose_transpose, neg_mul_neg]
      have hmul := sd16Mat_mul_neg_transpose_of_neg A.val hA2
      rw [Matrix.mul_neg] at hmul
      exact neg_eq_iff_eq_neg.mp hmul

/-- Explicit computable equivalence between `↥SD16Subgroup` and the subtype of $2 \times 2$
matrices over $\mathbb{F}_3$ satisfying `isSD16Mat`. -/
def sd16EquivMatSubtype :
    ↥SD16Subgroup ≃ {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M} where
  toFun A := ⟨A.1.val, A.2⟩
  invFun M :=
    ⟨{ val := M.1
       inv := if M.1.transpose * M.1 = 1 then M.1.transpose else -M.1.transpose
       val_inv := by
         split_ifs with h1
         · exact sd16Mat_mul_transpose_of_pos M.1 h1
         · exact sd16Mat_mul_neg_transpose_of_neg M.1 (M.2.resolve_left h1)
       inv_val := by
         split_ifs with h1
         · exact h1
         · rw [Matrix.neg_mul, M.2.resolve_left h1, neg_neg] },
     M.2⟩
  left_inv _ := by
    ext1
    ext1
    rfl
  right_inv _ := by
    ext1
    rfl

instance instFintypeSD16 : Fintype ↥SD16Subgroup :=
  Fintype.ofEquiv _ sd16EquivMatSubtype.symm

theorem fintypeCard_sd16MatSubtype :
    Fintype.card {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M} = 16 := by
  decide

theorem card_SD16Subgroup : Nat.card ↥SD16Subgroup = 16 := by
  rw [Nat.card_congr sd16EquivMatSubtype, Nat.card_eq_fintype_card, fintypeCard_sd16MatSubtype]

theorem fintypeCard_SD16Subgroup : Fintype.card ↥SD16Subgroup = 16 := by
  rw [← Nat.card_eq_fintype_card, card_SD16Subgroup]

theorem isPGroup_SD16Subgroup : IsPGroup 2 ↥SD16Subgroup :=
  IsPGroup.of_card (n := 4) (by rw [card_SD16Subgroup]; norm_num)

/-- The $144$-element affine counterexample group $G_{144} = \mathbb{F}_3^2 \rtimes SD_{16}$. -/
abbrev G144 : Type := AffineGroup 3 2 SD16Subgroup

/-- Exact order $|G_{144}| = 144$. -/
theorem card_G144 : Nat.card G144 = 144 := by
  rw [AffineGroup.card_eq, card_SD16Subgroup]
  norm_num

theorem fintypeCard_G144 : Fintype.card G144 = 144 := by
  rw [← Nat.card_eq_fintype_card, card_G144]

/-- The central involution $-I = \mathrm{diag}(2, 2) \in SD_{16}$. -/
def negOneSD16 : ↥SD16Subgroup :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ),
   Or.inl (by decide)⟩

/-- The reflection $s = \mathrm{diag}(1, 2) \in SD_{16}$ of order $2$. -/
def reflMatSD16 : ↥SD16Subgroup :=
  ⟨{ val := sMatF3
     inv := sMatF3
     val_inv := by decide
     inv_val := by decide },
   Or.inl (by decide)⟩

theorem reflMatSD16_sq : reflMatSD16 * reflMatSD16 = 1 := by
  ext1
  ext1
  change sMatF3 * sMatF3 = 1
  decide

/-- The reflection element $(0, s) \in G_{144}$ whose conjugacy class is a non-hypercentral
dominant vertex of $\mathcal{NCC}(G_{144})$. -/
def reflS : G144 := ⟨0, reflMatSD16⟩

theorem reflS_ne_one : reflS ≠ 1 := by
  intro h
  have hm : reflMatSD16 = 1 := congrArg AffineGroup.m h
  have hmat : sMatF3 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    congrArg Units.val (congrArg Subtype.val hm)
  have h11 : sMatF3 1 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 1 :=
    congrFun (congrFun hmat 1) 1
  revert h11
  decide

theorem reflS_sq_eq_one : reflS ^ 2 = 1 := by
  rw [sq]
  ext1
  · simp [reflS]
  · exact reflMatSD16_sq

theorem orderOf_reflS : orderOf reflS = 2 :=
  orderOf_eq_prime reflS_sq_eq_one reflS_ne_one

/-- Every vector $v \in \mathbb{F}_3^2$ is mapped by some $M \in SD_{16}$ into the fixed-point axis
$\{(c, 0) : c \in \mathbb{F}_3\}$ of the reflection $s = \mathrm{diag}(1, 2)$. -/
theorem sd16_transitive_to_refl_axis :
    ∀ v : Fin 2 → ZMod 3,
      ∃ M : {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M},
        Matrix.mulVec sMatF3 (Matrix.mulVec M.1 v) = Matrix.mulVec M.1 v := by
  decide

/-- **Main Theorem 2(a)**: The reflection conjugacy class $(0, s)^{G_{144}}$ is a dominant vertex
of $\mathcal{NCC}(G_{144})$. -/
theorem reflS_mem_dominantVertices_nccGraph :
    ConjClasses.mk reflS ∈ dominantVertices (nccGraph G144) := by
  have hpow : reflS ^ (2 ^ 1) = 1 := by simpa using reflS_sq_eq_one
  rw [mem_dominantVertices_nccGraph_of_pow_prime_pow_iff Nat.prime_two hpow]
  intro u hu_cop
  have hm_dvd_u : orderOf u.m ∣ orderOf u :=
    orderOf_map_dvd (AffineGroup.projHom 3 2 SD16Subgroup) u
  have hm_dvd_16 : orderOf u.m ∣ 16 := by
    have hdvd := orderOf_dvd_natCard u.m
    rwa [card_SD16Subgroup] at hdvd
  have hm_cop : Nat.Coprime (2 ^ 4) (orderOf u.m) :=
    (hu_cop.pow_left 4).coprime_dvd_right hm_dvd_u
  have hm_ord1 : orderOf u.m = 1 :=
    Nat.eq_one_of_dvd_coprimes hm_cop (by simpa using hm_dvd_16) dvd_rfl
  have hm_eq1 : u.m = 1 := orderOf_eq_one_iff.mp hm_ord1
  have hu_eq : u = ⟨u.v, 1⟩ := by
    ext1
    · rfl
    · exact hm_eq1
  obtain ⟨Msub, hMfixed⟩ := sd16_transitive_to_refl_axis u.v
  let M : ↥SD16Subgroup := sd16EquivMatSubtype.symm Msub
  have hMval : M.1.val = Msub.1 := rfl
  refine ⟨⟨0, M⟩, ?_⟩
  rw [hu_eq, AffineGroup.conj_trans]
  change Commute (⟨0, reflMatSD16⟩ : G144) ⟨Matrix.mulVec M.1.val u.v, 1⟩
  rw [AffineGroup.commute_trans_iff]
  simpa [reflMatSD16, hMval] using hMfixed

/-- **Main Theorem 2(b)**: $G_{144}$ is centreless ($Z(G_{144}) = \bot$) and has trivial
hypercentre ($Z_\infty(G_{144}) = \bot$). -/
theorem center_G144_eq_bot : Subgroup.center G144 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have hc_neg : (⟨0, negOneSD16⟩ : G144) * g = g * ⟨0, negOneSD16⟩ :=
    Subgroup.mem_center_iff.mp hg ⟨0, negOneSD16⟩
  have hv_eq : Matrix.mulVec negOneSD16.1.val g.v = g.v := by
    have hv := congrArg AffineGroup.v hc_neg
    simpa [Matrix.mulVec_zero] using hv
  have hv_zero : g.v = 0 := by
    have hcheck : ∀ v : Fin 2 → ZMod 3,
        Matrix.mulVec (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ)).val v = v →
          v = 0 := by decide
    exact hcheck g.v hv_eq
  have hm_fix : ∀ w : Fin 2 → ZMod 3, Matrix.mulVec g.m.1.val w = w := by
    intro w
    have hc_w : Commute g ⟨w, 1⟩ := (Subgroup.mem_center_iff.mp hg ⟨w, 1⟩).symm
    have hg_rw : g = ⟨0, g.m⟩ := by ext1; exact hv_zero; rfl
    rw [hg_rw] at hc_w
    exact (AffineGroup.commute_trans_iff 0 w g.m).mp hc_w
  have hm_one : g.m = 1 := by
    have hmat_id : ∀ M : {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M},
        (∀ w : Fin 2 → ZMod 3, Matrix.mulVec M.1 w = w) → M.1 = 1 := by decide
    have hval1 : g.m.1.val = 1 := hmat_id (sd16EquivMatSubtype g.m) hm_fix
    ext1
    ext1
    exact hval1
  ext1
  · exact hv_zero
  · exact hm_one

theorem hypercentre_G144_eq_bot : hypercentre G144 = ⊥ :=
  hypercentre_eq_bot_iff_center_eq_bot.mpr center_G144_eq_bot

/-- Explicit witness $h = ((0, 1), I)$ proving directly that $(0, s) \notin \operatorname{Nil}(G_{144})$. -/
theorem reflS_not_mem_baerNilRadical : reflS ∉ baerNilRadical G144 := by
  intro hbaer
  let e1 : Fin 2 → ZMod 3 := fun i => if i = 0 then 0 else 1
  let h : G144 := ⟨e1, 1⟩
  have hnil : Group.IsNilpotent ↥(Subgroup.closure ({reflS, h} : Set G144)) := hbaer h
  let K : Subgroup G144 := Subgroup.closure ({reflS, h} : Set G144)
  have : Group.IsNilpotent K := hnil
  let sK : K := ⟨reflS, Subgroup.subset_closure (Set.mem_insert reflS {h})⟩
  let hK : K := ⟨h, Subgroup.subset_closure (Set.mem_insert_of_mem reflS (Set.mem_singleton h))⟩
  have hs_ord : orderOf sK = 2 := by
    rw [Subgroup.orderOf_mk, orderOf_reflS]
  have hh_ne1 : h ≠ 1 := by
    intro heq
    have hv : e1 1 = (0 : Fin 2 → ZMod 3) 1 := congrFun (congrArg AffineGroup.v heq) 1
    revert hv
    decide
  have hh_cub : h ^ 3 = 1 := AffineGroup.trans_pow_three_eq_one e1
  have hh_ord : orderOf hK = 3 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime hh_cub hh_ne1
  have hcop : (orderOf sK).Coprime (orderOf hK) := by
    rw [hs_ord, hh_ord]
    decide
  have hcomm : Commute reflS h := by
    have hc := Group.IsNilpotent.commute_of_orderOf_coprime hcop
    simpa [Commute, SemiconjBy, sK, hK] using congrArg Subtype.val hc.eq
  have hfix : Matrix.mulVec sMatF3 e1 = e1 :=
    (AffineGroup.commute_trans_iff 0 e1 reflMatSD16).mp hcomm
  have hcoord : (Matrix.mulVec sMatF3 e1) 1 = e1 1 := congrFun hfix 1
  revert hcoord
  decide

/-! ### Algebraic Classification of All Dominant Vertices of $\mathcal{NCC}(G_{144})$ -/

/-- No non-identity pure translation `⟨v, 1⟩` ($v \neq 0$) represents a dominant vertex of
$\mathcal{NCC}(G_{144})$, because its centralizer misses the conjugacy class of $(0, -I)$. -/
theorem trans_not_mem_dominantVertices_nccGraph_G144 {v : Fin 2 → ZMod 3} (hv : v ≠ 0) :
    ConjClasses.mk (⟨v, 1⟩ : G144) ∉ dominantVertices (nccGraph G144) := by
  intro hdom
  have hpow3 : (⟨v, 1⟩ : G144) ^ (3 ^ 1) = 1 := by
    rw [pow_one]
    exact AffineGroup.trans_pow_three_eq_one v
  have hmeet :=
    (mem_dominantVertices_nccGraph_of_pow_prime_pow_iff (by decide : Nat.Prime 3) hpow3).mp hdom
  let u : G144 := ⟨0, negOneSD16⟩
  have hu_sq : u ^ 2 = 1 := by
    rw [sq]
    ext1
    · simp [u]
    · ext1
      ext1
      change (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ)).val *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ)).val = 1
      decide
  have hu_cop : Nat.Coprime 3 (orderOf u) :=
    (by decide : Nat.Coprime 3 2).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hu_sq)
  obtain ⟨x, hcomm⟩ := hmeet u hu_cop
  have hxm : (x * u * x⁻¹).m = negOneSD16 := by
    ext1
    change x.m.1 * negOneSD16.1 * (x.m⁻¹).1 = negOneSD16.1
    have hsc : negOneSD16.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ) := rfl
    rw [hsc, ← Matrix.GeneralLinearGroup.scalar_commute (-1 : (ZMod 3)ˣ) x.m.1, mul_assoc]
    have hmul1 : x.m.1 * (x.m⁻¹).1 = 1 :=
      Subgroup.coe_mul SD16Subgroup x.m x.m⁻¹ ▸ congrArg Subtype.val (mul_inv_cancel x.m)
    rw [hmul1, mul_one]
  have hv_comm : v + (x * u * x⁻¹).v = (x * u * x⁻¹).v + Matrix.mulVec negOneSD16.1.val v := by
    have hv_eq := congrArg AffineGroup.v hcomm.eq
    simpa [Matrix.one_mulVec, hxm] using hv_eq
  have hv_zero : v = 0 := by
    have hcheck : ∀ (v w : Fin 2 → ZMod 3),
        v + w = w + Matrix.mulVec (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ)).val v →
          v = 0 := by decide
    exact hcheck v (x * u * x⁻¹).v hv_comm
  exact hv hv_zero

/-- Every non-identity matrix $M \in SD_{16}$ fixing a nonzero vector of $\mathbb{F}_3^2$ is
conjugate in $SD_{16}$ to $s = \mathrm{diag}(1, 2)$. -/
theorem sd16_conj_refl_of_has_fixed_point :
    ∀ M : {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M},
      M.1 ≠ 1 →
      (∃ w : Fin 2 → ZMod 3, w ≠ 0 ∧ Matrix.mulVec M.1 w = w) →
      ∃ C : {C : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat C},
        C.1 * M.1 = sMatF3 * C.1 := by
  decide

/-- Pure finite linear algebra: if $M \in \mathrm{Mat}_{2 \times 2}(\mathbb{F}_3)$ fixes no nonzero
vector of $\mathbb{F}_3^2$, then $u \mapsto u - M u$ is injective and hence surjective on the finite
set $\mathbb{F}_3^2$. -/
theorem fpf_sub_mulVec_surjective {M : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hfpf : ∀ w : Fin 2 → ZMod 3, w ≠ 0 → Matrix.mulVec M w ≠ w)
    (v : Fin 2 → ZMod 3) :
    ∃ u : Fin 2 → ZMod 3, u + v - Matrix.mulVec M u = 0 := by
  let φ : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) := fun u => u - Matrix.mulVec M u
  have hinj : Function.Injective φ := by
    intro u₁ u₂ heq
    by_contra hne
    have hdiff_nz : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hfix : Matrix.mulVec M (u₁ - u₂) = u₁ - u₂ := by
      have h0 : (u₁ - Matrix.mulVec M u₁) - (u₂ - Matrix.mulVec M u₂) = 0 :=
        sub_eq_zero.mpr heq
      have h1 : (u₁ - u₂) - Matrix.mulVec M (u₁ - u₂) = 0 := by
        rw [Matrix.mulVec_sub]
        abel_nf at h0 ⊢
        exact h0
      exact (sub_eq_zero.mp h1).symm
    exact hfpf (u₁ - u₂) hdiff_nz hfix
  obtain ⟨u, hu⟩ := (Finite.surjective_of_injective hinj) (-v)
  refine ⟨u, ?_⟩
  dsimp [φ] at hu
  calc
    u + v - Matrix.mulVec M u = (u - Matrix.mulVec M u) + v := by abel
    _ = -v + v := by rw [hu]
    _ = 0 := neg_add_cancel v

/-- **Main Theorem 2(c)**: The dominant vertex set of $\mathcal{NCC}(G_{144})$ is **precisely**
$\{1^{G_{144}}, (0, s)^{G_{144}}\}$. -/
theorem dominantVertices_nccGraph_G144_eq :
    dominantVertices (nccGraph G144) = {ConjClasses.mk 1, ConjClasses.mk reflS} := by
  classical
  apply Set.Subset.antisymm
  · intro C hC
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    by_cases hm1 : g.m = 1
    · -- Case 1: `g.m = 1` (pure translation).
      by_cases hv0 : g.v = 0
      · have hg1 : g = 1 := by ext1; exact hv0; exact hm1
        rw [hg1]
        exact Set.mem_insert _ _
      · have hgeq : g = ⟨g.v, 1⟩ := by ext1; rfl; exact hm1
        rw [hgeq] at hC
        exact False.elim (trans_not_mem_dominantVertices_nccGraph_G144 hv0 hC)
    · by_cases hfix : ∃ w : Fin 2 → ZMod 3, w ≠ 0 ∧ Matrix.mulVec g.m.1.val w = w
      · -- Case 2: `g.m ≠ 1` fixes a nonzero vector, so `g.m` is conjugate in `SD16` to `sMatF3`.
        have hm1_mat : (sd16EquivMatSubtype g.m).1 ≠ 1 := by
          intro h
          apply hm1
          ext1; ext1; exact h
        obtain ⟨Csub, hCconj⟩ :=
          sd16_conj_refl_of_has_fixed_point (sd16EquivMatSubtype g.m) hm1_mat hfix
        let Cmat : ↥SD16Subgroup := sd16EquivMatSubtype.symm Csub
        have hCm : Cmat * g.m * Cmat⁻¹ = reflMatSD16 := by
          apply mul_inv_eq_iff_eq_mul.mpr
          ext1; ext1
          exact hCconj
        let g₁ : G144 := (⟨0, Cmat⟩ : G144) * g * (⟨0, Cmat⟩ : G144)⁻¹
        have hg₁m : g₁.m = reflMatSD16 := by
          simpa [g₁] using hCm
        let tVec : Fin 2 → ZMod 3 := fun i => if i = 0 then 0 else g₁.v 1
        let axisVec : Fin 2 → ZMod 3 := fun i => if i = 0 then g₁.v 0 else 0
        let t : G144 := ⟨tVec, 1⟩
        let g₂ : G144 := t * g₁ * t⁻¹
        have hg₂ : g₂ = ⟨axisVec, reflMatSD16⟩ := by
          ext1
          · have hkill : ∀ v : Fin 2 → ZMod 3,
                (fun i : Fin 2 => if i = 0 then (0 : ZMod 3) else v 1) + v +
                  Matrix.mulVec sMatF3 (-(fun i : Fin 2 => if i = 0 then 0 else v 1)) =
                (fun i : Fin 2 => if i = 0 then v 0 else 0) := by decide
            simpa [g₂, t, tVec, axisVec, hg₁m, reflMatSD16, Matrix.one_mulVec, add_assoc]
              using hkill g₁.v
          · simp [g₂, t, hg₁m]
        have hmk_eq : ConjClasses.mk g₂ = ConjClasses.mk g := by
          rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
          refine ⟨(t * ⟨0, Cmat⟩)⁻¹, ?_⟩
          dsimp [g₂, g₁]
          group
        by_cases ha0 : g₁.v 0 = 0
        · have hg₂_refl : g₂ = reflS := by
            rw [hg₂, reflS]
            ext1
            · ext i; fin_cases i <;> simp [axisVec, ha0]
            · rfl
          rw [← hmk_eq, hg₂_refl]
          exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · have hdom₂ : ConjClasses.mk g₂ ∈ dominantVertices (nccGraph G144) := by
            rwa [hmk_eq]
          have hdom_sq : ConjClasses.mk (g₂ ^ 2) ∈ dominantVertices (nccGraph G144) :=
            dominantVertices_nccGraph_pow hdom₂ 2
          let sqVec : Fin 2 → ZMod 3 := fun i => if i = 0 then g₁.v 0 + g₁.v 0 else 0
          have hg₂_sq : g₂ ^ 2 = ⟨sqVec, 1⟩ := by
            rw [sq, hg₂]
            ext1
            · have hvec : ∀ a : ZMod 3,
                  (fun i : Fin 2 => if i = 0 then a else 0) +
                    Matrix.mulVec sMatF3 (fun i : Fin 2 => if i = 0 then a else 0) =
                  (fun i : Fin 2 => if i = 0 then a + a else 0) := by decide
              exact hvec (g₁.v 0)
            · exact reflMatSD16_sq
          have hnz : sqVec ≠ 0 := by
            have h2a : ∀ a : ZMod 3, a ≠ 0 → a + a ≠ 0 := by decide
            intro hz
            exact h2a (g₁.v 0) ha0 (congrFun hz 0)
          rw [hg₂_sq] at hdom_sq
          exact False.elim (trans_not_mem_dominantVertices_nccGraph_G144 hnz hdom_sq)
      · -- Case 3: `g.m` fixes no nonzero vector of `𝔽₃²`, so `g` is conjugate to `⟨0, g.m⟩`
        -- (a `2`-element), which fails Theorem 1A against `⟨e0, 1⟩` of order `3`.
        have hfpf : ∀ w : Fin 2 → ZMod 3, w ≠ 0 → Matrix.mulVec g.m.1.val w ≠ w :=
          fun w hw heq => hfix ⟨w, hw, heq⟩
        obtain ⟨u, hu⟩ := fpf_sub_mulVec_surjective hfpf g.v
        have hconj_zero : (⟨u, 1⟩ : G144) * g * (⟨u, 1⟩ : G144)⁻¹ = ⟨0, g.m⟩ := by
          ext1
          · simp only [AffineGroup.mul_v, AffineGroup.mul_m, AffineGroup.inv_v,
              one_mul, inv_one, Subgroup.coe_one, Units.val_one, Matrix.one_mulVec,
              Matrix.mulVec_neg]
            simpa [sub_eq_add_neg, add_assoc] using hu
          · simp
        have hdom0 : ConjClasses.mk (⟨0, g.m⟩ : G144) ∈ dominantVertices (nccGraph G144) := by
          have hmk : ConjClasses.mk (⟨0, g.m⟩ : G144) = ConjClasses.mk g := by
            rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
            exact ⟨(⟨u, 1⟩ : G144)⁻¹, by rw [← hconj_zero]; group⟩
          rwa [hmk]
        have hpow16 : (⟨0, g.m⟩ : G144) ^ (2 ^ 4) = 1 := by
          have hm16 : g.m ^ 16 = 1 := by
            rw [← card_SD16Subgroup]
            exact pow_card_eq_one'
          have hv0_pow : ∀ k : ℕ, (⟨0, g.m⟩ : G144) ^ k = ⟨0, g.m ^ k⟩ := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [pow_succ, ih, pow_succ]
              ext1
              · simp [Matrix.mulVec_zero]
              · rfl
          rw [show 2 ^ 4 = 16 by norm_num, hv0_pow 16, hm16]
          rfl
        have hmeet :=
          (mem_dominantVertices_nccGraph_of_pow_prime_pow_iff Nat.prime_two hpow16).mp hdom0
        let e0 : Fin 2 → ZMod 3 := fun i => if i = 0 then 1 else 0
        let w₀ : G144 := ⟨e0, 1⟩
        have hw₀_cub : w₀ ^ 3 = 1 := AffineGroup.trans_pow_three_eq_one e0
        have hw₀_cop : Nat.Coprime 2 (orderOf w₀) :=
          (by decide : Nat.Coprime 2 3).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hw₀_cub)
        obtain ⟨x, hcomm⟩ := hmeet w₀ hw₀_cop
        rw [AffineGroup.conj_trans, AffineGroup.commute_trans_iff] at hcomm
        have hwnz : Matrix.mulVec x.m.1.val e0 ≠ 0 := by
          intro hz
          have h10 : e0 = 0 := by
            calc
              e0 = Matrix.mulVec ((x.m⁻¹).1.val * x.m.1.val) e0 := by simp
              _ = Matrix.mulVec (x.m⁻¹).1.val (Matrix.mulVec x.m.1.val e0) := by
                rw [Matrix.mulVec_mulVec]
              _ = 0 := by rw [hz, Matrix.mulVec_zero]
          have coord := congrFun h10 0
          revert coord
          decide
        exact False.elim (hfpf _ hwnz hcomm)
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with rfl | hrefl
    · exact one_mem_dominantVertices_nccGraph G144
    · rw [Set.mem_singleton_iff.mp hrefl]
      exact reflS_mem_dominantVertices_nccGraph

/-- Exact determination $\operatorname{Nil}(G_{144}) = \{1\}$. -/
theorem baerNilRadical_G144_eq_singleton_one :
    baerNilRadical G144 = {(1 : G144)} := by
  apply Set.Subset.antisymm
  · intro g hg
    have hdom : ConjClasses.mk g ∈ dominantVertices (nccGraph G144) :=
      baerNilRadical_image_subset_dominantVertices_nccGraph ⟨g, hg, rfl⟩
    rw [dominantVertices_nccGraph_G144_eq] at hdom
    rcases Set.mem_insert_iff.mp hdom with hg1 | hgs
    · rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at hg1
      exact Set.mem_singleton_iff.mpr hg1
    · rw [Set.mem_singleton_iff, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hgs
      obtain ⟨c, hc⟩ := hgs
      -- `c * g * c⁻¹ = reflS`, so `baerNilRadical` conjugation-invariance puts `reflS ∈ baerNilRadical`!
      have hrefl_mem : reflS ∈ baerNilRadical G144 := by
        intro h
        have hnil := hg (c⁻¹ * h * c)
        have hconj := (isNilpotent_closure_pair_conj c g (c⁻¹ * h * c)).mpr hnil
        have hc2 : c * (c⁻¹ * h * c) * c⁻¹ = h := by group
        rwa [hc, hc2] at hconj
      exact False.elim (reflS_not_mem_baerNilRadical hrefl_mem)
  · intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact one_mem_baerNilRadical

/-- **Main Theorem 2(d) (Disproof of Hypercentre Equality for Problem 2.5)**: for $G_{144}$,
$\operatorname{Cl}(Z_\infty(G_{144})) = \operatorname{Cl}(\operatorname{Nil}(G_{144})) = \{1^{G_{144}}\}
\subsetneq DV(\mathcal{NCC}(G_{144}))$. -/
theorem hypercentre_classes_ne_dominantVertices_nccGraph_G144 :
    ConjClasses.mk '' (hypercentre G144 : Set G144) ≠ dominantVertices (nccGraph G144) := by
  intro heq
  have hrefl : ConjClasses.mk reflS ∈ ConjClasses.mk '' (hypercentre G144 : Set G144) := by
    rw [heq, dominantVertices_nccGraph_G144_eq]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rcases hrefl with ⟨z, hz, hmk⟩
  have hz1 : z = 1 := by
    have hzb : z ∈ (⊥ : Subgroup G144) := hypercentre_G144_eq_bot ▸ hz
    exact Subgroup.mem_bot.mp hzb
  subst hz1
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right] at hmk
  exact reflS_ne_one hmk

theorem baerNilRadical_classes_ne_dominantVertices_nccGraph_G144 :
    ConjClasses.mk '' baerNilRadical G144 ≠ dominantVertices (nccGraph G144) := by
  intro heq
  have hrefl : ConjClasses.mk reflS ∈ ConjClasses.mk '' baerNilRadical G144 := by
    rw [heq, dominantVertices_nccGraph_G144_eq]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rcases hrefl with ⟨z, hz, hmk⟩
  rw [baerNilRadical_G144_eq_singleton_one, Set.mem_singleton_iff] at hz
  subst hz
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right] at hmk
  exact reflS_ne_one hmk

/-- **Main Theorem 2(e) (Resolution of the $\mathcal{NCC}$-Analogue of Problem 6.1)**:
$G_{144}$ is a non-nilpotent finite group with trivial hypercentre satisfying
$|DV(\mathcal{NCC}(G_{144}))| = 2$. -/
theorem card_dominantVertices_nccGraph_G144 :
    Nat.card ↥(dominantVertices (nccGraph G144)) = 2 := by
  have hne : ConjClasses.mk (1 : G144) ≠ ConjClasses.mk reflS := by
    intro h
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_right] at h
    exact reflS_ne_one h
  rw [dominantVertices_nccGraph_G144_eq]
  simpa [Nat.card_eq_fintype_card] using Set.ncard_pair hne

end G144Construction

/-! ## Affine Orbit–Stabilizer Minimality Theorem ($|G| \ge 144$) -/

section AffineMinimality

/-- Helper: any finite `p`-group (`p` prime) that is non-commutative has cardinality at least
`p ^ 3`. -/
theorem prime_cube_le_card_of_isPGroup_of_not_comm {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p H) (hnc : ¬ IsMulCommutative H) :
    p ^ 3 ≤ Nat.card H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hk3 : 3 ≤ k := by
    by_contra hlt
    interval_cases k
    · rw [pow_zero] at hk
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hk).1
      exact hnc ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
    · rw [pow_one] at hk
      have : IsCyclic H := isCyclic_of_prime_card hk
      exact hnc inferInstance
    · exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hk)
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos hk3

/-- Helper: in any non-commutative group `H` of order `8`, the center `Z(H)` has cardinality `2`
and therefore contains an involution `z ∈ Z(H)` with `z ≠ 1` and `z ^ 2 = 1`. -/
theorem exists_central_involution_of_card_eight_not_comm {H : Type*} [Group H] [Finite H]
    (hcard : Nat.card H = 8) (hnc : ¬ IsMulCommutative H) :
    ∃ z ∈ Subgroup.center H, z ≠ 1 ∧ z ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : Nat.card H = 2 ^ 3 := by omega
  obtain ⟨k, hk_pos, hkZ⟩ := IsPGroup.card_center_eq_prime_pow h8 (by norm_num)
  have hdvd : 2 ^ k ∣ 2 ^ 3 := by
    rw [← hkZ, ← h8]
    exact Subgroup.card_subgroup_dvd_card (Subgroup.center H)
  have hkle : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hdvd
  have hk1 : k = 1 := by
    interval_cases k
    · rfl
    · have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
      rw [hcard, hkZ] at hlag
      have hQ : Nat.card (H ⧸ Subgroup.center H) = 2 := by omega
      have : IsCyclic (H ⧸ Subgroup.center H) := isCyclic_of_prime_card hQ
      exact False.elim (hnc (isMulCommutative_of_isCyclic_quotient_center_self H))
    · have htop : Subgroup.center H = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hkZ, h8])
      refine False.elim (hnc ⟨⟨fun a b => ?_⟩⟩)
      have ha : a ∈ Subgroup.center H := by rw [htop]; trivial
      exact (Subgroup.mem_center_iff.mp ha b).symm
  subst hk1
  rw [pow_one] at hkZ
  have hnt : Nontrivial ↥(Subgroup.center H) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨z, hz⟩, hzne⟩ := exists_ne (1 : ↥(Subgroup.center H))
  refine ⟨z, hz, fun h1 => hzne (Subtype.ext h1), ?_⟩
  have hpow : (⟨z, hz⟩ : ↥(Subgroup.center H)) ^ 2 = 1 := by
    rw [← hkZ]
    exact pow_card_eq_one'
  exact congrArg Subtype.val hpow

/-- Inside `SD16`, `-I` is the unique involution whose centralizer in `SD16` has size `≥ 8`. -/
theorem sd16_involution_eq_neg_one_of_centralizer_ge_eight :
    ∀ z : {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M},
      z.1 ≠ 1 → z.1 * z.1 = 1 →
      8 ≤ (Finset.univ.filter (fun x : {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M} =>
            x.1 * z.1 = z.1 * x.1)).card →
      z.1 = -1 := by
  decide

/-- Every non-identity matrix in `SD16` fixes at most `2` nonzero vectors of `𝔽₃²`. -/
theorem sd16_fixed_nonzero_card_le_two :
    ∀ m : {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M},
      m.1 ≠ 1 →
      (Finset.univ.filter (fun w : Fin 2 → ZMod 3 => w ≠ 0 ∧ Matrix.mulVec m.1 w = w)).card ≤ 2 := by
  decide

/-- Order-72 Orbit–Stabilizer Obstruction: for any non-commutative subgroup `P ≤ SD16Subgroup`
of order `8`, $DV(\mathcal{NCC}(\mathbb{F}_3^2 \rtimes P)) = \{1^G\}$. -/
theorem no_nontrivial_dominant_of_le_sd16_card_eight
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (hP_le : P ≤ SD16Subgroup) (hP_card : Nat.card ↥P = 8) (hnc : ¬ IsMulCommutative ↥P) :
    dominantVertices (nccGraph (AffineGroup 3 2 P)) = {ConjClasses.mk 1} := by
  classical
  obtain ⟨zP, hzZ, hz_ne1, hz_sq⟩ :=
    exists_central_involution_of_card_eight_not_comm hP_card hnc
  let incl : ↥P → {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M} :=
    fun x => ⟨x.1.val, hP_le x.2⟩
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    ext1; ext1
    exact congrArg Subtype.val hab
  let _ : Fintype ↥P := Fintype.ofFinite ↥P
  have hfcardP : Fintype.card ↥P = 8 := by rwa [← Nat.card_eq_fintype_card]
  have hz_neg1 : zP.1.val = -1 := by
    apply sd16_involution_eq_neg_one_of_centralizer_ge_eight (incl zP)
    · intro h1
      apply hz_ne1
      ext1; ext1; exact h1
    · have hz_mul : zP * zP = 1 := by rwa [← sq]
      exact congrArg Units.val (congrArg Subtype.val hz_mul)
    · have himg : Finset.univ.image incl ⊆
          Finset.univ.filter (fun x : {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // isSD16Mat M} =>
            x.1 * (incl zP).1 = (incl zP).1 * x.1) := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hyz : y * zP = zP * y := Subgroup.mem_center_iff.mp hzZ y
        exact congrArg Units.val (congrArg Subtype.val hyz)
      calc
        8 = Fintype.card ↥P := hfcardP.symm
        _ = (Finset.univ.image incl).card := by
          rw [Finset.card_image_of_injective _ hincl_inj, Finset.card_univ]
        _ ≤ _ := Finset.card_le_card himg
  apply Set.Subset.antisymm
  · intro C hC
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    by_contra hg_not1
    have hg_ne1 : g ≠ 1 := fun h => hg_not1 (by rw [h]; exact Set.mem_singleton _)
    have hcard72 : Nat.card (AffineGroup 3 2 P) = 72 := by
      rw [AffineGroup.card_eq, hP_card]; norm_num
    have hord_gt1 : 1 < orderOf g :=
      Nat.lt_of_le_of_ne (orderOf_pos g) (Ne.symm (orderOf_eq_one_iff.not.mpr hg_ne1))
    have hord_dvd72 : orderOf g ∣ 72 := by
      rw [← hcard72]; exact orderOf_dvd_natCard g
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hord_gt1.ne'
    have hp_23 : p = 2 ∨ p = 3 := by
      have hp72 : p ∣ 72 := hp_dvd.trans hord_dvd72
      have hle : p ≤ 72 := Nat.le_of_dvd (by norm_num) hp72
      have hcheck : ∀ p ≤ 72, p.Prime → p ∣ 72 → p = 2 ∨ p = 3 := by decide
      exact hcheck p hle hp_prime hp72
    let g₀ : AffineGroup 3 2 P := g ^ (orderOf g / p)
    have hg₀_ord : orderOf g₀ = p := by
      rw [orderOf_pow g, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd),
        Nat.div_div_self hp_dvd (orderOf_pos g).ne']
    have hg₀_dom : ConjClasses.mk g₀ ∈ dominantVertices (nccGraph (AffineGroup 3 2 P)) :=
      dominantVertices_nccGraph_pow hC (orderOf g / p)
    rcases hp_23 with rfl | rfl
    · -- `orderOf g₀ = 2`: Orbit–Stabilizer `2 * 2 = 4 < 8` obstruction!
      have hg₀_sq : g₀ ^ (2 ^ 1) = 1 := by
        rw [pow_one]
        have hpow := pow_orderOf_eq_one g₀
        rwa [hg₀_ord] at hpow
      have hmeet :=
        (mem_dominantVertices_nccGraph_of_pow_prime_pow_iff Nat.prime_two hg₀_sq).mp hg₀_dom
      have hm_ne1 : g₀.m ≠ 1 := by
        intro hm1
        have hg₀_cub : g₀ ^ 3 = 1 := by
          have hgeq : g₀ = ⟨g₀.v, 1⟩ := by ext1; rfl; exact hm1
          rw [hgeq]
          exact AffineGroup.trans_pow_three_eq_one g₀.v
        have h2dvd3 : 2 ∣ 3 := by
          have hdvd := orderOf_dvd_of_pow_eq_one hg₀_cub
          rwa [hg₀_ord] at hdvd
        norm_num at h2dvd3
      by_cases hm_z : g₀.m = zP
      · let e0 : Fin 2 → ZMod 3 := fun i => if i = 0 then 1 else 0
        let w₀ : AffineGroup 3 2 P := ⟨e0, 1⟩
        have hw₀_cub : w₀ ^ 3 = 1 := AffineGroup.trans_pow_three_eq_one e0
        have hw₀_cop : Nat.Coprime 2 (orderOf w₀) :=
          (by decide : Nat.Coprime 2 3).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hw₀_cub)
        obtain ⟨x, hcomm⟩ := hmeet w₀ hw₀_cop
        rw [AffineGroup.conj_trans, AffineGroup.commute_trans_iff] at hcomm
        have hm_neg : g₀.m.1.val = -1 := by rw [hm_z, hz_neg1]
        rw [hm_neg] at hcomm
        have hzero : Matrix.mulVec x.m.1.val e0 = 0 := by
          have hcheck : ∀ u : Fin 2 → ZMod 3,
              Matrix.mulVec (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) u = u → u = 0 := by decide
          exact hcheck _ hcomm
        have h10 : e0 = 0 := by
          calc
            e0 = Matrix.mulVec ((x.m⁻¹).1.val * x.m.1.val) e0 := by simp
            _ = Matrix.mulVec (x.m⁻¹).1.val (Matrix.mulVec x.m.1.val e0) := by
              rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hzero, Matrix.mulVec_zero]
        have hcoord := congrFun h10 0
        revert hcoord; decide
      · -- `g₀.m ≠ zP`: `{1, zP, g₀.m, zP * g₀.m}` are `4` distinct elements of `C_P(g₀.m)`!
        let CP : Subgroup ↥P := Subgroup.centralizer ({g₀.m} : Set ↥P)
        have h1_CP : (1 : ↥P) ∈ CP := Subgroup.one_mem _
        have hz_CP : zP ∈ CP := fun u hu => by
          rw [Set.mem_singleton_iff.mp hu]
          exact Subgroup.mem_center_iff.mp hzZ g₀.m
        have hm_CP : g₀.m ∈ CP := fun u hu => by rw [Set.mem_singleton_iff.mp hu]
        have hzm_CP : zP * g₀.m ∈ CP := CP.mul_mem hz_CP hm_CP
        have hcard_CP_ge4 : 4 ≤ Fintype.card ↥CP := by
          let a1 : ↥CP := ⟨1, h1_CP⟩
          let a2 : ↥CP := ⟨zP, hz_CP⟩
          let a3 : ↥CP := ⟨g₀.m, hm_CP⟩
          let a4 : ↥CP := ⟨zP * g₀.m, hzm_CP⟩
          let S4 : Finset ↥CP := {a1, a2, a3, a4}
          have hne_12 : a1 ≠ a2 := fun h => hz_ne1 (congrArg Subtype.val h).symm
          have hne_13 : a1 ≠ a3 := fun h => hm_ne1 (congrArg Subtype.val h).symm
          have hne_14 : a1 ≠ a4 := by
            intro h
            have hval : (1 : ↥P) = zP * g₀.m := congrArg Subtype.val h
            have hmz : g₀.m = zP := by
              calc
                g₀.m = zP ^ 2 * g₀.m := by rw [hz_sq, one_mul]
                _ = zP * (zP * g₀.m) := by rw [sq, mul_assoc]
                _ = zP := by rw [← hval, mul_one]
            exact hm_z hmz
          have hne_23 : a2 ≠ a3 := fun h => hm_z (congrArg Subtype.val h).symm
          have hne_24 : a2 ≠ a4 := by
            intro h
            have hval : zP = zP * g₀.m := congrArg (Subtype.val : ↥CP → ↥P) h
            have hmul : zP * 1 = zP * g₀.m := by rwa [mul_one]
            exact hm_ne1 (mul_left_cancel hmul).symm
          have hne_34 : a3 ≠ a4 := by
            intro h
            have hval : g₀.m = zP * g₀.m := congrArg (Subtype.val : ↥CP → ↥P) h
            have hmul : 1 * g₀.m = zP * g₀.m := by rwa [one_mul]
            exact hz_ne1 (mul_right_cancel hmul).symm
          have hnot3 : a3 ∉ ({a4} : Finset ↥CP) := by
            intro hm; exact hne_34 (Finset.mem_singleton.mp hm)
          have hnot2 : a2 ∉ ({a3, a4} : Finset ↥CP) := by
            intro hm
            rcases Finset.mem_insert.mp hm with h | h
            · exact hne_23 h
            · exact hne_24 (Finset.mem_singleton.mp h)
          have hnot1 : a1 ∉ ({a2, a3, a4} : Finset ↥CP) := by
            intro hm
            rcases Finset.mem_insert.mp hm with h | hm'
            · exact hne_12 h
            · rcases Finset.mem_insert.mp hm' with h | h
              · exact hne_13 h
              · exact hne_14 (Finset.mem_singleton.mp h)
          have hS4_card : S4.card = 4 := by
            dsimp [S4]
            rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
              Finset.card_insert_of_notMem hnot3, Finset.card_singleton]
          calc
            4 = S4.card := hS4_card.symm
            _ ≤ (Finset.univ : Finset ↥CP).card := Finset.card_le_univ S4
            _ = Fintype.card ↥CP := Finset.card_univ
        let Q := ↥P ⧸ CP
        have hlagP : Fintype.card ↥P = Fintype.card Q * Fintype.card ↥CP := by
          simpa [Q, Nat.card_eq_fintype_card] using Subgroup.card_eq_card_quotient_mul_card_subgroup CP
        have hQ_le2 : Fintype.card Q ≤ 2 := by
          rw [hfcardP] at hlagP
          nlinarith
        let W : Finset (Fin 2 → ZMod 3) :=
          Finset.univ.filter (fun w : Fin 2 → ZMod 3 => w ≠ 0 ∧ Matrix.mulVec g₀.m.1.val w = w)
        have hW_le2 : W.card ≤ 2 := by
          apply sd16_fixed_nonzero_card_le_two (incl g₀.m)
          intro h1
          apply hm_ne1
          ext1; ext1; exact h1
        let rep : Q → ↥P := Quotient.out
        let orbPiece : Q → Finset (Fin 2 → ZMod 3) := fun q =>
          W.image (fun u => Matrix.mulVec (rep q).1.val u)
        have horb_card : (Finset.univ.biUnion orbPiece).card ≤ 4 := by
          calc
            (Finset.univ.biUnion orbPiece).card ≤ ∑ q : Q, (orbPiece q).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _q : Q, 2 := by
              refine Finset.sum_le_sum fun q _ => ?_
              exact Finset.card_image_le.trans hW_le2
            _ = Fintype.card Q * 2 := by simp
            _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hQ_le2
            _ = 4 := rfl
        let NZ : Finset (Fin 2 → ZMod 3) := Finset.univ.filter (fun w : Fin 2 → ZMod 3 => w ≠ 0)
        have hNZ_card : NZ.card = 8 := by decide
        have hNZ_sub : NZ ⊆ Finset.univ.biUnion orbPiece := by
          intro w hw
          have hwnz : w ≠ 0 := (Finset.mem_filter.mp hw).2
          have hw_cub : (⟨w, 1⟩ : AffineGroup 3 2 P) ^ 3 = 1 :=
            AffineGroup.trans_pow_three_eq_one w
          have hw_cop : Nat.Coprime 2 (orderOf (⟨w, 1⟩ : AffineGroup 3 2 P)) :=
            (by decide : Nat.Coprime 2 3).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hw_cub)
          obtain ⟨x, hcomm⟩ := hmeet ⟨w, 1⟩ hw_cop
          rw [AffineGroup.conj_trans, AffineGroup.commute_trans_iff] at hcomm
          let q' : Q := QuotientGroup.mk (x.m)⁻¹
          have hq'_rel : QuotientGroup.mk (rep q') = (QuotientGroup.mk (x.m)⁻¹ : Q) :=
            Quotient.out_eq q'
          rw [QuotientGroup.eq] at hq'_rel
          let c' : ↥P := (rep q')⁻¹ * (x.m)⁻¹
          have hc'_CP : c' ∈ CP := hq'_rel
          have hxinv : (x.m)⁻¹ = rep q' * c' := by simp [c']
          have hrc_mat : (rep q').1.val * c'.1.val = ((x.m)⁻¹).1.val :=
            congrArg Units.val (congrArg Subtype.val hxinv.symm)
          let u : Fin 2 → ZMod 3 := Matrix.mulVec c'.1.val (Matrix.mulVec x.m.1.val w)
          have hrep_u : Matrix.mulVec (rep q').1.val u = w := by
            dsimp [u]
            rw [Matrix.mulVec_mulVec (Matrix.mulVec x.m.1.val w) (rep q').1.val c'.1.val,
              hrc_mat, Matrix.mulVec_mulVec w ((x.m)⁻¹).1.val x.m.1.val]
            have hinv_mul : ((x.m)⁻¹).1.val * x.m.1.val = 1 :=
              congrArg Units.val (Subgroup.coe_mul P (x.m)⁻¹ x.m ▸
                congrArg Subtype.val (inv_mul_cancel x.m))
            rw [hinv_mul, Matrix.one_mulVec]
          have hu_nz : u ≠ 0 := by
            intro huz
            apply hwnz
            rw [← hrep_u, huz, Matrix.mulVec_zero]
          have hcm_comm : g₀.m.1.val * c'.1.val = c'.1.val * g₀.m.1.val :=
            congrArg Units.val (congrArg Subtype.val (hc'_CP g₀.m (Set.mem_singleton _)))
          have hu_fix : Matrix.mulVec g₀.m.1.val u = u := by
            dsimp [u]
            rw [Matrix.mulVec_mulVec (Matrix.mulVec x.m.1.val w) g₀.m.1.val c'.1.val,
              hcm_comm, ← Matrix.mulVec_mulVec (Matrix.mulVec x.m.1.val w) c'.1.val g₀.m.1.val,
              hcomm]
          have hu_W : u ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_nz, hu_fix⟩
          refine Finset.mem_biUnion.mpr ⟨q', Finset.mem_univ q', ?_⟩
          exact Finset.mem_image.mpr ⟨u, hu_W, hrep_u⟩
        have h8_le_4 : 8 ≤ 4 := by
          calc
            8 = NZ.card := hNZ_card.symm
            _ ≤ (Finset.univ.biUnion orbPiece).card := Finset.card_le_card hNZ_sub
            _ ≤ 4 := horb_card
        norm_num at h8_le_4
    · -- `orderOf g₀ = 3`: projecting `g₀` onto `P` (order `8`) forces `g₀.m = 1` and `g₀.v ≠ 0`,
      -- which fails Theorem 1A against `⟨0, zP⟩` (`= ⟨0, -I⟩`) of order `2`!
      have hm_dvd3 : orderOf g₀.m ∣ 3 := by
        have hdvd := orderOf_map_dvd (AffineGroup.projHom 3 2 P) g₀
        rwa [hg₀_ord] at hdvd
      have hm_dvd8 : orderOf g₀.m ∣ 8 := by
        rw [← hP_card]
        exact orderOf_dvd_natCard g₀.m
      have hm_ord1 : orderOf g₀.m = 1 :=
        Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 8) hm_dvd3 hm_dvd8
      have hm_eq1 : g₀.m = 1 := orderOf_eq_one_iff.mp hm_ord1
      have hv_ne0 : g₀.v ≠ 0 := by
        intro hv0
        have hg₀_1 : g₀ = 1 := by ext1; exact hv0; exact hm_eq1
        rw [hg₀_1, orderOf_one] at hg₀_ord
        norm_num at hg₀_ord
      have hg₀_cub : g₀ ^ (3 ^ 1) = 1 := by
        rw [pow_one]
        have hpow := pow_orderOf_eq_one g₀
        rwa [hg₀_ord] at hpow
      have hmeet :=
        (mem_dominantVertices_nccGraph_of_pow_prime_pow_iff (by decide : Nat.Prime 3) hg₀_cub).mp hg₀_dom
      let u : AffineGroup 3 2 P := ⟨0, zP⟩
      have hu_sq : u ^ 2 = 1 := by
        rw [sq]
        ext1
        · simp [u]
        · simpa [u, sq] using hz_sq
      have hu_cop : Nat.Coprime 3 (orderOf u) :=
        (by decide : Nat.Coprime 3 2).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hu_sq)
      obtain ⟨x, hcomm⟩ := hmeet u hu_cop
      have hxm : (x * u * x⁻¹).m = zP := by
        simp only [AffineGroup.mul_m, AffineGroup.inv_m, u]
        have hcz : x.m * zP = zP * x.m := Subgroup.mem_center_iff.mp hzZ x.m
        rw [hcz, mul_assoc, mul_inv_cancel, mul_one]
      have hv_comm : g₀.v + (x * u * x⁻¹).v =
          (x * u * x⁻¹).v + Matrix.mulVec (-1 : Matrix _ _ _) g₀.v := by
        have hv_eq := congrArg AffineGroup.v hcomm.eq
        simpa [hm_eq1, Matrix.one_mulVec, hxm, hz_neg1] using hv_eq
      have hv0 : g₀.v = 0 := by
        have hcheck : ∀ (v w : Fin 2 → ZMod 3),
            v + w = w + Matrix.mulVec (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) v → v = 0 := by
          decide
        exact hcheck g₀.v (x * u * x⁻¹).v hv_comm
      exact hv_ne0 hv0
  · intro C hC
    rw [Set.mem_singleton_iff.mp hC]
    exact one_mem_dominantVertices_nccGraph _

/-- **Main Theorem 2(f) (Affine Orbit–Stabilizer Minimality Theorem)**:
Let $q$ and $p$ be distinct primes, $d \ge 1$, and $P \le \mathrm{GL}_d(\mathbb{F}_q)$ a $p$-group
such that $G = \mathbb{F}_q^d \rtimes P$ is centreless ($Z(G) = \bot$) and possesses a
non-trivial dominant conjugacy class in $\mathcal{NCC}(G)$ ($DV(\mathcal{NCC}(G)) \neq \{1^G\}$).
Then $|G| \ge 144$, with equality achieved by $G_{144} = \mathbb{F}_3^2 \rtimes SD_{16}$. -/
theorem affine_orbit_stabilizer_minimality {q p d : ℕ} [NeZero q] (hq : q.Prime) (hp : p.Prime)
    (hpq : p ≠ q) (hd : 1 ≤ d)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod q)))
    (hP : IsPGroup p ↥P)
    (hZ : Subgroup.center (AffineGroup q d P) = ⊥)
    (hDV : dominantVertices (nccGraph (AffineGroup q d P)) ≠ {ConjClasses.mk 1}) :
    144 ≤ Nat.card (AffineGroup q d P) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let G := AffineGroup q d P
  -- Step 1: `P` cannot be commutative, otherwise all Sylow subgroups of `G` are commutative.
  have hP_not_comm : ¬ IsMulCommutative ↥P := by
    intro hPcomm
    obtain ⟨k, hkP⟩ := hP.exists_card_eq
    have hall_sylow_ab :
        ∀ (r : ℕ) [Fact r.Prime] (S : Sylow r G), IsMulCommutative ↥(S : Subgroup G) := by
      intro r hr S
      obtain ⟨a, haS⟩ := S.isPGroup.exists_card_eq
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · rw [pow_zero] at haS
        have : Subsingleton ↥(S : Subgroup G) := (Nat.card_eq_one_iff_unique.mp haS).1
        exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
      · have hr_dvd_S : r ∣ Nat.card ↥(S : Subgroup G) := by
          rw [haS]; exact dvd_pow_self r ha_pos.ne'
        have hr_dvd_G : r ∣ q ^ d * p ^ k := by
          rw [← hkP, ← AffineGroup.card_eq]
          exact hr_dvd_S.trans (Subgroup.card_subgroup_dvd_card (S : Subgroup G))
        rcases hr.out.dvd_mul.mp hr_dvd_G with hr_qd | hr_pk
        · have hr_q : r = q :=
            (Nat.prime_dvd_prime_iff_eq hr.out hq).mp (hr.out.dvd_of_dvd_pow hr_qd)
          subst hr_q
          let T : Subgroup G := (AffineGroup.transHom r d P).range
          have hT_equiv : Multiplicative (Fin d → ZMod r) ≃* ↥T :=
            rangeMulEquivOfInjective (AffineGroup.transHom r d P) AffineGroup.transHom_injective
          have hT_card : Nat.card ↥T = r ^ d := by
            rw [← Nat.card_congr hT_equiv.toEquiv]
            simp
          have hT_norm : T.Normal := by
            dsimp [T]
            rw [AffineGroup.range_transHom_eq_ker_projHom]
            infer_instance
          have hT_idx : T.index = p ^ k := by
            have hmul := Subgroup.card_mul_index T
            rw [AffineGroup.card_eq, hT_card, hkP] at hmul
            have hr_pos : 0 < r ^ d := Nat.pow_pos hq.pos
            exact Nat.eq_of_mul_eq_mul_left hr_pos hmul
          have hnot_dvd_T : ¬ r ∣ T.index := by
            rw [hT_idx]
            intro hdvd
            exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)).symm
          let TSyl : Sylow r G := (IsPGroup.of_card hT_card).toSylow hnot_dvd_T
          have : (TSyl : Subgroup G).Normal := hT_norm
          obtain ⟨z, hz⟩ := MulAction.exists_smul_eq G TSyl S
          have hS_eq_T : (S : Subgroup G) = T := by
            have hsm : z • TSyl = TSyl := Sylow.smul_eq_of_normal
            rw [← hz, hsm]
            rfl
          have hST_equiv : ↥T ≃* ↥(S : Subgroup G) := MulEquiv.subgroupCongr hS_eq_T.symm
          have hDomComm : IsMulCommutative (Multiplicative (Fin d → ZMod r)) := inferInstance
          refine ⟨⟨fun x y => ?_⟩⟩
          let e := hT_equiv.trans hST_equiv
          calc
            x * y = e (e.symm x * e.symm y) := by simp [map_mul]
            _ = e (e.symm y * e.symm x) := by rw [hDomComm.is_comm.comm]
            _ = y * x := by simp [map_mul]
        · have hr_p : r = p :=
            (Nat.prime_dvd_prime_iff_eq hr.out hp).mp (hr.out.dvd_of_dvd_pow hr_pk)
          subst hr_p
          let L : Subgroup G := (AffineGroup.linHom q d P).range
          have hL_equiv : ↥P ≃* ↥L :=
            rangeMulEquivOfInjective (AffineGroup.linHom q d P) AffineGroup.linHom_injective
          have hL_card : Nat.card ↥L = r ^ k := by
            rw [← Nat.card_congr hL_equiv.toEquiv, hkP]
          have hL_idx : L.index = q ^ d := by
            have hmul := Subgroup.card_mul_index L
            rw [AffineGroup.card_eq, hL_card, hkP, mul_comm (q ^ d)] at hmul
            have hp_pos : 0 < r ^ k := Nat.pow_pos hp.pos
            exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
          have hnot_dvd_L : ¬ r ∣ L.index := by
            rw [hL_idx]
            intro hdvd
            exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))
          let LSyl : Sylow r G := (IsPGroup.of_card hL_card).toSylow hnot_dvd_L
          let e : ↥P ≃* ↥(S : Subgroup G) := hL_equiv.trans (Sylow.equiv LSyl S)
          refine ⟨⟨fun x y => ?_⟩⟩
          calc
            x * y = e (e.symm x * e.symm y) := by simp [map_mul]
            _ = e (e.symm y * e.symm x) := by rw [hPcomm.is_comm.comm]
            _ = y * x := by simp [map_mul]
    have hdv_center := (dominantVertices_nccGraph_eq_center_of_all_sylow_abelian hall_sylow_ab).1
    rw [hZ] at hdv_center
    have hbot_img : ConjClasses.mk '' ((⊥ : Subgroup G) : Set G) = {ConjClasses.mk (1 : G)} := by
      ext C
      simp
    rw [hbot_img] at hdv_center
    exact hDV hdv_center
  -- Step 2: `p ^ 3 ≤ Nat.card ↥P` and `2 ≤ d`.
  have hp3_le : p ^ 3 ≤ Nat.card ↥P :=
    prime_cube_le_card_of_isPGroup_of_not_comm hp hP hP_not_comm
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    refine hP_not_comm ⟨⟨fun a b => ?_⟩⟩
    ext1; ext1; ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  rw [AffineGroup.card_eq]
  -- Step 3: Arithmetic analysis on `(p, q, d)`.
  by_cases hp2 : p = 2
  · subst hp2
    have hq_ge3 : 3 ≤ q := by
      have := hq.two_le
      omega
    by_cases hq3 : q = 3
    · subst hq3
      by_cases hd_eq2 : d = 2
      · subst hd_eq2
        obtain ⟨k, hkP⟩ := hP.exists_card_eq
        have hk_ge3 : 3 ≤ k := by
          by_contra hklt
          interval_cases k <;> omega
        by_cases hk3 : k = 3
        · subst hk3
          have hP8 : Nat.card ↥P = 8 := by simpa using hkP
          have : Fact (Nat.Prime 3) := ⟨by decide⟩
          have hcard_GL23 : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
            rw [Matrix.card_GL_field 2 (𝔽 := ZMod 3)]
            simp [Fin.prod_univ_two, ZMod.card]
          have hfac48 : (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))).factorization 2 = 4 := by
            rw [hcard_GL23, show (48 : ℕ) = 2 ^ 4 * 3 by norm_num,
              Nat.factorization_mul (by norm_num) (by norm_num),
              Nat.Prime.factorization_pow Nat.prime_two]
            simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
          let SD16Syl : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
            Sylow.ofCard SD16Subgroup (by rw [card_SD16Subgroup, hfac48]; norm_num)
          obtain ⟨QSyl, hP_le_Q⟩ := hP.exists_le_sylow
          obtain ⟨B, hB⟩ := MulAction.exists_smul_eq
            (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) QSyl SD16Syl
          let P' : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := MulAut.conj B • P
          have hP'_le : P' ≤ SD16Subgroup := by
            intro x hx
            rcases hx with ⟨y, hyP, rfl⟩
            have hyQ : y ∈ (QSyl : Subgroup _) := hP_le_Q hyP
            have hsmul : MulAut.conj B y ∈ (MulAut.conj B) • (QSyl : Subgroup _) :=
              Subgroup.smul_mem_pointwise_smul y (MulAut.conj B) (QSyl : Subgroup _) hyQ
            have hQeq : ((B • QSyl : Sylow 2 _) : Subgroup _) = SD16Subgroup :=
              congrArg Sylow.toSubgroup hB
            rw [← Sylow.coe_subgroup_smul, hQeq] at hsmul
            exact hsmul
          let eP : ↥P ≃* ↥P' := Subgroup.equivSMul (MulAut.conj B) P
          have hP'8 : Nat.card ↥P' = 8 := by
            rw [← Nat.card_congr eP.toEquiv, hP8]
          have hP'_nc : ¬ IsMulCommutative ↥P' := by
            intro hcomm'
            refine hP_not_comm ⟨⟨fun a b => ?_⟩⟩
            calc
              a * b = eP.symm (eP a * eP b) := by simp [map_mul]
              _ = eP.symm (eP b * eP a) := by rw [hcomm'.is_comm.comm]
              _ = b * a := by simp [map_mul]
          have hdvP' := no_nontrivial_dominant_of_le_sd16_card_eight P' hP'_le hP'8 hP'_nc
          let eG := AffineGroup.conjLinearEquiv (P := P) B
          have hdvG : dominantVertices (nccGraph G) = {ConjClasses.mk 1} := by
            apply Set.Subset.antisymm
            · intro C hC
              obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
              have hC' : ConjClasses.mk (eG g) ∈ dominantVertices (nccGraph (AffineGroup 3 2 P')) :=
                (mulEquiv_mem_dominantVertices_nccGraph_iff eG g).mpr hC
              rw [hdvP', Set.mem_singleton_iff, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at hC'
              have hg1 : g = 1 := eG.injective (by simpa using hC')
              rw [hg1]
              exact Set.mem_singleton _
            · intro C hC
              rw [Set.mem_singleton_iff.mp hC]
              exact one_mem_dominantVertices_nccGraph G
          exact False.elim (hDV hdvG)
        · have hk_ge4 : 4 ≤ k := by omega
          have h16 : 16 ≤ Nat.card ↥P := by
            rw [hkP]
            calc
              16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge4
          nlinarith
      · have hd_ge3 : 3 ≤ d := by omega
        have h27 : 27 ≤ 3 ^ d :=
          calc
            27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd_ge3
        have h8 : 8 ≤ Nat.card ↥P := by simpa using hp3_le
        nlinarith
    · have hq_ne4 : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
      have hq_ge5 : 5 ≤ q := by omega
      have h25 : 25 ≤ q ^ d :=
        calc
          25 = 5 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge5 2
          _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hd2
      have h8 : 8 ≤ Nat.card ↥P := by simpa using hp3_le
      nlinarith
  · have hp_ge3 : 3 ≤ p := by
      have := hp.two_le
      omega
    by_cases hp3 : p = 3
    · subst hp3
      have h27P : 27 ≤ Nat.card ↥P := by simpa using hp3_le
      by_cases hq2 : q = 2
      · subst hq2
        by_cases hd_eq2 : d = 2
        · subst hd_eq2
          have hle_mat : Nat.card ↥P ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
            let f : ↥P → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun x => x.1.val
            have hfinj : Function.Injective f := fun a b hab => by ext1; ext1; exact hab
            exact Nat.card_le_card_of_injective f hfinj
          rw [Matrix.card_matrix] at hle_mat
          simp at hle_mat
          omega
        · have hd_ge3 : 3 ≤ d := by omega
          have h8q : 8 ≤ 2 ^ d :=
            calc
              8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd_ge3
          nlinarith
      · have hq_ne4 : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
        have hq_ge5 : 5 ≤ q := by
          have := hq.two_le
          omega
        have h25 : 25 ≤ q ^ d :=
          calc
            25 = 5 ^ 2 := by norm_num
            _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge5 2
            _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hd2
        nlinarith
    · have hp_ne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      have hp_ge5 : 5 ≤ p := by omega
      have h125 : 125 ≤ Nat.card ↥P :=
        calc
          125 = 5 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge5 3
          _ ≤ Nat.card ↥P := hp3_le
      have h4q : 4 ≤ q ^ d :=
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
          _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hd2
      nlinarith

end AffineMinimality

end NilpotentConjugacyDominance
