module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import NilpotentConjugacyDominance.Basic

/-!
# Characterization of Dominant Vertices of the Nilpotent Conjugacy Class Graph

This module proves **Main Theorem 1** (Theorems 1A and 1B), resolving **Problem 2.5**
(`Prob-DV-set`) of Cameron, Jannat, Nath, and Sharafdini (*Expositiones Mathematicae* **42**(4)
(2024), 125585) for the nilpotent conjugacy class graph $\mathcal{NCC}(G)$:

* `coprime_primary_split`: canonical natural-power decomposition $h = h_p \cdot h_{p'}$ of any
  element of a finite group into commuting $p$- and $p'$-parts inside $\langle h \rangle$.
* `mem_dominantVertices_nccGraph_prime_pow_iff` (**Theorem 1A — Sylow-in-Centralizer Criterion**):
  for a $p$-element $g \in G$, $g^G \in DV(\mathcal{NCC}(G))$ if and only if $C_G(g)$ meets every
  conjugacy class of $p'$-elements of $G$.
* `dominantVertices_nccGraph_pow` / `dominantVertices_nccGraph_zpow` (**Theorem 1B(i)**):
  $DV(\mathcal{NCC}(G))$ is closed under taking arbitrary powers (and hence primary components).
* `abelian_sylow_prime_pow_dominant_mem_center` (**Theorem 1B(ii) — Abelian-Sylow Obstruction**):
  if $g$ is a $p$-element with $g^G \in DV(\mathcal{NCC}(G))$ and $G$ has an abelian Sylow
  $p$-subgroup, then $g \in Z(G)$.
* `mem_dominantVertices_nccGraph_general_primary_iff` (**Theorem 1B(iii) — General Primary
  Characterization**): exact characterization of $g^G \in DV(\mathcal{NCC}(G))$ for elements $g$
  of arbitrary mixed order via primary components.
* `isMulCommutative_of_isNilpotent_of_all_sylow_abelian`,
  `cccGraph_eq_nccGraph_of_all_sylow_abelian`, and
  `dominantVertices_nccGraph_eq_center_of_cccGraph_eq_nccGraph` /
  `dominantVertices_nccGraph_eq_center_of_all_sylow_abelian`: whenever all Sylow subgroups of $G$
  are abelian (or more generally whenever $\mathcal{CCC}(G) = \mathcal{NCC}(G)$),
  $DV(\mathcal{NCC}(G)) = \operatorname{Cl}(\operatorname{Nil}(G)) = \operatorname{Cl}(Z(G))$ and
  $Z_\infty(G) = Z(G)$.
-/

@[expose] public section

namespace NilpotentConjugacyDominance

open Subgroup
open scoped Pointwise

/-! ## Primary Decomposition of Elements in Finite Groups -/

section PrimaryDecomposition

/-- For a prime `p` and `n ≠ 0`, `ordProj[p] n` and `ordCompl[p] n` are coprime. -/
theorem coprime_ordProj_ordCompl {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    Nat.Coprime (ordProj[p] n) (ordCompl[p] n) :=
  (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)

/-- The canonical natural exponent extracting the `p`-primary component of an element of finite
positive order `n`: congruent to `1` modulo `p^(v_p(n))` and `0` modulo `n / p^(v_p(n))`. -/
def primaryExponent (p n : ℕ) : ℕ :=
  if h : p.Prime ∧ n ≠ 0 then
    (Nat.chineseRemainder (coprime_ordProj_ordCompl h.1 h.2) 1 0).val
  else
    0

/-- The `p`-primary component $g_p = g^{\mathrm{primaryExponent}(p, |g|)}$ of a group element. -/
noncomputable def primaryPart {G : Type*} [Group G] (p : ℕ) (g : G) : G :=
  g ^ primaryExponent p (orderOf g)

theorem primaryExponent_modEq_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    primaryExponent p n ≡ 1 [MOD ordProj[p] n] := by
  have h : p.Prime ∧ n ≠ 0 := ⟨hp, hn⟩
  simpa [primaryExponent, h] using
    (Nat.chineseRemainder (coprime_ordProj_ordCompl hp hn) 1 0).prop.1

theorem primaryExponent_modEq_zero {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    primaryExponent p n ≡ 0 [MOD ordCompl[p] n] := by
  have h : p.Prime ∧ n ≠ 0 := ⟨hp, hn⟩
  simpa [primaryExponent, h] using
    (Nat.chineseRemainder (coprime_ordProj_ordCompl hp hn) 1 0).prop.2

theorem ordCompl_dvd_primaryExponent {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ordCompl[p] n ∣ primaryExponent p n :=
  Nat.modEq_zero_iff_dvd.mp (primaryExponent_modEq_zero hp hn)

theorem primaryPart_mem_zpowers {G : Type*} [Group G] (p : ℕ) (g : G) :
    primaryPart p g ∈ Subgroup.zpowers g :=
  Subgroup.mem_zpowers_iff.mpr ⟨(primaryExponent p (orderOf g) : ℤ), by simp [primaryPart]⟩

theorem commute_primaryPart_left {G : Type*} [Group G] (p : ℕ) {g y : G} (h : Commute g y) :
    Commute (primaryPart p g) y :=
  h.pow_left _

theorem commute_primaryPart_self {G : Type*} [Group G] (p q : ℕ) (g : G) :
    Commute (primaryPart p g) (primaryPart q g) :=
  Commute.pow_pow_self g _ _

theorem orderOf_conj_eq {G : Type*} [Group G] (x h : G) :
    orderOf (x * h * x⁻¹) = orderOf h :=
  MulEquiv.orderOf_eq (MulAut.conj x) h

theorem primaryPart_conj {G : Type*} [Group G] (p : ℕ) (x h : G) :
    primaryPart p (x * h * x⁻¹) = x * primaryPart p h * x⁻¹ := by
  simp [primaryPart, orderOf_conj_eq x h, conj_pow]

theorem primaryPart_pow_ordProj_eq_one {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (g : G) : (primaryPart p g) ^ (ordProj[p] (orderOf g)) = 1 := by
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  obtain ⟨c, hc⟩ := ordCompl_dvd_primaryExponent hp hn
  rw [primaryPart, hc, ← pow_mul, mul_right_comm, mul_comm (ordCompl[p] (orderOf g)),
    Nat.ordProj_mul_ordCompl_eq_self, pow_mul, pow_orderOf_eq_one, one_pow]

theorem primaryPart_isPGroup_zpowers {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (g : G) : IsPGroup p ↥(Subgroup.zpowers (primaryPart p g)) := by
  intro ⟨u, hu⟩
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  refine ⟨(orderOf g).factorization p, ?_⟩
  ext
  push_cast
  have hpow : ((primaryPart p g) ^ z) ^ (p ^ ((orderOf g).factorization p)) =
      ((primaryPart p g) ^ (ordProj[p] (orderOf g))) ^ z := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [hpow, primaryPart_pow_ordProj_eq_one hp g, one_zpow]

/-- Canonical coprime-primary decomposition of any element `h` in a finite group `G` with respect
to a prime `p`: `h = hp_el * hq_el` where `hp_el = primaryPart p h` and `hq_el` are natural powers
of `h`, `hp_el` has `p`-power order, and `hq_el` has order coprime to `p`. -/
theorem coprime_primary_split {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (h : G) :
    ∃ k₁ k₂ : ℕ,
      h ^ k₁ = primaryPart p h ∧
      (h ^ k₁) * (h ^ k₂) = h ∧
      (h ^ k₁) ^ (p ^ ((orderOf h).factorization p)) = 1 ∧
      Nat.Coprime p (orderOf (h ^ k₂)) := by
  let n := orderOf h
  have hn : n ≠ 0 := (orderOf_pos h).ne'
  have hcop : Nat.Coprime (ordProj[p] n) (ordCompl[p] n) := coprime_ordProj_ordCompl hp hn
  let k₁ := primaryExponent p n
  let k₂ := (Nat.chineseRemainder hcop 0 1).val
  have hk₁_q : k₁ ≡ 1 [MOD ordProj[p] n] := primaryExponent_modEq_one hp hn
  have hk₁_m : k₁ ≡ 0 [MOD ordCompl[p] n] := primaryExponent_modEq_zero hp hn
  have hk₂_q : k₂ ≡ 0 [MOD ordProj[p] n] := (Nat.chineseRemainder hcop 0 1).prop.1
  have hk₂_m : k₂ ≡ 1 [MOD ordCompl[p] n] := (Nat.chineseRemainder hcop 0 1).prop.2
  have hsum_q : k₁ + k₂ ≡ 1 [MOD ordProj[p] n] := by simpa using hk₁_q.add hk₂_q
  have hsum_m : k₁ + k₂ ≡ 1 [MOD ordCompl[p] n] := by simpa using hk₁_m.add hk₂_m
  have hsum_n : k₁ + k₂ ≡ 1 [MOD n] := by
    have hmul := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hsum_q, hsum_m⟩
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at hmul
  have hprod : (h ^ k₁) * (h ^ k₂) = h := by
    rw [← pow_add, ← pow_mod_orderOf, show (k₁ + k₂) % n = 1 % n from hsum_n,
      pow_mod_orderOf, pow_one]
  have hp_pow : (h ^ k₁) ^ (p ^ (n.factorization p)) = 1 :=
    primaryPart_pow_ordProj_eq_one hp h
  obtain ⟨c₂, hc₂⟩ := Nat.modEq_zero_iff_dvd.mp hk₂_q
  have hq_pow : (h ^ k₂) ^ (ordCompl[p] n) = 1 := by
    rw [hc₂, ← pow_mul, mul_right_comm, Nat.ordProj_mul_ordCompl_eq_self,
      pow_mul, pow_orderOf_eq_one, one_pow]
  have hq_cop : Nat.Coprime p (orderOf (h ^ k₂)) :=
    (Nat.coprime_ordCompl hp hn).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hq_pow)
  exact ⟨k₁, k₂, rfl, hprod, hp_pow, hq_cop⟩

/-- Multi-prime reconstruction: every element `g` of a finite group is the product over
`p ∈ (orderOf g).primeFactors` of its commuting primary components `primaryPart p g`. -/
theorem prod_primaryPart_eq_self {G : Type*} [Group G] [Finite G] (g : G) :
    ((orderOf g).primeFactors.toList.map (fun p => primaryPart p g)).prod = g := by
  let n := orderOf g
  have hn : n ≠ 0 := (orderOf_pos g).ne'
  let L := n.primeFactors.toList
  have hnodup : L.Nodup := n.primeFactors.nodup_toList
  -- First rewrite the list product of powers of `g` as `g ^ (L.map (primaryExponent · n)).sum`.
  have hpow_list : ∀ l : List ℕ,
      (l.map (fun p => g ^ primaryExponent p n)).prod =
        g ^ (l.map (fun p => primaryExponent p n)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
  change (L.map (fun p => g ^ primaryExponent p n)).prod = g
  rw [hpow_list L]
  -- Show `(L.map (primaryExponent · n)).sum ≡ 1 [MOD ordProj[r] n]` for every `r ∈ L`.
  let s : ℕ → ℕ := fun r => ordProj[r] n
  have hpairwise : L.Pairwise (Function.onFun Nat.Coprime s) := by
    rw [List.pairwise_iff_forall_sublist]
    intro a b hsub
    have hmem_a : a ∈ L := hsub.subset List.mem_cons_self
    have hmem_b : b ∈ L := hsub.subset (List.mem_cons_of_mem a (List.mem_singleton.mpr rfl))
    have hpa : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hmem_a)
    have hpb : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hmem_b)
    have hne : a ≠ b := by
      have hnd : [a, b].Nodup := hsub.nodup hnodup
      intro hab
      exact (List.nodup_cons.mp hnd).1 (List.mem_singleton.mpr hab)
    exact Nat.coprime_pow_primes _ _ hpa hpb hne
  have hmod_each : ∀ r ∈ L,
      (L.map (fun p => primaryExponent p n)).sum ≡ 1 [MOD s r] := by
    intro r hr
    have hpr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hr)
    -- Split `L` around `r`: for `p ≠ r`, `s r ∣ ordCompl[p] n ∣ primaryExponent p n`.
    have hzero_other : ∀ p ∈ L, p ≠ r → primaryExponent p n ≡ 0 [MOD s r] := by
      intro p hpL hpr_ne
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hpL)
      have hdvd_compl : s r ∣ ordCompl[p] n := by
        have hpos : ordCompl[p] n ≠ 0 := (Nat.ordCompl_pos p hn).ne'
        rw [Nat.Prime.pow_dvd_iff_le_factorization hpr hpos, Nat.factorization_ordCompl,
          Finsupp.erase_ne hpr_ne.symm]
      exact Nat.modEq_zero_iff_dvd.mpr
        (hdvd_compl.trans (ordCompl_dvd_primaryExponent hpp hn))
    -- Prove by induction on any `Nodup` sublist `l ⊆ L`.
    have hind : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p ∈ L) →
        (l.map (fun p => primaryExponent p n)).sum ≡ (if r ∈ l then 1 else 0) [MOD s r] := by
      intro l hnd hsub
      induction l with
      | nil => simp [Nat.ModEq.refl]
      | cons p tl ih =>
        obtain ⟨hp_not_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
        have htl := ih hnd_tl (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        by_cases heq : r = p
        · subst heq
          have hr_not : r ∉ tl := hp_not_tl
          simp only [true_or, ↓reduceIte, hr_not] at htl ⊢
          simpa using (primaryExponent_modEq_one hpr hn).add htl
        · have hne' : p ≠ r := Ne.symm heq
          have hp0 : primaryExponent p n ≡ 0 [MOD s r] :=
            hzero_other p (hsub p List.mem_cons_self) hne'
          simp only [heq, false_or]
          simpa using hp0.add htl
    have hres := hind L hnodup (fun _ h => h)
    simpa [hr] using hres
  have hprod_s : (L.map s).prod = n := by
    have hfprod : ∏ r ∈ n.primeFactors, s r = n :=
      Nat.prod_factorization_pow_eq_self hn
    simpa [L, Finset.prod_toList] using hfprod
  have hmod_n : (L.map (fun p => primaryExponent p n)).sum ≡ 1 [MOD n] := by
    have hmod_prod : (L.map (fun p => primaryExponent p n)).sum ≡ 1 [MOD (L.map s).prod] :=
      (Nat.modEq_list_map_prod_iff hpairwise).mpr hmod_each
    rwa [hprod_s] at hmod_prod
  rw [← pow_mod_orderOf, show (L.map (fun p => primaryExponent p n)).sum % n = 1 % n from hmod_n,
    pow_mod_orderOf, pow_one]

end PrimaryDecomposition

/-! ## Theorem 1A: Sylow-in-Centralizer Characterization of Prime-Power Dominant Classes -/

section Theorem1A

/-- Core Sylow-alignment lemma inside a centralizer: if `g` is a `p`-element (`g ^ (p ^ k) = 1`)
whose centralizer meets every conjugacy class of `p'`-elements of `G`, then for EVERY `h : G`,
there exists a conjugate `w * g * w⁻¹` of `g` and a Sylow `p`-subgroup `P` of
`H = centralizer {hq_el}` (where `h = hp_el * hq_el` is the coprime-primary decomposition of `h`)
such that BOTH `w * g * w⁻¹` and `hp_el` lie in `P` while `w * g * w⁻¹` commutes with `hq_el`. -/
theorem exists_sylow_alignment_in_centralizer {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {g : G} {k : ℕ} (hgk : g ^ (p ^ k) = 1)
    (hmeet : ∀ u : G, Nat.Coprime p (orderOf u) → ∃ x : G, Commute g (x * u * x⁻¹))
    (h : G) :
    ∃ (k₁ k₂ : ℕ) (w : G) (P : Sylow p ↥(Subgroup.centralizer ({h ^ k₂} : Set G))),
      (h ^ k₁) * (h ^ k₂) = h ∧
      ∃ (hgH : w * g * w⁻¹ ∈ Subgroup.centralizer ({h ^ k₂} : Set G))
        (hpH : h ^ k₁ ∈ Subgroup.centralizer ({h ^ k₂} : Set G)),
        (⟨w * g * w⁻¹, hgH⟩ : ↥(Subgroup.centralizer ({h ^ k₂} : Set G))) ∈ P ∧
        (⟨h ^ k₁, hpH⟩ : ↥(Subgroup.centralizer ({h ^ k₂} : Set G))) ∈ P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k₁, k₂, _, hprod, hp_pow, hq_cop⟩ := coprime_primary_split hp h
  let hp_el := h ^ k₁
  let hq_el := h ^ k₂
  let H : Subgroup G := Subgroup.centralizer ({hq_el} : Set G)
  obtain ⟨y, hy⟩ := hmeet hq_el hq_cop
  let g₁ : G := y⁻¹ * g * y
  have hg₁H : g₁ ∈ H := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    calc
      hq_el * (y⁻¹ * g * y) = y⁻¹ * ((y * hq_el * y⁻¹) * g) * y := by group
      _ = y⁻¹ * (g * (y * hq_el * y⁻¹)) * y := by rw [hy.symm.eq]
      _ = (y⁻¹ * g * y) * hq_el := by group
  have hpH : hp_el ∈ H := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact (Commute.pow_pow_self h k₂ k₁).eq
  let g₁_sub : H := ⟨g₁, hg₁H⟩
  let hp_sub : H := ⟨hp_el, hpH⟩
  have hg₁_pg : IsPGroup p ↥(Subgroup.zpowers g₁_sub) := by
    intro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    refine ⟨k, ?_⟩
    ext
    push_cast
    have hg₁_pow : g₁ ^ (p ^ k) = 1 := by
      have : (y⁻¹ * g * y) ^ (p ^ k) = y⁻¹ * (g ^ (p ^ k)) * y := by
        simpa [mul_assoc] using conj_pow (a := y⁻¹) (b := g) (i := p ^ k)
      rw [this, hgk, mul_one, inv_mul_cancel]
    have hzpow : (g₁ ^ z) ^ (p ^ k) = (g₁ ^ (p ^ k)) ^ z := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [hzpow, hg₁_pow, one_zpow]
  have hhp_pg : IsPGroup p ↥(Subgroup.zpowers hp_sub) := by
    intro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    refine ⟨(orderOf h).factorization p, ?_⟩
    ext
    push_cast
    have hzpow : (hp_el ^ z) ^ (p ^ ((orderOf h).factorization p)) =
        (hp_el ^ (p ^ ((orderOf h).factorization p))) ^ z := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [hzpow, hp_pow, one_zpow]
  obtain ⟨Q, hQ⟩ := hg₁_pg.exists_le_sylow
  obtain ⟨P, hP⟩ := hhp_pg.exists_le_sylow
  obtain ⟨z, hz⟩ := MulAction.exists_smul_eq H Q P
  let g₂_sub : H := z * g₁_sub * z⁻¹
  have hg₂_mem_P : g₂_sub ∈ P := by
    have hsmul : (MulAut.conj z) g₁_sub ∈ (MulAut.conj z) • (Q : Subgroup H) :=
      Subgroup.smul_mem_pointwise_smul g₁_sub (MulAut.conj z) (Q : Subgroup H)
        (hQ (Subgroup.mem_zpowers g₁_sub))
    have hPeq : ((z • Q : Sylow p H) : Subgroup H) = (P : Subgroup H) :=
      congrArg Sylow.toSubgroup hz
    rw [← Sylow.coe_subgroup_smul, hPeq] at hsmul
    exact hsmul
  have hhp_mem_P : hp_sub ∈ P := hP (Subgroup.mem_zpowers hp_sub)
  let w : G := (z : G) * y⁻¹
  have hw_eq : w * g * w⁻¹ = (g₂_sub : G) := by
    dsimp [w, g₂_sub, g₁_sub, g₁]
    group
  have hg₂H : w * g * w⁻¹ ∈ H := by
    rw [hw_eq]
    exact g₂_sub.2
  have hg₂_eq : (⟨w * g * w⁻¹, hg₂H⟩ : H) = g₂_sub := Subtype.ext hw_eq
  refine ⟨k₁, k₂, w, P, hprod, hg₂H, hpH, ?_, hhp_mem_P⟩
  rwa [hg₂_eq]

/-- **Theorem 1A (Sylow-in-Centralizer Characterization of Prime-Power Dominant Classes)**,
power-exponent form (`g ^ (p ^ k) = 1`): in any finite group `G`, a `p`-element `g` represents a
dominant vertex of $\mathcal{NCC}(G)$ if and only if $C_G(g)$ meets every conjugacy class of
$p'$-elements of $G$. -/
theorem mem_dominantVertices_nccGraph_of_pow_prime_pow_iff {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {g : G} {k : ℕ} (hgk : g ^ (p ^ k) = 1) :
    ConjClasses.mk g ∈ dominantVertices (nccGraph G) ↔
      ∀ u : G, Nat.Coprime p (orderOf u) → ∃ x : G, Commute g (x * u * x⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_dominantVertices_nccGraph_iff]
  constructor
  · intro hdom u hu_cop
    obtain ⟨x, hnil⟩ := hdom u
    let K : Subgroup G := Subgroup.closure ({g, x * u * x⁻¹} : Set G)
    have : Group.IsNilpotent K := hnil
    let gK : K := ⟨g, Subgroup.subset_closure (Set.mem_insert g _)⟩
    let uK : K := ⟨x * u * x⁻¹,
      Subgroup.subset_closure (Set.mem_insert_of_mem g (Set.mem_singleton _))⟩
    have hg_ord : orderOf gK ∣ p ^ k := by
      rw [Subgroup.orderOf_mk]
      exact orderOf_dvd_of_pow_eq_one hgk
    have hu_ord : orderOf uK = orderOf u := by
      rw [Subgroup.orderOf_mk]
      exact orderOf_conj_eq x u
    have hcopK : (orderOf gK).Coprime (orderOf uK) := by
      rw [hu_ord]
      exact (hu_cop.pow_left k).coprime_dvd_left hg_ord
    have hcommK : Commute gK uK := Group.IsNilpotent.commute_of_orderOf_coprime hcopK
    refine ⟨x, ?_⟩
    simpa [Commute, SemiconjBy, gK, uK] using congrArg Subtype.val hcommK.eq
  · intro hmeet h
    obtain ⟨k₁, k₂, w, P, hprod, hgH, hpH, hgP, hpP⟩ :=
      exists_sylow_alignment_in_centralizer hp hgk hmeet h
    let H : Subgroup G := Subgroup.centralizer ({h ^ k₂} : Set G)
    have hqH : h ^ k₂ ∈ H := by
      intro u hu
      rw [Set.mem_singleton_iff.mp hu]
    have hqZ : (⟨h ^ k₂, hqH⟩ : H) ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro y
      ext
      exact (y.2 (h ^ k₂) (Set.mem_singleton _)).symm
    -- Build the central-product homomorphism `φ : P × center H →* G`.
    let φ : (↥(P : Subgroup H) × ↥(Subgroup.center H)) →* G :=
      { toFun := fun pc => (pc.1.1 : G) * (pc.2.1 : G)
        map_one' := by simp
        map_mul' := fun pc₁ pc₂ => by
          have hcz : pc₁.2.1 * pc₂.1.1 = pc₂.1.1 * pc₁.2.1 :=
            (Subgroup.mem_center_iff.mp pc₁.2.2 pc₂.1.1).symm
          have hczG : (pc₁.2.1 : G) * (pc₂.1.1 : G) = (pc₂.1.1 : G) * (pc₁.2.1 : G) :=
            congrArg Subtype.val hcz
          calc
            ((pc₁.1.1 : G) * (pc₂.1.1 : G)) * ((pc₁.2.1 : G) * (pc₂.2.1 : G))
                = (pc₁.1.1 : G) * ((pc₂.1.1 : G) * (pc₁.2.1 : G)) * (pc₂.2.1 : G) := by group
            _ = (pc₁.1.1 : G) * ((pc₁.2.1 : G) * (pc₂.1.1 : G)) * (pc₂.2.1 : G) := by rw [hczG]
            _ = ((pc₁.1.1 : G) * (pc₁.2.1 : G)) * ((pc₂.1.1 : G) * (pc₂.2.1 : G)) := by group }
    have : Group.IsNilpotent ↥(P : Subgroup H) := P.isPGroup.isNilpotent
    have : Group.IsNilpotent (↥(P : Subgroup H) × ↥(Subgroup.center H)) := inferInstance
    have : Group.IsNilpotent ↥φ.range :=
      Group.nilpotent_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
    have hg_in_range : w * g * w⁻¹ ∈ φ.range := by
      refine ⟨(⟨⟨w * g * w⁻¹, hgH⟩, hgP⟩, 1), ?_⟩
      simp [φ]
    have hh_in_range : h ∈ φ.range := by
      refine ⟨(⟨⟨h ^ k₁, hpH⟩, hpP⟩, ⟨⟨h ^ k₂, hqH⟩, hqZ⟩), ?_⟩
      simpa [φ] using hprod
    have hcl_le : Subgroup.closure ({w * g * w⁻¹, h} : Set G) ≤ φ.range := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · exact hg_in_range
      · rw [Set.mem_singleton_iff.mp hu']
        exact hh_in_range
    let subInRange : Subgroup ↥φ.range :=
      (Subgroup.closure ({w * g * w⁻¹, h} : Set G)).comap φ.range.subtype
    have hequiv : subInRange ≃* ↥(Subgroup.closure ({w * g * w⁻¹, h} : Set G)) :=
      Subgroup.subgroupOfEquivOfLe hcl_le
    have hnil_w : Group.IsNilpotent ↥(Subgroup.closure ({w * g * w⁻¹, h} : Set G)) :=
      Group.nilpotent_of_mulEquiv hequiv
    refine ⟨w⁻¹, ?_⟩
    have hconj := (isNilpotent_closure_pair_conj w⁻¹ (w * g * w⁻¹) h).mpr hnil_w
    have hw1 : w⁻¹ * (w * g * w⁻¹) * (w⁻¹)⁻¹ = g := by group
    rwa [hw1] at hconj

/-- **Theorem 1A (Sylow-in-Centralizer Characterization of Prime-Power Dominant Classes)**,
exact `orderOf g = p ^ k` form. -/
theorem mem_dominantVertices_nccGraph_prime_pow_iff {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {g : G} (hg : ∃ k : ℕ, orderOf g = p ^ k) :
    ConjClasses.mk g ∈ dominantVertices (nccGraph G) ↔
      ∀ u : G, Nat.Coprime p (orderOf u) → ∃ x : G, Commute g (x * u * x⁻¹) := by
  obtain ⟨k, hk⟩ := hg
  have hgk : g ^ (p ^ k) = 1 := by
    rw [← hk, pow_orderOf_eq_one]
  exact mem_dominantVertices_nccGraph_of_pow_prime_pow_iff hp hgk

end Theorem1A

/-! ## Theorem 1B: Power Closure, Abelian-Sylow Obstruction, and General Primary Criterion -/

section Theorem1B

/-- **Theorem 1B(i) (Integer-Power Closure of $DV(\mathcal{NCC}(G))$)**: if $g^G \in
DV(\mathcal{NCC}(G))$, then $(g^m)^G \in DV(\mathcal{NCC}(G))$ for every $m \in \mathbb{Z}$. -/
theorem dominantVertices_nccGraph_zpow {G : Type*} [Group G] {g : G}
    (hg : ConjClasses.mk g ∈ dominantVertices (nccGraph G)) (m : ℤ) :
    ConjClasses.mk (g ^ m) ∈ dominantVertices (nccGraph G) := by
  rw [mem_dominantVertices_nccGraph_iff] at hg ⊢
  intro h
  obtain ⟨x, hnil⟩ := hg h
  let K : Subgroup G := Subgroup.closure ({g, x * h * x⁻¹} : Set G)
  have : Group.IsNilpotent K := hnil
  let L : Subgroup G := Subgroup.closure ({g ^ m, x * h * x⁻¹} : Set G)
  have hle : L ≤ K := by
    rw [Subgroup.closure_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu'
    · exact K.zpow_mem (Subgroup.subset_closure (Set.mem_insert g _)) m
    · rw [Set.mem_singleton_iff.mp hu']
      exact Subgroup.subset_closure (Set.mem_insert_of_mem g (Set.mem_singleton _))
  exact ⟨x, Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)⟩

/-- **Theorem 1B(i) (Natural-Power Closure of $DV(\mathcal{NCC}(G))$)**: if $g^G \in
DV(\mathcal{NCC}(G))$, then $(g^m)^G \in DV(\mathcal{NCC}(G))$ for every $m \in \mathbb{N}$. -/
theorem dominantVertices_nccGraph_pow {G : Type*} [Group G] {g : G}
    (hg : ConjClasses.mk g ∈ dominantVertices (nccGraph G)) (m : ℕ) :
    ConjClasses.mk (g ^ m) ∈ dominantVertices (nccGraph G) := by
  simpa using dominantVertices_nccGraph_zpow hg (m : ℤ)

/-- Every `p`-primary component `primaryPart p g` of a dominant vertex representative `g` also
represents a dominant vertex of $\mathcal{NCC}(G)$. -/
theorem dominantVertices_nccGraph_primaryPart {G : Type*} [Group G] {g : G}
    (hg : ConjClasses.mk g ∈ dominantVertices (nccGraph G)) (p : ℕ) :
    ConjClasses.mk (primaryPart p g) ∈ dominantVertices (nccGraph G) :=
  dominantVertices_nccGraph_pow hg (primaryExponent p (orderOf g))

/-- **Theorem 1B(ii) (Abelian-Sylow Centrality Obstruction)**: if $g \in G$ is a $p$-element with
$g^G \in DV(\mathcal{NCC}(G))$ and the Sylow $p$-subgroups of $G$ are commutative, then
$g \in Z(G)$. -/
theorem abelian_sylow_prime_pow_dominant_mem_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hSylow : ∀ S : Sylow p G, IsMulCommutative ↥(S : Subgroup G))
    {g : G} (hg_ord : ∃ k : ℕ, orderOf g = p ^ k)
    (hg_dom : ConjClasses.mk g ∈ dominantVertices (nccGraph G)) :
    g ∈ Subgroup.center G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hg_ord
  have hgk : g ^ (p ^ k) = 1 := by rw [← hk, pow_orderOf_eq_one]
  have hmeet : ∀ u : G, Nat.Coprime p (orderOf u) → ∃ x : G, Commute g (x * u * x⁻¹) :=
    (mem_dominantVertices_nccGraph_of_pow_prime_pow_iff hp hgk).mp hg_dom
  rw [ ← mem_dominantVertices_cccGraph_iff_mem_center, mem_dominantVertices_cccGraph_iff]
  intro h
  obtain ⟨k₁, k₂, w, P, hprod, hgH, hpH, hgP, hpP⟩ :=
    exists_sylow_alignment_in_centralizer hp hgk hmeet h
  let H : Subgroup G := Subgroup.centralizer ({h ^ k₂} : Set G)
  -- Push the `p`-subgroup `P ≤ H` forward to `G` and embed it into a Sylow `p`-subgroup `S` of `G`.
  let R : Subgroup G := (P : Subgroup H).map H.subtype
  have hR_pg : IsPGroup p R := P.isPGroup.map H.subtype
  obtain ⟨S, hRS⟩ := hR_pg.exists_le_sylow
  have hcommS : IsMulCommutative ↥(S : Subgroup G) := hSylow S
  have hgS : w * g * w⁻¹ ∈ (S : Subgroup G) :=
    hRS ⟨⟨w * g * w⁻¹, hgH⟩, hgP, rfl⟩
  have hpS : h ^ k₁ ∈ (S : Subgroup G) :=
    hRS ⟨⟨h ^ k₁, hpH⟩, hpP, rfl⟩
  have hcomm_hp : Commute (w * g * w⁻¹) (h ^ k₁) := by
    have heq := hcommS.is_comm.comm ⟨w * g * w⁻¹, hgS⟩ ⟨h ^ k₁, hpS⟩
    exact congrArg Subtype.val heq
  have hcomm_hq : Commute (w * g * w⁻¹) (h ^ k₂) :=
    (hgH (h ^ k₂) (Set.mem_singleton _)).symm
  have hcomm_h : Commute (w * g * w⁻¹) h := by
    rw [← hprod]
    exact hcomm_hp.mul_right hcomm_hq
  refine ⟨w⁻¹, ?_⟩
  rw [Commute, SemiconjBy]
  calc
    g * (w⁻¹ * h * (w⁻¹)⁻¹) = w⁻¹ * ((w * g * w⁻¹) * h) * w := by group
    _ = w⁻¹ * (h * (w * g * w⁻¹)) * w := by rw [hcomm_h.eq]
    _ = (w⁻¹ * h * (w⁻¹)⁻¹) * g := by group

/-- In a finite group `G`, two elements `a` and `b` generate a nilpotent subgroup if and only if
for all distinct primes `p ≠ q`, `primaryPart p a` and `primaryPart q b` commute, and for every
prime `p`, `⟨primaryPart p a, primaryPart p b⟩` is a `p`-group. -/
theorem isNilpotent_closure_pair_iff_primary {G : Type*} [Group G] [Finite G] (a b : G) :
    Group.IsNilpotent ↥(Subgroup.closure ({a, b} : Set G)) ↔
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Commute (primaryPart p a) (primaryPart q b)) ∧
      (∀ p : ℕ, p.Prime →
        IsPGroup p ↥(Subgroup.closure ({primaryPart p a, primaryPart p b} : Set G))) := by
  classical
  let K : Subgroup G := Subgroup.closure ({a, b} : Set G)
  constructor
  · intro hnil
    have : Group.IsNilpotent K := hnil
    have haK : ∀ p : ℕ, primaryPart p a ∈ K := fun p =>
      K.pow_mem (Subgroup.subset_closure (Set.mem_insert a {b})) _
    have hbK : ∀ q : ℕ, primaryPart q b ∈ K := fun q =>
      K.pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))) _
    refine ⟨?_, ?_⟩
    · intro p q hp hq hpq
      let ap : K := ⟨primaryPart p a, haK p⟩
      let bq : K := ⟨primaryPart q b, hbK q⟩
      have hap_ord : orderOf ap ∣ p ^ ((orderOf a).factorization p) := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_dvd_of_pow_eq_one (primaryPart_pow_ordProj_eq_one hp a)
      have hbq_ord : orderOf bq ∣ q ^ ((orderOf b).factorization q) := by
        rw [Subgroup.orderOf_mk]
        exact orderOf_dvd_of_pow_eq_one (primaryPart_pow_ordProj_eq_one hq b)
      have hcop : (orderOf ap).Coprime (orderOf bq) :=
        (Nat.coprime_pow_primes _ _ hp hq hpq).coprime_dvd_left hap_ord |>.coprime_dvd_right hbq_ord
      have hc := Group.IsNilpotent.commute_of_orderOf_coprime hcop
      exact congrArg Subtype.val hc.eq
    · intro p hp
      have : Fact p.Prime := ⟨hp⟩
      -- In a finite nilpotent group `K`, any Sylow `p`-subgroup `P` of `K` is normal, so it
      -- contains both `⟨primaryPart p a⟩` and `⟨primaryPart p b⟩`.
      let P : Sylow p K := Classical.arbitrary (Sylow p K)
      let ap : K := ⟨primaryPart p a, haK p⟩
      let bp : K := ⟨primaryPart p b, hbK p⟩
      have hap_pg : IsPGroup p ↥(Subgroup.zpowers ap) := by
        have hG := primaryPart_isPGroup_zpowers hp a
        intro ⟨u, hu⟩
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
        obtain ⟨m, hm⟩ := hG ⟨(ap : G) ^ z, Subgroup.mem_zpowers_iff.mpr ⟨z, rfl⟩⟩
        refine ⟨m, ?_⟩
        ext
        simpa using congrArg Subtype.val hm
      have hbp_pg : IsPGroup p ↥(Subgroup.zpowers bp) := by
        have hG := primaryPart_isPGroup_zpowers hp b
        intro ⟨u, hu⟩
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
        obtain ⟨m, hm⟩ := hG ⟨(bp : G) ^ z, Subgroup.mem_zpowers_iff.mpr ⟨z, rfl⟩⟩
        refine ⟨m, ?_⟩
        ext
        simpa using congrArg Subtype.val hm
      obtain ⟨Qa, hQa⟩ := hap_pg.exists_le_sylow
      obtain ⟨Qb, hQb⟩ := hbp_pg.exists_le_sylow
      obtain ⟨za, hza⟩ := MulAction.exists_smul_eq K P Qa
      obtain ⟨zb, hzb⟩ := MulAction.exists_smul_eq K P Qb
      have hQa_eq : Qa = P := by rw [← hza, Sylow.smul_eq_of_normal]
      have hQb_eq : Qb = P := by rw [← hzb, Sylow.smul_eq_of_normal]
      have hapP : primaryPart p a ∈ (P : Subgroup K).map K.subtype :=
        ⟨ap, hQa_eq ▸ hQa (Subgroup.mem_zpowers ap), rfl⟩
      have hbpP : primaryPart p b ∈ (P : Subgroup K).map K.subtype :=
        ⟨bp, hQb_eq ▸ hQb (Subgroup.mem_zpowers bp), rfl⟩
      have hleP : Subgroup.closure ({primaryPart p a, primaryPart p b} : Set G) ≤
          (P : Subgroup K).map K.subtype := by
        rw [Subgroup.closure_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu'
        · exact hapP
        · rw [Set.mem_singleton_iff.mp hu']
          exact hbpP
      exact (P.isPGroup.map K.subtype).to_le hleP
  · rintro ⟨hcomm_ne, hpg⟩
    let S : Finset ℕ := (orderOf a).primeFactors ∪ (orderOf b).primeFactors
    let Hp : ∀ p : S, Subgroup G := fun p =>
      Subgroup.closure ({primaryPart p.1 a, primaryPart p.1 b} : Set G)
    have hprimeS : ∀ p : S, p.1.Prime := by
      intro ⟨p, hpS⟩
      rcases Finset.mem_union.mp hpS with hpa | hpb
      · exact Nat.prime_of_mem_primeFactors hpa
      · exact Nat.prime_of_mem_primeFactors hpb
    -- Elements of `Hp p` and `Hp q` commute whenever `p ≠ q`.
    have hHp_comm : ∀ (p q : S), p ≠ q → ∀ x ∈ Hp p, ∀ y ∈ Hp q, Commute x y := by
      intro p q hpq
      have hp_ne_q : p.1 ≠ q.1 := fun hval => hpq (Subtype.ext hval)
      have hle : Hp p ≤ Subgroup.centralizer (Hp q : Set G) := by
        rw [Subgroup.closure_le]
        intro u hu
        have hq_le : Hp q ≤ Subgroup.centralizer ({u} : Set G) := by
          rw [Subgroup.closure_le]
          intro v hv w hw
          rw [Set.mem_singleton_iff.mp hw]
          rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
            rcases Set.mem_insert_iff.mp hv with rfl | hv'
          · exact (commute_primaryPart_self p.1 q.1 a).eq
          · rw [Set.mem_singleton_iff.mp hv']
            exact (hcomm_ne p.1 q.1 (hprimeS p) (hprimeS q) hp_ne_q).eq
          · rw [Set.mem_singleton_iff.mp hu']
            exact (hcomm_ne q.1 p.1 (hprimeS q) (hprimeS p) hp_ne_q.symm).symm.eq
          · rw [Set.mem_singleton_iff.mp hu', Set.mem_singleton_iff.mp hv']
            exact (commute_primaryPart_self p.1 q.1 b).eq
        intro v hv
        exact (hq_le hv u (Set.mem_singleton u)).symm
      intro x hx y hy
      exact (hle hx y hy).symm
    -- Build the product homomorphism `(∀ p : S, ↥(Hp p)) →* G` via ordered list product over `S.toList`.
    let SL : List S := S.attach.toList
    have hSL_nodup : SL.Nodup := S.attach.nodup_toList
    have hlist_mul : ∀ (l : List S), l.Nodup →
        ∀ (f₁ f₂ : ∀ p : S, ↥(Hp p)),
          (l.map (fun p => ((f₁ p * f₂ p : ↥(Hp p)) : G))).prod =
            (l.map (fun p => (f₁ p : G))).prod * (l.map (fun p => (f₂ p : G))).prod := by
      intro l hnd f₁ f₂
      induction l with
      | nil => simp
      | cons p tl ih =>
        obtain ⟨hp_not_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih hnd_tl]
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        have hcomm_prod : Commute ((f₂ p : ↥(Hp p)) : G)
            ((tl.map (fun q => ((f₁ q : ↥(Hp q)) : G))).prod) := by
          clear ih hnd
          induction tl with
          | nil => simp
          | cons q rest ihr =>
            have hne_pq : p ≠ q := fun h => hp_not_tl (h ▸ List.mem_cons_self)
            have hp_not_rest : p ∉ rest := fun h => hp_not_tl (List.mem_cons_of_mem q h)
            have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_tl).2
            simp only [List.map_cons, List.prod_cons]
            exact (hHp_comm p q hne_pq (f₂ p).1 (f₂ p).2 (f₁ q).1 (f₁ q).2).mul_right
              (ihr hp_not_rest hnd_rest)
        calc
          (f₁ p : G) * (f₂ p : G) * ((tl.map (fun q => (f₁ q : G))).prod *
              (tl.map (fun q => (f₂ q : G))).prod)
              = (f₁ p : G) * ((f₂ p : G) * (tl.map (fun q => (f₁ q : G))).prod) *
                  (tl.map (fun q => (f₂ q : G))).prod := by group
          _ = (f₁ p : G) * ((tl.map (fun q => (f₁ q : G))).prod * (f₂ p : G)) *
                  (tl.map (fun q => (f₂ q : G))).prod := by rw [hcomm_prod.eq]
          _ = ((f₁ p : G) * (tl.map (fun q => (f₁ q : G))).prod) *
                  ((f₂ p : G) * (tl.map (fun q => (f₂ q : G))).prod) := by group
    let Φ : (∀ p : S, ↥(Hp p)) →* G :=
      { toFun := fun f => (SL.map (fun p => (f p : G))).prod
        map_one' := by
          have : SL.map (fun _ : S => (1 : G)) = List.replicate SL.length (1 : G) := by
            simp [List.map_const']
          simp
        map_mul' := fun f₁ f₂ => hlist_mul SL hSL_nodup f₁ f₂ }
    have hnil_factor : ∀ p : S, Group.IsNilpotent ↥(Hp p) := by
      intro p
      have : Fact p.1.Prime := ⟨hprimeS p⟩
      exact (hpg p.1 (hprimeS p)).isNilpotent
    have : ∀ p : S, Group.IsNilpotent ↥(Hp p) := hnil_factor
    have : Group.IsNilpotent (∀ p : S, ↥(Hp p)) := inferInstance
    have : Group.IsNilpotent ↥Φ.range :=
      Group.nilpotent_of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
    -- Every `primaryPart p a` (for `p ∈ (orderOf a).primeFactors`) lies in `Φ.range`, hence `a ∈ Φ.range`.
    have hsingle_in_range : ∀ (p : S) (x : ↥(Hp p)), (x : G) ∈ Φ.range := by
      intro p₀ x
      let f : ∀ p : S, ↥(Hp p) := fun p => if h : p = p₀ then h ▸ x else 1
      refine ⟨f, ?_⟩
      have hp₀_mem : p₀ ∈ SL := Finset.mem_toList.mpr (Finset.mem_attach S p₀)
      have hprod_single : ∀ (l : List S), l.Nodup →
          (l.map (fun p => (f p : G))).prod = if p₀ ∈ l then (x : G) else 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons p tl ih =>
          obtain ⟨hp_not_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.prod_cons, List.mem_cons, ih hnd_tl]
          by_cases h : p = p₀
          · subst h
            simp [f, hp_not_tl]
          · have h' : p₀ ≠ p := Ne.symm h
            simp [f, h, h']
      dsimp [Φ]
      rw [hprod_single SL hSL_nodup]
      simp [hp₀_mem]
    have ha_range : a ∈ Φ.range := by
      rw [← prod_primaryPart_eq_self a]
      have hall : ∀ p ∈ (orderOf a).primeFactors.toList, primaryPart p a ∈ Φ.range := by
        intro p hpL
        have hpS : p ∈ S := Finset.mem_union_left _ (Finset.mem_toList.mp hpL)
        exact hsingle_in_range ⟨p, hpS⟩
          ⟨primaryPart p a, Subgroup.subset_closure (Set.mem_insert _ _)⟩
      exact Φ.range.list_prod_mem (by
        intro u hu
        obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp hu
        exact hall p hpL)
    have hb_range : b ∈ Φ.range := by
      rw [← prod_primaryPart_eq_self b]
      have hall : ∀ p ∈ (orderOf b).primeFactors.toList, primaryPart p b ∈ Φ.range := by
        intro p hpL
        have hpS : p ∈ S := Finset.mem_union_right _ (Finset.mem_toList.mp hpL)
        exact hsingle_in_range ⟨p, hpS⟩
          ⟨primaryPart p b, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      exact Φ.range.list_prod_mem (by
        intro u hu
        obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp hu
        exact hall p hpL)
    have hK_le : K ≤ Φ.range := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · exact ha_range
      · rw [Set.mem_singleton_iff.mp hu']
        exact hb_range
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hK_le)

/-- **Theorem 1B(iii) (General Primary Characterization of $DV(\mathcal{NCC}(G))$)**: for an
arbitrary element $g \in G$ of possibly mixed order, $g^G \in DV(\mathcal{NCC}(G))$ if and only if
for every $h \in G$ there exists $x \in G$ such that distinct-prime primary components of $g$ and
$x h x^{-1}$ commute and same-prime primary components generate a $p$-group. -/
theorem mem_dominantVertices_nccGraph_general_primary_iff {G : Type*} [Group G] [Finite G]
    (g : G) :
    ConjClasses.mk g ∈ dominantVertices (nccGraph G) ↔
      ∀ h : G, ∃ x : G,
        (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
          Commute (primaryPart p g) (x * primaryPart q h * x⁻¹)) ∧
        (∀ p : ℕ, p.Prime →
          IsPGroup p ↥(Subgroup.closure ({primaryPart p g, x * primaryPart p h * x⁻¹} : Set G))) := by
  rw [mem_dominantVertices_nccGraph_iff]
  refine forall_congr' fun h => exists_congr fun x => ?_
  rw [isNilpotent_closure_pair_iff_primary g (x * h * x⁻¹)]
  refine and_congr ?_ ?_
  · refine forall_congr' fun p => forall_congr' fun q => ?_
    simp [primaryPart_conj]
  · refine forall_congr' fun p => ?_
    rw [primaryPart_conj]

end Theorem1B

/-! ## Consequences When All Sylow Subgroups Are Abelian (or $\mathcal{CCC}(G) = \mathcal{NCC}(G)$) -/

section AbelianSylowConsequences

/-- If all Sylow subgroups of a finite group `G` are commutative, then **every** nilpotent subgroup
`K ≤ G` is commutative. -/
theorem isMulCommutative_of_isNilpotent_of_all_sylow_abelian {G : Type*} [Group G] [Finite G]
    (hSylow : ∀ (p : ℕ) [Fact p.Prime] (S : Sylow p G), IsMulCommutative ↥(S : Subgroup G))
    (K : Subgroup G) [Group.IsNilpotent K] :
    IsMulCommutative K := by
  -- By `Group.isNilpotent_of_finite_tfae`, `K` is isomorphic to the product of its Sylow subgroups.
  have htfae := (Group.isNilpotent_of_finite_tfae (G := K)).out 1 5 rfl rfl
  obtain ⟨e⟩ := htfae.mp inferInstance
  -- Each Sylow `p`-subgroup `P` of `K` maps to a `p`-subgroup of `G`, hence embeds into a
  -- commutative Sylow `p`-subgroup `S` of `G`.
  have hfactor_comm : ∀ (p : (Nat.card K).primeFactors) (P : Sylow p.1 K),
      IsMulCommutative ↥(P : Subgroup K) := by
    intro p P
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let R : Subgroup G := (P : Subgroup K).map K.subtype
    have hR_pg : IsPGroup p.1 R := P.isPGroup.map K.subtype
    obtain ⟨S, hRS⟩ := hR_pg.exists_le_sylow
    have hS : IsMulCommutative ↥(S : Subgroup G) := hSylow p.1 S
    refine ⟨⟨fun a b => ?_⟩⟩
    have haS : (a.1 : G) ∈ (S : Subgroup G) := hRS ⟨a.1, a.2, rfl⟩
    have hbS : (b.1 : G) ∈ (S : Subgroup G) := hRS ⟨b.1, b.2, rfl⟩
    have heq : (⟨(a.1 : G), haS⟩ : ↥(S : Subgroup G)) * ⟨(b.1 : G), hbS⟩ =
        ⟨(b.1 : G), hbS⟩ * ⟨(a.1 : G), haS⟩ := hS.is_comm.comm _ _
    have hval : (a.1 : G) * (b.1 : G) = (b.1 : G) * (a.1 : G) :=
      congrArg (Subtype.val : ↥(S : Subgroup G) → G) heq
    exact Subtype.ext (Subtype.ext hval)
  refine ⟨⟨fun x y => ?_⟩⟩
  let x' := e.symm x
  let y' := e.symm y
  have hxy' : x' * y' = y' * x' :=
    funext fun p => funext fun P => (hfactor_comm p P).is_comm.comm (x' p P) (y' p P)
  calc
    x * y = e (x' * y') := by simp [x', y', map_mul]
    _ = e (y' * x') := by rw [hxy']
    _ = y * x := by simp [x', y', map_mul]

/-- **Cameron's Element-Graph Characterization** (`Comm(G) = Nil(G)`): in a finite group `G`,
every nilpotent two-generator subgroup is commutative if and only if all Sylow subgroups of `G`
are commutative. -/
theorem forall_isNilpotent_closure_iff_commute_iff_all_sylow_abelian
    {G : Type*} [Group G] [Finite G] :
    (∀ x y : G, Group.IsNilpotent ↥(Subgroup.closure ({x, y} : Set G)) ↔ Commute x y) ↔
      (∀ (p : ℕ) [Fact p.Prime] (S : Sylow p G), IsMulCommutative ↥(S : Subgroup G)) := by
  constructor
  · intro hpair p hp S
    have : Group.IsNilpotent ↥(S : Subgroup G) := S.isPGroup.isNilpotent
    refine ⟨⟨fun a b => ?_⟩⟩
    let L : Subgroup G := Subgroup.closure ({(a : G), (b : G)} : Set G)
    have hle : L ≤ (S : Subgroup G) := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · exact a.2
      · rw [Set.mem_singleton_iff.mp hu']
        exact b.2
    have hnilL : Group.IsNilpotent L :=
      Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)
    have hcomm : Commute (a : G) (b : G) := (hpair (a : G) (b : G)).mp hnilL
    ext
    exact hcomm.eq
  · intro hSylow x y
    constructor
    · intro hnil
      have : Group.IsNilpotent ↥(Subgroup.closure ({x, y} : Set G)) := hnil
      have hcommK : IsMulCommutative ↥(Subgroup.closure ({x, y} : Set G)) :=
        isMulCommutative_of_isNilpotent_of_all_sylow_abelian hSylow _
      exact (commute_iff_isMulCommutative_closure x y).mpr hcommK
    · intro hcomm
      have : IsMulCommutative ↥(Subgroup.closure ({x, y} : Set G)) :=
        (commute_iff_isMulCommutative_closure x y).mp hcomm
      exact CommGroup.isNilpotent

/-- If all Sylow subgroups of a finite group `G` are commutative, then
$\mathcal{CCC}(G) = \mathcal{NCC}(G)$. -/
theorem cccGraph_eq_nccGraph_of_all_sylow_abelian {G : Type*} [Group G] [Finite G]
    (hSylow : ∀ (p : ℕ) [Fact p.Prime] (S : Sylow p G), IsMulCommutative ↥(S : Subgroup G)) :
    cccGraph G = nccGraph G := by
  apply le_antisymm (cccGraph_le_nccGraph G)
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hnil⟩
  have hcomm : Commute x y :=
    ((forall_isNilpotent_closure_iff_commute_iff_all_sylow_abelian.mpr hSylow) x y).mp hnil
  exact ⟨hne, x, hx, y, hy, hcomm⟩

/-- Whenever $\mathcal{CCC}(G) = \mathcal{NCC}(G)$ for a finite group `G`, the dominant vertices of
$\mathcal{NCC}(G)$ collapse to the central conjugacy classes $\operatorname{Cl}(Z(G))$, and both
$\operatorname{Nil}(G)$ and $Z_\infty(G)$ equal $Z(G)$. -/
theorem dominantVertices_nccGraph_eq_center_of_cccGraph_eq_nccGraph
    {G : Type*} [Group G] [Finite G] (heq : cccGraph G = nccGraph G) :
    dominantVertices (nccGraph G) = ConjClasses.mk '' (Subgroup.center G : Set G) ∧
      baerNilRadical G = (Subgroup.center G : Set G) ∧
      hypercentre G = Subgroup.center G := by
  have hdv : dominantVertices (nccGraph G) = ConjClasses.mk '' (Subgroup.center G : Set G) := by
    rw [← heq]
    exact dominantVertices_cccGraph_eq_center G
  have hbaer : baerNilRadical G = (Subgroup.center G : Set G) := by
    apply Set.Subset.antisymm
    · intro g hg
      have hdom : ConjClasses.mk g ∈ dominantVertices (nccGraph G) :=
        baerNilRadical_image_subset_dominantVertices_nccGraph ⟨g, hg, rfl⟩
      rw [← heq, mem_dominantVertices_cccGraph_iff_mem_center] at hdom
      exact hdom
    · intro g hg
      have hg1 : g ∈ Subgroup.upperCentralSeries G 1 := by
        rwa [Subgroup.upperCentralSeries_one]
      exact hypercentre_subset_baerNilRadical
        ((mem_hypercentre_iff_exists_upperCentralSeries g).mpr ⟨1, hg1⟩)
  have hhyp : hypercentre G = Subgroup.center G := by
    apply le_antisymm
    · intro g hg
      have hb : g ∈ baerNilRadical G := hypercentre_subset_baerNilRadical hg
      rwa [hbaer] at hb
    · rw [← Subgroup.upperCentralSeries_one, hypercentre]
      exact le_iSup (Subgroup.upperCentralSeries G) 1
  exact ⟨hdv, hbaer, hhyp⟩

/-- Corollary: if all Sylow subgroups of a finite group `G` are commutative, then
$DV(\mathcal{NCC}(G)) = \operatorname{Cl}(Z(G))$, $\operatorname{Nil}(G) = Z(G)$, and
$Z_\infty(G) = Z(G)$. -/
theorem dominantVertices_nccGraph_eq_center_of_all_sylow_abelian
    {G : Type*} [Group G] [Finite G]
    (hSylow : ∀ (p : ℕ) [Fact p.Prime] (S : Sylow p G), IsMulCommutative ↥(S : Subgroup G)) :
    dominantVertices (nccGraph G) = ConjClasses.mk '' (Subgroup.center G : Set G) ∧
      baerNilRadical G = (Subgroup.center G : Set G) ∧
      hypercentre G = Subgroup.center G :=
  dominantVertices_nccGraph_eq_center_of_cccGraph_eq_nccGraph
    (cccGraph_eq_nccGraph_of_all_sylow_abelian hSylow)

end AbelianSylowConsequences

end NilpotentConjugacyDominance
