module

public import NilpotentConjugacyDominance.Products

/-!
# The Solvable Conjugacy Class Graph, CFSG-Free Solvable Collapse, and $A_5$ Separation

This module formalizes **Extension 3**, completing the full four-graph conjugacy class graph
hierarchy `(1.1)` of Cameron, Jannat, Nath, and Sharafdini (*Expositiones Mathematicae* **42**(4)
(2024), 125585),
$$\mathcal{CyCC}(G) \subseteq \mathcal{CCC}(G) \subseteq \mathcal{NCC}(G) \subseteq
  \mathcal{SCC}(G):$$

* `sccGraph G`: the solvable conjugacy class graph $\mathcal{SCC}(G)$ on `ConjClasses G`, together
  with `nccGraph_le_sccGraph`, conjugation invariance `sccGraph_adj_mk_iff`,
  `nccGraph_eq_sccGraph_iff`, and completeness `sccGraph_complete_of_isSolvable` whenever $G$ is
  solvable.
* `solvable_nccGraph_complete_iff_isNilpotent` and
  `solvable_nccGraph_eq_sccGraph_iff_isNilpotent`: a **100% CFSG-free** proof (using our Theorem 1A
  Sylow-in-Centralizer Criterion, the last nontrivial term of the derived series, its $q$-primary
  torsion normal subgroup, and central prime divisors of nilpotent quotients) that for every finite
  solvable group $G$,
  $$\mathcal{NCC}(G) \text{ is complete} \;\Longleftrightarrow\;
    \mathcal{NCC}(G) = \mathcal{SCC}(G) \;\Longleftrightarrow\;
    G \text{ is nilpotent}.$$
* Non-solvable separation on $A_5$ (`not_isSolvable_A5`, `cyccGraph_A5_eq_nccGraph_A5`,
  `nccGraph_A5_ne_sccGraph_A5`): for the smallest non-solvable group $A_5$ of order $60$,
  $$\mathcal{CyCC}(A_5) = \mathcal{CCC}(A_5) = \mathcal{NCC}(A_5) \neq \mathcal{SCC}(A_5).$$
-/

@[expose] public section

namespace NilpotentConjugacyDominance

open commutatorElement Subgroup

/-! ## The Solvable Conjugacy Class Graph $\mathcal{SCC}(G)$ -/

section SCCGraph

variable {G : Type*} [Group G]

theorem isSolvable_congr {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    Group.IsSolvable H₁ ↔ Group.IsSolvable H₂ :=
  ⟨fun _ => Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective,
   fun _ => Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

theorem isSolvable_of_le {K M : Subgroup G} (hle : K ≤ M) [Group.IsSolvable ↥M] :
    Group.IsSolvable ↥K :=
  (isSolvable_congr (Subgroup.subgroupOfEquivOfLe hle)).mp inferInstance

theorem isSolvable_closure_pair_comm (x y : G) :
    Group.IsSolvable ↥(Subgroup.closure ({x, y} : Set G)) ↔
      Group.IsSolvable ↥(Subgroup.closure ({y, x} : Set G)) :=
  isSolvable_congr (closurePairSwapEquiv x y)

theorem isSolvable_closure_pair_conj (z x y : G) :
    Group.IsSolvable ↥(Subgroup.closure ({z * x * z⁻¹, z * y * z⁻¹} : Set G)) ↔
      Group.IsSolvable ↥(Subgroup.closure ({x, y} : Set G)) :=
  (isSolvable_congr (closurePairConjEquiv z x y)).symm

theorem isSolvable_closure_self_pair (g : G) :
    Group.IsSolvable ↥(Subgroup.closure ({g, g} : Set G)) := by
  have : Group.IsNilpotent ↥(Subgroup.closure ({g, g} : Set G)) := isNilpotent_closure_self_pair g
  infer_instance

/-- The solvable conjugacy class graph $\mathcal{SCC}(G)$ on `ConjClasses G`. -/
def sccGraph (G : Type*) [Group G] : SimpleGraph (ConjClasses G) where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ x ∈ C₁.carrier, ∃ y ∈ C₂.carrier,
      Group.IsSolvable ↥(Subgroup.closure ({x, y} : Set G))
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hsolv⟩ =>
    ⟨hne.symm, y, hy, x, hx, (isSolvable_closure_pair_comm x y).mp hsolv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The third inclusion in hierarchy `(1.1)`: $\mathcal{NCC}(G) \subseteq \mathcal{SCC}(G)$. -/
theorem nccGraph_le_sccGraph (G : Type*) [Group G] : nccGraph G ≤ sccGraph G := by
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hnil⟩
  have : Group.IsNilpotent ↥(Subgroup.closure ({x, y} : Set G)) := hnil
  exact ⟨hne, x, hx, y, hy, inferInstance⟩

theorem dominantVertices_nccGraph_subset_sccGraph (G : Type*) [Group G] :
    dominantVertices (nccGraph G) ⊆ dominantVertices (sccGraph G) :=
  dominantVertices_mono (nccGraph_le_sccGraph G)

/-- Edge-level conjugation invariance for $\mathcal{SCC}(G)$. -/
theorem sccGraph_adj_mk_iff (g h : G) :
    (sccGraph G).Adj (ConjClasses.mk g) (ConjClasses.mk h) ↔
      ConjClasses.mk g ≠ ConjClasses.mk h ∧
        ∃ x : G, Group.IsSolvable ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := by
  constructor
  · rintro ⟨hne, g', hg', h', hh', hsolv⟩
    have hg'' : IsConj g g' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hg')).symm
    have hh'' : IsConj h h' :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hh')).symm
    obtain ⟨u, hu⟩ := isConj_iff.mp hg''
    obtain ⟨v, hv⟩ := isConj_iff.mp hh''
    subst hu hv
    refine ⟨hne, u⁻¹ * v, ?_⟩
    have hconj := (isSolvable_closure_pair_conj u⁻¹ (u * g * u⁻¹) (v * h * v⁻¹)).mpr hsolv
    have heq1 : u⁻¹ * (u * g * u⁻¹) * (u⁻¹)⁻¹ = g := by group
    have heq2 : u⁻¹ * (v * h * v⁻¹) * (u⁻¹)⁻¹ = (u⁻¹ * v) * h * (u⁻¹ * v)⁻¹ := by group
    rwa [heq1, heq2] at hconj
  · rintro ⟨hne, x, hsolv⟩
    refine ⟨hne, g, ConjClasses.mem_carrier_mk, x * h * x⁻¹, ?_, hsolv⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨x⁻¹, by group⟩

/-- Exact element-level characterization of $g^G \in \operatorname{DV}(\mathcal{SCC}(G))$. -/
theorem mem_dominantVertices_sccGraph_iff (g : G) :
    ConjClasses.mk g ∈ dominantVertices (sccGraph G) ↔
      ∀ h : G, ∃ x : G, Group.IsSolvable ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G)) := by
  constructor
  · intro hdom h
    by_cases heq : ConjClasses.mk h = ConjClasses.mk g
    · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm)
      subst hc
      refine ⟨c⁻¹, ?_⟩
      have hsimp : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
      rw [hsimp]
      exact isSolvable_closure_self_pair g
    · exact ((sccGraph_adj_mk_iff g h).mp (hdom (ConjClasses.mk h) heq)).2
  · intro hall C hne
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C
    exact (sccGraph_adj_mk_iff g h).mpr ⟨hne.symm, hall h⟩

/-- Necessary and sufficient criterion for $\mathcal{NCC}(G) = \mathcal{SCC}(G)$: whenever `g`
generates a solvable subgroup with a conjugate of `h`, some conjugate of `h` generates a nilpotent
subgroup with `g`. -/
theorem nccGraph_eq_sccGraph_iff :
    nccGraph G = sccGraph G ↔
      ∀ g h : G,
        (∃ x : G, Group.IsSolvable ↥(Subgroup.closure ({g, x * h * x⁻¹} : Set G))) →
        ∃ y : G, Group.IsNilpotent ↥(Subgroup.closure ({g, y * h * y⁻¹} : Set G)) := by
  constructor
  · intro heq g h ⟨x, hsolv⟩
    by_cases hcls : ConjClasses.mk g = ConjClasses.mk h
    · obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcls)
      refine ⟨c⁻¹, ?_⟩
      rw [← hc]
      have hsimp : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
      rw [hsimp]
      exact isNilpotent_closure_self_pair g
    · have hadj : (sccGraph G).Adj (ConjClasses.mk g) (ConjClasses.mk h) :=
        (sccGraph_adj_mk_iff g h).mpr ⟨hcls, x, hsolv⟩
      rw [← heq, nccGraph_adj_mk_iff] at hadj
      exact hadj.2
  · intro hcond
    apply le_antisymm (nccGraph_le_sccGraph G)
    intro C₁ C₂ hadj
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C₁
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C₂
    rw [sccGraph_adj_mk_iff] at hadj
    rw [nccGraph_adj_mk_iff]
    exact ⟨hadj.1, hcond g h hadj.2⟩

/-- Whenever $G$ is solvable, $\mathcal{SCC}(G)$ is the complete graph on $\operatorname{Cl}(G)$. -/
theorem sccGraph_complete_of_isSolvable (G : Type*) [Group G] [Group.IsSolvable G] :
    ∀ C₁ C₂ : ConjClasses G, C₁ ≠ C₂ → (sccGraph G).Adj C₁ C₂ := by
  intro C₁ C₂ hne
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C₁
  obtain ⟨b, rfl⟩ := ConjClasses.exists_rep C₂
  rw [sccGraph_adj_mk_iff]
  refine ⟨hne, 1, ?_⟩
  have h1 : (1 : G) * b * 1⁻¹ = b := by group
  rw [h1]
  infer_instance

/-- Whenever $G$ is nilpotent, $\mathcal{NCC}(G)$ is the complete graph on
$\operatorname{Cl}(G)$. -/
theorem nccGraph_complete_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    ∀ C₁ C₂ : ConjClasses G, C₁ ≠ C₂ → (nccGraph G).Adj C₁ C₂ := by
  intro C₁ C₂ hne
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C₁
  obtain ⟨b, rfl⟩ := ConjClasses.exists_rep C₂
  rw [nccGraph_adj_mk_iff]
  refine ⟨hne, 1, ?_⟩
  have h1 : (1 : G) * b * 1⁻¹ = b := by group
  rw [h1]
  exact isNilpotent_of_le (le_top : Subgroup.closure ({a, b} : Set G) ≤ (⊤ : Subgroup G))

end SCCGraph

/-! ## 100% CFSG-Free Solvable Completeness and Hierarchy Collapse Theorem -/

section SolvableCompleteness

/-- Surjective homomorphisms preserve completeness of $\mathcal{NCC}$. -/
private theorem surjective_nccGraph_complete {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f)
    (hcomp : ∀ C₁ C₂ : ConjClasses G, C₁ ≠ C₂ → (nccGraph G).Adj C₁ C₂) :
    ∀ C₁ C₂ : ConjClasses Q, C₁ ≠ C₂ → (nccGraph Q).Adj C₁ C₂ := by
  intro C₁ C₂ hne
  obtain ⟨q₁, rfl⟩ := ConjClasses.exists_rep C₁
  obtain ⟨g₁, rfl⟩ := hf q₁
  have hdomG : ConjClasses.mk g₁ ∈ dominantVertices (nccGraph G) :=
    fun C hC => hcomp (ConjClasses.mk g₁) C hC.symm
  have hdomQ : ConjClasses.mk (f g₁) ∈ dominantVertices (nccGraph Q) :=
    surjective_mem_dominantVertices_nccGraph f hf hdomG
  exact hdomQ C₂ hne.symm

/-- Every nontrivial solvable group possesses a nontrivial normal commutative subgroup (namely, the
last nontrivial term of its derived series). -/
private theorem exists_nontrivial_normal_comm_of_isSolvable (G : Type*) [Group G]
    [hsolv : Group.IsSolvable G] [Nontrivial G] :
    ∃ D : Subgroup G, D.Normal ∧ D ≠ ⊥ ∧ ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := by
  obtain ⟨n, hn⟩ := hsolv
  have htop_ne : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
  have hlast : ∀ m : ℕ, Subgroup.derivedSeries G m = ⊥ →
      ∃ k : ℕ, Subgroup.derivedSeries G k ≠ ⊥ ∧ Subgroup.derivedSeries G (k + 1) = ⊥ := by
    intro m
    induction m with
    | zero =>
      intro h0
      rw [Subgroup.derivedSeries_zero] at h0
      exact False.elim (htop_ne h0)
    | succ m ih =>
      intro hsucc
      by_cases hm : Subgroup.derivedSeries G m = ⊥
      · exact ih hm
      · exact ⟨m, hm, hsucc⟩
  obtain ⟨k, hk_ne, hk_succ⟩ := hlast n hn
  refine ⟨Subgroup.derivedSeries G k, Subgroup.derivedSeries_normal G k, hk_ne, ?_⟩
  intro a ha b hb
  have hcomm_mem : ⁅a, b⁆ ∈ Subgroup.derivedSeries G (k + 1) := by
    rw [Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ha hb
  rw [hk_succ, Subgroup.mem_bot, commutatorElement_def, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul] at hcomm_mem
  exact hcomm_mem

/-- Positive integer `m` whose prime divisors are all equal to `q` is a power of `q`. -/
private theorem exists_eq_prime_pow_of_forall_prime_dvd {q m : ℕ} (hm_pos : 0 < m)
    (hall : ∀ p : ℕ, p.Prime → p ∣ m → p = q) :
    ∃ k : ℕ, m = q ^ k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, hm1⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have hpq : p = q := hall p hp hpm
      subst hpq
      rcases hpm with ⟨m', rfl⟩
      have hm'_pos : 0 < m' := Nat.pos_of_mul_pos_left hm_pos
      have hm'_lt : m' < p * m' := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨k, rfl⟩ := ih m' hm'_lt hm'_pos (fun r hr hrm' => hall r hr (hrm'.trans ⟨p, mul_comm _ _⟩))
      exact ⟨k + 1, by rw [pow_succ, mul_comm]⟩

/-- Strong-induction core for `solvable_nccGraph_complete_iff_isNilpotent`. -/
private theorem isNilpotent_of_solvable_of_nccGraph_complete :
    ∀ (N : ℕ) (G : Type*) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = N →
      (∀ C₁ C₂ : ConjClasses G, C₁ ≠ C₂ → (nccGraph G).Adj C₁ C₂) →
      Group.IsNilpotent G := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro G _ _ _ hcardG hcomp
    have hposG : 0 < Nat.card G := Nat.card_pos
    by_cases hle1 : Nat.card G ≤ 1
    · have hcard1 : Nat.card G = 1 := by omega
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard1).1
      have : IsMulCommutative G := ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
      infer_instance
    · have hgt1 : 1 < Nat.card G := by omega
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
      -- Case 1: `Subgroup.center G ≠ ⊥` -> quotient by `center G` and apply IH!
      by_cases hZ : Subgroup.center G ≠ ⊥
      · have hZ_gt1 : 1 < Nat.card ↥(Subgroup.center G) := by
          by_contra hZ_le1
          have hZ1 : Nat.card ↥(Subgroup.center G) = 1 := by
            have := Nat.card_pos (α := ↥(Subgroup.center G))
            omega
          exact hZ ((Subgroup.eq_bot_iff_card (Subgroup.center G)).mpr hZ1)
        have hlagZ : Nat.card G =
            Nat.card (G ⧸ Subgroup.center G) * Nat.card ↥(Subgroup.center G) :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
        have hQ_pos : 0 < Nat.card (G ⧸ Subgroup.center G) := Nat.card_pos
        have hQ_lt : Nat.card (G ⧸ Subgroup.center G) < N := by
          rw [← hcardG, hlagZ]
          exact lt_mul_of_one_lt_right hQ_pos hZ_gt1
        have hcompQ := surjective_nccGraph_complete
          (QuotientGroup.mk' (Subgroup.center G))
          (QuotientGroup.mk'_surjective (Subgroup.center G)) hcomp
        have hnilQ : Group.IsNilpotent (G ⧸ Subgroup.center G) :=
          ih (Nat.card (G ⧸ Subgroup.center G)) hQ_lt (G ⧸ Subgroup.center G) rfl hcompQ
        exact Group.of_quotient_center_nilpotent hnilQ
      · -- Case 2: `Subgroup.center G = ⊥` -> derive contradiction!
        have hZ_bot : Subgroup.center G = ⊥ := Classical.not_not.mp hZ
        obtain ⟨D, hDN, hD_ne, hD_comm⟩ := exists_nontrivial_normal_comm_of_isSolvable G
        have hD_gt1 : 1 < Nat.card ↥D := by
          by_contra hD_le1
          have hD1 : Nat.card ↥D = 1 := by
            have := Nat.card_pos (α := ↥D)
            omega
          exact hD_ne ((Subgroup.eq_bot_iff_card D).mpr hD1)
        obtain ⟨q, hq, hq_dvd_D⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card ↥D ≠ 1)
        have : Fact q.Prime := ⟨hq⟩
        -- Define the `q`-primary torsion subgroup `A` of the normal commutative subgroup `D`.
        let A : Subgroup G :=
          { carrier := {d : G | d ∈ D ∧ ∃ r : ℕ, d ^ (q ^ r) = 1}
            one_mem' := ⟨D.one_mem, 0, by simp⟩
            mul_mem' := fun {a b} ⟨haD, r, har⟩ ⟨hbD, s, hbs⟩ => by
              refine ⟨D.mul_mem haD hbD, r + s, ?_⟩
              have hcab : Commute a b := hD_comm a haD b hbD
              rw [hcab.mul_pow]
              have ha1 : a ^ (q ^ (r + s)) = 1 := by rw [pow_add, pow_mul, har, one_pow]
              have hb1 : b ^ (q ^ (r + s)) = 1 := by rw [add_comm, pow_add, pow_mul, hbs, one_pow]
              rw [ha1, hb1, mul_one]
            inv_mem' := fun {a} ⟨haD, r, har⟩ =>
              ⟨D.inv_mem haD, r, by rw [inv_pow, har, inv_one]⟩ }
        have hAN : A.Normal := by
          refine ⟨fun a ⟨haD, r, har⟩ g => ⟨hDN.conj_mem a haD g, r, ?_⟩⟩
          rw [conj_pow, har, mul_one, mul_inv_cancel]
        have hA_comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a :=
          fun a ha b hb => hD_comm a ha.1 b hb.1
        have hA_pg : IsPGroup q ↥A := by
          rintro ⟨a, _, r, har⟩
          exact ⟨r, Subtype.ext har⟩
        -- `A ≠ ⊥` by Sylow on `D`.
        have hA_ne : A ≠ ⊥ := by
          let P_D : Sylow q ↥D := Classical.arbitrary (Sylow q ↥D)
          have hPD_ne : (P_D : Subgroup ↥D) ≠ ⊥ := P_D.ne_bot_of_dvd_card hq_dvd_D
          obtain ⟨d, hdP, hd_ne1⟩ := (P_D : Subgroup ↥D).bot_or_exists_ne_one.resolve_left hPD_ne
          obtain ⟨r, hdr⟩ := P_D.isPGroup ⟨d, hdP⟩
          have hdA : (d : G) ∈ A := ⟨d.2, r, congrArg (fun u : ↥(P_D : Subgroup ↥D) => u.1.1) hdr⟩
          intro hAbot
          rw [hAbot, Subgroup.mem_bot] at hdA
          exact hd_ne1 (Subtype.ext hdA)
        have hA_gt1 : 1 < Nat.card ↥A := by
          by_contra hA_le1
          have hA1 : Nat.card ↥A = 1 := by
            have := Nat.card_pos (α := ↥A)
            omega
          exact hA_ne ((Subgroup.eq_bot_iff_card A).mpr hA1)
        -- Quotient `G ⧸ A` has strictly smaller cardinality, hence is nilpotent by IH!
        have hlagA : Nat.card G = Nat.card (G ⧸ A) * Nat.card ↥A :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup A
        have hQA_pos : 0 < Nat.card (G ⧸ A) := Nat.card_pos
        have hQA_lt : Nat.card (G ⧸ A) < N := by
          rw [← hcardG, hlagA]
          exact lt_mul_of_one_lt_right hQA_pos hA_gt1
        have hcompQA := surjective_nccGraph_complete
          (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A) hcomp
        have hnilQA : Group.IsNilpotent (G ⧸ A) :=
          ih (Nat.card (G ⧸ A)) hQA_lt (G ⧸ A) rfl hcompQA
        -- Some prime `p ≠ q` must divide `Nat.card (G ⧸ A)` (else `G` would be a `q`-group,
        -- hence nilpotent with nontrivial centre, contradicting `Z(G) = ⊥`!).
        have hex_p : ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ p ∣ Nat.card (G ⧸ A) := by
          by_contra hno_p
          obtain ⟨k₁, hk₁⟩ := exists_eq_prime_pow_of_forall_prime_dvd hQA_pos (fun p hp hp_dvd => by
            by_contra hpq
            exact hno_p ⟨p, hp, hpq, hp_dvd⟩)
          obtain ⟨k₂, hk₂⟩ := hA_pg.exists_card_eq
          have hG_qpow : Nat.card G = q ^ (k₁ + k₂) := by
            rw [hlagA, hk₁, hk₂, ← pow_add]
          have hG_pg : IsPGroup q G := IsPGroup.of_card hG_qpow
          have : Group.IsNilpotent G := hG_pg.isNilpotent
          exact Group.IsNilpotent.center_ne_bot G hZ_bot
        rcases hex_p with ⟨p, hp, hpq, hp_dvd_QA⟩
        have : Fact p.Prime := ⟨hp⟩
        have hp_cop_q : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hd => hpq ((hq.dvd_iff_eq hp.ne_one).mp hd).symm)
        -- By `Group.IsNilpotent.prime_dvd_card_center`, `p ∣ Nat.card (center (G ⧸ A))`!
        have hp_dvd_ZQA : p ∣ Nat.card ↥(Subgroup.center (G ⧸ A)) :=
          Group.IsNilpotent.prime_dvd_card_center hp_dvd_QA
        let P_Z : Sylow p ↥(Subgroup.center (G ⧸ A)) :=
          Classical.arbitrary (Sylow p ↥(Subgroup.center (G ⧸ A)))
        have hPZ_ne : (P_Z : Subgroup ↥(Subgroup.center (G ⧸ A))) ≠ ⊥ :=
          P_Z.ne_bot_of_dvd_card hp_dvd_ZQA
        obtain ⟨zbar, hzbarP, hzbar_ne1⟩ :=
          (P_Z : Subgroup ↥(Subgroup.center (G ⧸ A))).bot_or_exists_ne_one.resolve_left hPZ_ne
        obtain ⟨m, hzbar_pow⟩ := P_Z.isPGroup ⟨zbar, hzbarP⟩
        have hzbar_val_ne1 : (zbar : G ⧸ A) ≠ 1 := fun h => hzbar_ne1 (Subtype.ext h)
        have hzbar_val_pow : (zbar : G ⧸ A) ^ (p ^ m) = 1 :=
          congrArg (fun w : ↥(P_Z : Subgroup ↥(Subgroup.center (G ⧸ A))) => w.1.1) hzbar_pow
        -- Lift `zbar` to `u ∈ G` and take its `p`-primary part `x = primaryPart p u`.
        let π : G →* G ⧸ A := QuotientGroup.mk' A
        obtain ⟨u, hu_eq⟩ := QuotientGroup.mk'_surjective A (zbar : G ⧸ A)
        obtain ⟨k₁, k₂, hx_def, hu_prod, hx_pow, hu₂_cop⟩ := coprime_primary_split hp u
        let x : G := u ^ k₁
        let s : ℕ := (orderOf u).factorization p
        have hπ_u₂_pow_p : (π (u ^ k₂)) ^ (p ^ m) = 1 := by
          rw [map_pow, hu_eq, ← pow_mul, mul_comm, pow_mul, hzbar_val_pow, one_pow]
        have hord_πu₂_dvd_pm : orderOf (π (u ^ k₂)) ∣ p ^ m :=
          orderOf_dvd_of_pow_eq_one hπ_u₂_pow_p
        have hord_πu₂_dvd_u₂ : orderOf (π (u ^ k₂)) ∣ orderOf (u ^ k₂) :=
          orderOf_map_dvd π (u ^ k₂)
        have hcop_pm_u₂ : Nat.Coprime (p ^ m) (orderOf (u ^ k₂)) := hu₂_cop.pow_left m
        have hord_πu₂_one : orderOf (π (u ^ k₂)) = 1 :=
          Nat.eq_one_of_dvd_coprimes hcop_pm_u₂ hord_πu₂_dvd_pm hord_πu₂_dvd_u₂
        have hπ_u₂_eq1 : π (u ^ k₂) = 1 := orderOf_eq_one_iff.mp hord_πu₂_one
        have hπ_x : π x = (zbar : G ⧸ A) := by
          calc
            π x = π x * 1 := (mul_one _).symm
            _ = π x * π (u ^ k₂) := by rw [hπ_u₂_eq1]
            _ = π (x * u ^ k₂) := (map_mul π x (u ^ k₂)).symm
            _ = π u := by rw [hu_prod]
            _ = (zbar : G ⧸ A) := hu_eq
        have hx_ne1 : x ≠ 1 := by
          intro hx1
          apply hzbar_val_ne1
          rw [← hπ_x, hx1, map_one]
        -- For every `g : G`, `g * x * g⁻¹ * x⁻¹ ∈ A` because `π x = zbar ∈ Z(G ⧸ A)`.
        have hconj_diff_A : ∀ g : G, g * x * g⁻¹ * x⁻¹ ∈ A := by
          intro g
          rw [← QuotientGroup.eq_one_iff]
          change π (g * x * g⁻¹ * x⁻¹) = 1
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, hπ_x]
          have hzZ : π g * (zbar : G ⧸ A) = (zbar : G ⧸ A) * π g :=
            Subgroup.mem_center_iff.mp zbar.2 (π g)
          rw [hzZ]
          group
        -- Using Theorem 1A, `x` centralizes every element `a ∈ A`!
        have hx_ord_dvd : orderOf x ∣ p ^ s := orderOf_dvd_of_pow_eq_one hx_pow
        have hcop_q_x : Nat.Coprime q (orderOf x) :=
          (hp_cop_q.symm.pow_right s).coprime_dvd_right hx_ord_dvd
        have hx_cent_A : ∀ a ∈ A, a * x = x * a := by
          intro a haA
          rcases haA.2 with ⟨r, har⟩
          have hdom_a : ConjClasses.mk a ∈ dominantVertices (nccGraph G) :=
            fun C hC => hcomp (ConjClasses.mk a) C hC.symm
          obtain ⟨g, hg_comm⟩ :=
            ((mem_dominantVertices_nccGraph_of_pow_prime_pow_iff hq har).mp hdom_a) x hcop_q_x
          let b : G := g * x * g⁻¹ * x⁻¹
          have hbA : b ∈ A := hconj_diff_A g
          have hgx : g * x * g⁻¹ = b * x := by
            dsimp [b]
            group
          have hab : a * b = b * a := hA_comm a haA b hbA
          have heq_abx : a * (b * x) = (b * x) * a := by
            rw [← hgx]
            exact hg_comm.eq
          have heq_bax : b * (a * x) = b * (x * a) := by
            calc
              b * (a * x) = (b * a) * x := (mul_assoc b a x).symm
              _ = (a * b) * x := by rw [hab]
              _ = a * (b * x) := mul_assoc a b x
              _ = (b * x) * a := heq_abx
              _ = b * (x * a) := mul_assoc b x a
          exact mul_left_cancel heq_bax
        -- Deduce `x ∈ Subgroup.center G`, contradicting `Z(G) = ⊥` and `x ≠ 1`!
        have hxZ : x ∈ Subgroup.center G := by
          rw [Subgroup.mem_center_iff]
          intro g
          let b : G := g * x * g⁻¹ * x⁻¹
          have hbA : b ∈ A := hconj_diff_A g
          have hgx : g * x * g⁻¹ = b * x := by
            dsimp [b]
            group
          have hcomm_bx : Commute b x := hx_cent_A b hbA
          have hpow1 : (b * x) ^ (p ^ s) = 1 := by
            rw [← hgx, conj_pow, hx_pow, mul_one, mul_inv_cancel]
          rw [hcomm_bx.mul_pow, hx_pow, mul_one] at hpow1
          rcases hbA.2 with ⟨r, hbr⟩
          have hord_b_p : orderOf b ∣ p ^ s := orderOf_dvd_of_pow_eq_one hpow1
          have hord_b_q : orderOf b ∣ q ^ r := orderOf_dvd_of_pow_eq_one hbr
          have hcop_ps_qr : Nat.Coprime (p ^ s) (q ^ r) :=
            (hp_cop_q.pow_left s).pow_right r
          have hord_b_1 : orderOf b = 1 :=
            Nat.eq_one_of_dvd_coprimes hcop_ps_qr hord_b_p hord_b_q
          have hb1 : b = 1 := orderOf_eq_one_iff.mp hord_b_1
          rw [hb1, one_mul] at hgx
          exact mul_inv_eq_iff_eq_mul.mp hgx
        rw [hZ_bot, Subgroup.mem_bot] at hxZ
        exact False.elim (hx_ne1 hxZ)

/-- **CFSG-Free Solvable Completeness Theorem**: for every finite solvable group $G$,
$\mathcal{NCC}(G)$ is complete if and only if $G$ is nilpotent. -/
theorem solvable_nccGraph_complete_iff_isNilpotent (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] :
    (∀ C₁ C₂ : ConjClasses G, C₁ ≠ C₂ → (nccGraph G).Adj C₁ C₂) ↔ Group.IsNilpotent G :=
  ⟨isNilpotent_of_solvable_of_nccGraph_complete (Nat.card G) G rfl,
   fun _ => nccGraph_complete_of_isNilpotent G⟩

/-- **CFSG-Free Solvable Hierarchy Collapse Theorem**: for every finite solvable group $G$,
$\mathcal{NCC}(G) = \mathcal{SCC}(G)$ if and only if $G$ is nilpotent. -/
theorem solvable_nccGraph_eq_sccGraph_iff_isNilpotent (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] :
    nccGraph G = sccGraph G ↔ Group.IsNilpotent G := by
  rw [← solvable_nccGraph_complete_iff_isNilpotent G]
  constructor
  · intro heq C₁ C₂ hne
    rw [heq]
    exact sccGraph_complete_of_isSolvable G C₁ C₂ hne
  · intro hcomp
    apply le_antisymm (nccGraph_le_sccGraph G)
    intro C₁ C₂ hadj
    exact hcomp C₁ C₂ hadj.1

end SolvableCompleteness

/-! ## Non-Solvable Separation at the Fourth Level: $G = A_5$ (Order $60$) -/

section SeparationA5

/-- The alternating group $A_5$ of order $60$. -/
abbrev A5 : Type := ↥(alternatingGroup (Fin 5))

theorem fintypeCard_A5 : Fintype.card A5 = 60 := by
  decide

theorem card_A5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_A5]

/-- $A_5$ is not solvable. -/
theorem not_isSolvable_A5 : ¬ Group.IsSolvable A5 := by
  intro hsolv
  have : Group.IsSolvable A5 := hsolv
  have hker : (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ).ker ≤
      (alternatingGroup (Fin 5)).subtype.range := by
    rw [Subgroup.range_subtype]
    intro σ hσ
    exact Equiv.Perm.mem_alternatingGroup.mpr hσ
  have hS5 : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
    Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 5)).subtype Equiv.Perm.sign hker
  exact Equiv.Perm.not_isSolvable_fin_5 hS5

/-- Every Sylow subgroup of $A_5$ has order dividing $60 = 2^2 \cdot 3 \cdot 5$ (hence order
$1$, $p$, or $p^2$) and is therefore commutative. -/
theorem all_sylow_abelian_A5 :
    ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p A5), IsMulCommutative ↥(P : Subgroup A5) := by
  intro p hp P
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hdvd60 : p ^ k ∣ 60 := by
    rw [← hk, ← card_A5]
    exact Subgroup.card_subgroup_dvd_card (P : Subgroup A5)
  have hk_le2 : k ≤ 2 := by
    by_contra hk_gt2
    have hk3 : 3 ≤ k := by omega
    have hp3_dvd : p ^ 3 ∣ 60 := (pow_dvd_pow p hk3).trans hdvd60
    have hp3_le : p ^ 3 ≤ 60 := Nat.le_of_dvd (by norm_num) hp3_dvd
    have hp_lt4 : p < 4 := by
      by_contra hp4
      have hp_ge4 : 4 ≤ p := by omega
      have h64 : 64 ≤ p ^ 3 :=
        calc
          64 = 4 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge4 3
      omega
    have hp2 : 2 ≤ p := hp.out.two_le
    interval_cases p
    · norm_num at hp3_dvd
    · norm_num at hp3_dvd
  interval_cases k
  · rw [pow_zero] at hk
    have : Subsingleton ↥(P : Subgroup A5) := (Nat.card_eq_one_iff_unique.mp hk).1
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  · rw [pow_one] at hk
    have : IsCyclic ↥(P : Subgroup A5) := isCyclic_of_prime_card hk
    infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hk

/-- By `cccGraph_eq_nccGraph_of_all_sylow_abelian`, $\mathcal{CCC}(A_5) = \mathcal{NCC}(A_5)$. -/
theorem cccGraph_A5_eq_nccGraph_A5 : cccGraph A5 = nccGraph A5 :=
  cccGraph_eq_nccGraph_of_all_sylow_abelian all_sylow_abelian_A5

/-- Reference double transposition `(0 1)(2 3)` in $A_5$ (fixes `4 : Fin 5`). -/
def invA5 : A5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- Reference $3$-cycle `(0 1 2)` in $A_5$ (fixes `3, 4 : Fin 5`). -/
def cyc3A5 : A5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- Second double transposition `(0 2)(1 3)` in $A_5$ fixing `4 : Fin 5`. -/
private def v2A5 : A5 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- Reference $5$-cycle `(0 1 2 3 4)` in $A_5$. -/
def cyc5A5 : A5 :=
  ⟨⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
   Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- Reference $3$-cycle `(1 2 3)` in $A_5$ fixing `0` and `4`. -/
def cyc123A5 : A5 :=
  ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def c5Pow : Fin 5 → A5
  | 0 => 1
  | 1 => cyc5A5
  | 2 => cyc5A5 * cyc5A5
  | 3 => cyc5A5 * (cyc5A5 * cyc5A5)
  | 4 => (cyc5A5 * cyc5A5) * (cyc5A5 * cyc5A5)

private def c3Pow : Fin 3 → A5
  | 0 => 1
  | 1 => cyc3A5
  | 2 => cyc3A5 * cyc3A5

private def v4A5 : Fin 2 → Fin 2 → A5
  | 0, 0 => 1
  | 1, 0 => invA5
  | 0, 1 => v2A5
  | 1, 1 => invA5 * v2A5

/-- Explicit 60-element coset parametrization `Fin 5 × Fin 3 × Fin 2 × Fin 2 → A5`. -/
private def encodeA5 (p : Fin 5 × Fin 3 × Fin 2 × Fin 2) : A5 :=
  c5Pow p.1 * (v4A5 p.2.2.1 p.2.2.2 * c3Pow p.2.1)

private def decodeA5 (z : A5) : Fin 5 × Fin 3 × Fin 2 × Fin 2 :=
  let i : Fin 5 := z.1 4 + 1
  let w : A5 := c5Pow (-i) * z
  let b : Fin 2 × Fin 2 :=
    match w.1 3 with
    | 3 => (0, 0)
    | 2 => (1, 0)
    | 1 => (0, 1)
    | _ => (1, 1)
  let u : A5 := v4A5 b.1 b.2 * w
  let j : Fin 3 :=
    match u.1 0 with
    | 0 => 0
    | 1 => 1
    | _ => 2
  (i, j, b.1, b.2)

private theorem decodeA5_encodeA5 :
    ∀ p : Fin 5 × Fin 3 × Fin 2 × Fin 2, decodeA5 (encodeA5 p) = p := by
  decide

private theorem encodeA5_surjective : Function.Surjective encodeA5 := by
  have hinj : Function.Injective encodeA5 :=
    Function.LeftInverse.injective decodeA5_encodeA5
  have hcard : Fintype.card (Fin 5 × Fin 3 × Fin 2 × Fin 2) = Fintype.card A5 := by
    rw [fintypeCard_A5]
    decide
  exact (Fintype.bijective_iff_injective_and_card encodeA5).mpr ⟨hinj, hcard⟩ |>.2

private def isIdFun5 (f : Fin 5 → Fin 5) : Bool :=
  f 0 == 0 && f 1 == 1 && f 2 == 2 && f 3 == 3 && f 4 == 4

private theorem isIdFun5_iff (z : A5) :
    isIdFun5 (fun k => z.1 k) = true ↔ z = 1 := by
  constructor
  · intro h
    dsimp [isIdFun5] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    apply Subtype.ext
    apply Equiv.ext
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rintro rfl
    rfl

private def forceFin5 (x : Fin 5) : Fin 5 :=
  if x == 0 then 0
  else if x == 1 then 1
  else if x == 2 then 2
  else if x == 3 then 3
  else 4

private theorem forceFin5_eq (x : Fin 5) : forceFin5 x = x := by
  fin_cases x <;> rfl

private def tabFun5 (f : Fin 5 → Fin 5) : Fin 5 → Fin 5
  | 0 => forceFin5 (f 0)
  | 1 => forceFin5 (f 1)
  | 2 => forceFin5 (f 2)
  | 3 => forceFin5 (f 3)
  | 4 => forceFin5 (f 4)

private theorem tabFun5_eq (f : Fin 5 → Fin 5) : tabFun5 f = f := by
  funext k
  fin_cases k <;> simp [tabFun5, forceFin5_eq]

private def checkOrderFun5 (f : Fin 5 → Fin 5) : Bool :=
  let g := tabFun5 f
  isIdFun5 (fun k => g (g k)) ||
  isIdFun5 (fun k => g (g (g k))) ||
  isIdFun5 (fun k => g (g (g (g (g k)))))

private theorem encodeA5_order_cases :
    ∀ p : Fin 5 × Fin 3 × Fin 2 × Fin 2,
      checkOrderFun5 (fun k => (encodeA5 p).1 k) = true := by
  decide

/-- Every element of $A_5$ satisfies $z^2 = 1$, $z^3 = 1$, or $z^5 = 1$ (hence has order
$1$, $2$, $3$, or $5$). -/
theorem a5_order_cases (z : A5) :
    z = 1 ∨
    z ^ 2 = 1 ∨
    z ^ 3 = 1 ∨
    z ^ 5 = 1 := by
  obtain ⟨p, rfl⟩ := encodeA5_surjective z
  let u : A5 := encodeA5 p
  have h : checkOrderFun5 (fun k => u.1 k) = true := encodeA5_order_cases p
  dsimp [checkOrderFun5] at h
  rw [tabFun5_eq] at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h2 | h3) | h5
  · right; left
    rw [sq]
    exact (isIdFun5_iff (u * u)).mp h2
  · right; right; left
    have hu3 : u ^ 3 = u * (u * u) := by
      rw [pow_succ, pow_succ, pow_one]
      group
    rw [hu3]
    exact (isIdFun5_iff (u * (u * u))).mp h3
  · right; right; right
    have hu5 : u ^ 5 = u * (u * (u * (u * u))) := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
      group
    rw [hu5]
    exact (isIdFun5_iff (u * (u * (u * (u * u))))).mp h5

/-- All $15$ involutions of $A_5$ are conjugate to `invA5` via `(cyc5A5 ^ i) * (cyc123A5 ^ j)`
(`i : Fin 5`, `j : Fin 3`). -/
theorem a5_involution_conj_invA5 :
    ∀ x : A5, x ≠ 1 → x * x = 1 →
      ∃ i : Fin 5, ∃ j : Fin 3,
        ((cyc5A5 ^ i.val) * (cyc123A5 ^ j.val)) * invA5 =
          x * ((cyc5A5 ^ i.val) * (cyc123A5 ^ j.val)) := by
  decide

/-- In $A_5$, no element of order $3$ commutes with an element of order $2$. -/
private theorem a5_no_commute_ord3_ord2 {x y : A5} (hcomm : Commute x y)
    (hx1 : x ≠ 1) (hx3 : x ^ 3 = 1) (hy1 : y ≠ 1) (hy2 : y ^ 2 = 1) : False := by
  let z : A5 := x * y
  have hz4 : z ^ 4 = x := by
    dsimp [z]
    rw [hcomm.mul_pow, show (4 : ℕ) = 3 + 1 from rfl, pow_add, hx3, one_mul, pow_one,
      show (3 + 1 : ℕ) = 2 * 2 from rfl, pow_mul, hy2, one_pow, mul_one]
  have hz3 : z ^ 3 = y := by
    dsimp [z]
    rw [hcomm.mul_pow, hx3, one_mul, show (3 : ℕ) = 2 + 1 from rfl, pow_add, hy2, one_mul, pow_one]
  have hz6 : z ^ 6 = 1 := by
    dsimp [z]
    rw [hcomm.mul_pow, show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hx3, one_pow, one_mul,
      mul_comm 3 2, pow_mul, hy2, one_pow]
  rcases a5_order_cases z with h1 | h2 | h3 | h5
  · apply hy1
    rw [← hz3, h1, one_pow]
  · apply hx1
    rw [← hz4, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, one_pow]
  · exact hy1 (hz3.symm.trans h3)
  · apply hy1
    have hz1 : z = 1 := by
      have h6 : z ^ 5 * z = 1 := by rw [← pow_succ, hz6]
      rwa [h5, one_mul] at h6
    rw [← hz3, hz1, one_pow]

/-- In $A_5$, no element of order $5$ commutes with an element of order $2$ or $3$. -/
private theorem a5_no_commute_ord5_ord23 {x y : A5} (hcomm : Commute x y)
    (hx1 : x ≠ 1) (hx5 : x ^ 5 = 1) (hy1 : y ≠ 1) (hy6 : y ^ 6 = 1) : False := by
  let z : A5 := x * y
  have hz6 : z ^ 6 = x := by
    dsimp [z]
    rw [hcomm.mul_pow, hy6, mul_one, pow_succ, hx5, one_mul]
  have hz5 : z ^ 5 = y ^ 5 := by
    dsimp [z]
    rw [hcomm.mul_pow, hx5, one_mul]
  rcases a5_order_cases z with h1 | h2 | h3 | h5
  · apply hx1
    rw [← hz6, h1, one_pow]
  · apply hx1
    rw [← hz6, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, h2, one_pow]
  · apply hx1
    rw [← hz6, show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
  · apply hy1
    have hy5 : y ^ 5 = 1 := hz5.symm.trans h5
    have h6 : y ^ 5 * y = 1 := by rw [← pow_succ, hy6]
    rwa [hy5, one_mul] at h6

/-- In $A_5$, if two commuting elements satisfy `x ≠ 1`, `x ^ p = 1`, `y ^ p = 1` for a prime `p`
with `¬ (p * p ∣ 60)` (such as `p = 3` or `p = 5`), then `y ∈ Subgroup.zpowers x`. -/
private theorem a5_commute_prime_mem_zpowers {p : ℕ} [hp : Fact p.Prime]
    (hndvd : ¬ (p * p ∣ 60)) {x y : A5} (hcomm : Commute x y)
    (hx1 : x ≠ 1) (hxp : x ^ p = 1) (hyp : y ^ p = 1) :
    y ∈ Subgroup.zpowers x := by
  by_cases hy1 : y = 1
  · rw [hy1]
    exact Subgroup.one_mem _
  · have hord_x : orderOf x = p := orderOf_eq_prime hxp hx1
    have hord_y : orderOf y = p := orderOf_eq_prime hyp hy1
    have hcard_x : Nat.card ↥(Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hord_x]
    have hcard_y : Nat.card ↥(Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hord_y]
    have : Fact (Nat.card ↥(Subgroup.zpowers y)).Prime := ⟨hcard_y ▸ hp.out⟩
    let I : Subgroup ↥(Subgroup.zpowers y) :=
      (Subgroup.zpowers x).comap (Subgroup.zpowers y).subtype
    rcases I.eq_bot_or_eq_top_of_prime_card with hI_bot | hI_top
    · let φ : (↥(Subgroup.zpowers x) × ↥(Subgroup.zpowers y)) →* A5 :=
        { toFun := fun ab => ab.1.1 * ab.2.1
          map_one' := mul_one 1
          map_mul' := fun u v => by
            obtain ⟨mx, hmx⟩ := Subgroup.mem_zpowers_iff.mp v.1.2
            obtain ⟨my, hmy⟩ := Subgroup.mem_zpowers_iff.mp u.2.2
            have hcyx : Commute u.2.1 v.1.1 := by
              rw [← hmx, ← hmy]
              exact (hcomm.symm.zpow_left my).zpow_right mx
            calc
              (u.1.1 * v.1.1) * (u.2.1 * v.2.1)
                  = u.1.1 * (v.1.1 * u.2.1) * v.2.1 := by group
              _ = u.1.1 * (u.2.1 * v.1.1) * v.2.1 := by rw [hcyx.symm.eq]
              _ = (u.1.1 * u.2.1) * (v.1.1 * v.2.1) := by group }
      have hφ_inj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro ⟨a, b⟩ hab
        have hmul1 : a.1 * b.1 = 1 := hab
        have hb_eq : b.1 = a.1⁻¹ := eq_inv_of_mul_eq_one_right hmul1
        have hb_in_x : b.1 ∈ Subgroup.zpowers x := by
          rw [hb_eq]
          exact Subgroup.inv_mem _ a.2
        have hb_in_I : b ∈ I := hb_in_x
        rw [hI_bot, Subgroup.mem_bot] at hb_in_I
        subst hb_in_I
        have ha1 : a.1 = 1 := by simpa using hmul1
        have ha_eq : a = 1 := Subtype.ext ha1
        subst ha_eq
        exact Subgroup.one_mem ⊥
      have hbij : Function.Bijective φ.rangeRestrict :=
        ⟨fun u v huv => hφ_inj (congrArg Subtype.val huv), φ.rangeRestrict_surjective⟩
      have hcard_range : Nat.card ↥φ.range = p * p := by
        rw [← Nat.card_congr (Equiv.ofBijective φ.rangeRestrict hbij),
          Nat.card_prod, hcard_x, hcard_y]
      have hdvd : p * p ∣ 60 := by
        rw [← hcard_range, ← card_A5]
        exact Subgroup.card_subgroup_dvd_card φ.range
      exact False.elim (hndvd hdvd)
    · have hy_mem : (⟨y, Subgroup.mem_zpowers y⟩ : ↥(Subgroup.zpowers y)) ∈ I := by
        rw [hI_top]
        trivial
      exact hy_mem

/-- On $A_5$, $\mathcal{CyCC}(A_5) = \mathcal{CCC}(A_5)$. -/
theorem cyccGraph_A5_eq_cccGraph_A5 : cyccGraph A5 = cccGraph A5 := by
  apply le_antisymm (cyccGraph_le_cccGraph A5)
  rintro C₁ C₂ ⟨hne, x, hx, y, hy, hcomm⟩
  by_cases hx1 : x = 1
  · rw [hx1] at hx
    exact ⟨hne, 1, hx, y, hy, isCyclic_closure_one_left y⟩
  · by_cases hy1 : y = 1
    · rw [hy1] at hy
      have hswap := (isCyclic_closure_pair_comm (1 : A5) x).mp (isCyclic_closure_one_left x)
      exact ⟨hne, x, hx, 1, hy, hswap⟩
    · have hcyc_of_mem_x : y ∈ Subgroup.zpowers x →
          IsCyclic ↥(Subgroup.closure ({x, y} : Set A5)) := by
        intro hyx
        have hle : Subgroup.closure ({x, y} : Set A5) ≤ Subgroup.zpowers x := by
          rw [Subgroup.closure_le]
          intro u hu
          rcases Set.mem_insert_iff.mp hu with hux | hu'
          · rw [hux]; exact Subgroup.mem_zpowers x
          · rw [Set.mem_singleton_iff.mp hu']; exact hyx
        exact Subgroup.isCyclic_of_le hle
      rcases a5_order_cases x with h_x1 | hx2 | hx3 | hx5
      · exact False.elim (hx1 h_x1)
      · rcases a5_order_cases y with h_y1 | hy2 | hy3 | hy5
        · exact False.elim (hy1 h_y1)
        · -- Both `x` and `y` are involutions: conjugate in `A_5`, contradicting `C₁ ≠ C₂`!
          have hx2' : x * x = 1 := by rwa [← sq]
          have hy2' : y * y = 1 := by rwa [← sq]
          obtain ⟨ix, jx, hgx⟩ := a5_involution_conj_invA5 x hx1 hx2'
          obtain ⟨iy, jy, hgy⟩ := a5_involution_conj_invA5 y hy1 hy2'
          let gx : A5 := (cyc5A5 ^ ix.val) * (cyc123A5 ^ jx.val)
          let gy : A5 := (cyc5A5 ^ iy.val) * (cyc123A5 ^ jy.val)
          have hconj_x : IsConj invA5 x :=
            isConj_iff.mpr ⟨gx, mul_inv_eq_iff_eq_mul.mpr hgx⟩
          have hconj_y : IsConj invA5 y :=
            isConj_iff.mpr ⟨gy, mul_inv_eq_iff_eq_mul.mpr hgy⟩
          have hmkx : ConjClasses.mk x = C₁ := ConjClasses.mem_carrier_iff_mk_eq.mp hx
          have hmky : ConjClasses.mk y = C₂ := ConjClasses.mem_carrier_iff_mk_eq.mp hy
          have heq_mk : ConjClasses.mk x = ConjClasses.mk y :=
            ConjClasses.mk_eq_mk_iff_isConj.mpr (hconj_x.symm.trans hconj_y)
          exact False.elim (hne (hmkx.symm.trans (heq_mk.trans hmky)))
        · exact False.elim (a5_no_commute_ord3_ord2 hcomm.symm hy1 hy3 hx1 hx2)
        · have hx6 : x ^ 6 = 1 := by
            rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hx2, one_pow]
          exact False.elim (a5_no_commute_ord5_ord23 hcomm.symm hy1 hy5 hx1 hx6)
      · rcases a5_order_cases y with h_y1 | hy2 | hy3 | hy5
        · exact False.elim (hy1 h_y1)
        · exact False.elim (a5_no_commute_ord3_ord2 hcomm hx1 hx3 hy1 hy2)
        · have : Fact (Nat.Prime 3) := ⟨by decide⟩
          have hyx := a5_commute_prime_mem_zpowers (by norm_num) hcomm hx1 hx3 hy3
          exact ⟨hne, x, hx, y, hy, hcyc_of_mem_x hyx⟩
        · have hx6 : x ^ 6 = 1 := by
            rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hx3, one_pow]
          exact False.elim (a5_no_commute_ord5_ord23 hcomm.symm hy1 hy5 hx1 hx6)
      · rcases a5_order_cases y with h_y1 | hy2 | hy3 | hy5
        · exact False.elim (hy1 h_y1)
        · have hy6 : y ^ 6 = 1 := by
            rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hy2, one_pow]
          exact False.elim (a5_no_commute_ord5_ord23 hcomm hx1 hx5 hy1 hy6)
        · have hy6 : y ^ 6 = 1 := by
            rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hy3, one_pow]
          exact False.elim (a5_no_commute_ord5_ord23 hcomm hx1 hx5 hy1 hy6)
        · have : Fact (Nat.Prime 5) := ⟨by decide⟩
          have hyx := a5_commute_prime_mem_zpowers (by norm_num) hcomm hx1 hx5 hy5
          exact ⟨hne, x, hx, y, hy, hcyc_of_mem_x hyx⟩

/-- Full collapse of the first three graphs on $A_5$:
$\mathcal{CyCC}(A_5) = \mathcal{CCC}(A_5) = \mathcal{NCC}(A_5)$. -/
theorem cyccGraph_A5_eq_nccGraph_A5 : cyccGraph A5 = nccGraph A5 :=
  cyccGraph_A5_eq_cccGraph_A5.trans cccGraph_A5_eq_nccGraph_A5

/-- The stabilizer of `4 : Fin 5` in $A_5$ (isomorphic to $A_4$ of order $12$). -/
def Stab4SubgroupA5 : Subgroup A5 where
  carrier := {σ : A5 | σ.1 4 = 4}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    have ha' : a.1 4 = 4 := ha
    have hb' : b.1 4 = 4 := hb
    change a.1 (b.1 4) = 4
    rw [hb', ha']
  inv_mem' {a} ha := by
    have ha' : a.1 4 = 4 := ha
    change (a.1⁻¹) 4 = 4
    have h := congrArg (fun k : Fin 5 => (a.1⁻¹) k) ha'
    simpa using h.symm

instance instDecidableMemStab4SubgroupA5 : DecidablePred (· ∈ Stab4SubgroupA5) :=
  fun σ => decEq (σ.1 4) 4

theorem stab4_commutator_sq_eq_one :
    ∀ a b : ↥Stab4SubgroupA5,
      (a * b * a⁻¹ * b⁻¹) * (a * b * a⁻¹ * b⁻¹) = 1 := by
  decide

theorem stab4_involutions_commute :
    ∀ u v : ↥Stab4SubgroupA5, u * u = 1 → v * v = 1 → u * v = v * u := by
  decide

theorem stab4_involution_mul_closed :
    ∀ u v : ↥Stab4SubgroupA5, u * u = 1 → v * v = 1 → (u * v) * (u * v) = 1 := by
  decide

/-- The stabilizer `Stab4SubgroupA5` ($\cong A_4$) is solvable of derived length $2$. -/
theorem isSolvable_Stab4SubgroupA5 : Group.IsSolvable ↥Stab4SubgroupA5 := by
  let V : Subgroup ↥Stab4SubgroupA5 :=
    { carrier := {u | u * u = 1}
      one_mem' := mul_one 1
      mul_mem' := fun {u v} hu hv => stab4_involution_mul_closed u v hu hv
      inv_mem' := fun {u} hu => by
        change u⁻¹ * u⁻¹ = 1
        calc
          u⁻¹ * u⁻¹ = (u * u)⁻¹ := (mul_inv_rev u u).symm
          _ = 1 := by rw [hu, inv_one] }
  have h1_le : Subgroup.derivedSeries ↥Stab4SubgroupA5 1 ≤ V := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_eq_closure, Subgroup.closure_le]
    rintro w ⟨a, b, rfl⟩
    exact stab4_commutator_sq_eq_one a b
  have h2_bot : Subgroup.derivedSeries ↥Stab4SubgroupA5 2 = ⊥ := by
    rw [eq_bot_iff, show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ]
    refine (Subgroup.commutator_mono h1_le h1_le).trans ?_
    rw [Subgroup.commutator_le]
    intro u hu v hv
    rw [Subgroup.mem_bot, commutatorElement_def, stab4_involutions_commute u v hu hv]
    group
  exact ⟨⟨2, h2_bot⟩⟩

theorem a5_inv_ne_conj_cyc3 :
    ∀ x : A5, x * cyc3A5 * x⁻¹ ≠ invA5 := by
  decide

theorem a5_no_conj_cyc3_comm_inv :
    ∀ x : A5, invA5 * (x * cyc3A5 * x⁻¹) ≠ (x * cyc3A5 * x⁻¹) * invA5 := by
  decide

/-- The classes of `(0 1)(2 3)` and `(0 1 2)` are adjacent in $\mathcal{SCC}(A_5)$ (generating
$A_4$) yet **not** adjacent in $\mathcal{NCC}(A_5)$. -/
theorem sccGraph_A5_adj_inv_cyc3 :
    (sccGraph A5).Adj (ConjClasses.mk invA5) (ConjClasses.mk cyc3A5) := by
  have hne : ConjClasses.mk invA5 ≠ ConjClasses.mk cyc3A5 := by
    intro heq
    obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm)
    exact a5_inv_ne_conj_cyc3 x hx
  rw [sccGraph_adj_mk_iff]
  refine ⟨hne, 1, ?_⟩
  have h1 : (1 : A5) * cyc3A5 * 1⁻¹ = cyc3A5 := by group
  rw [h1]
  have : Group.IsSolvable ↥Stab4SubgroupA5 := isSolvable_Stab4SubgroupA5
  have hle : Subgroup.closure ({invA5, cyc3A5} : Set A5) ≤ Stab4SubgroupA5 := by
    rw [Subgroup.closure_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with hu1 | hu'
    · rw [hu1]
      change invA5.1 4 = 4
      decide
    · rw [Set.mem_singleton_iff.mp hu']
      change cyc3A5.1 4 = 4
      decide
  exact isSolvable_of_le hle

theorem not_nccGraph_A5_adj_inv_cyc3 :
    ¬ (nccGraph A5).Adj (ConjClasses.mk invA5) (ConjClasses.mk cyc3A5) := by
  rw [← cccGraph_A5_eq_nccGraph_A5, cccGraph_adj_mk_iff]
  rintro ⟨_, x, hcomm⟩
  exact a5_no_conj_cyc3_comm_inv x hcomm.eq

/-- Strict separation at the fourth level on $A_5$: $\mathcal{NCC}(A_5) \neq \mathcal{SCC}(A_5)$. -/
theorem nccGraph_A5_ne_sccGraph_A5 : nccGraph A5 ≠ sccGraph A5 := by
  intro heq
  apply not_nccGraph_A5_adj_inv_cyc3
  rw [heq]
  exact sccGraph_A5_adj_inv_cyc3

end SeparationA5

end NilpotentConjugacyDominance
