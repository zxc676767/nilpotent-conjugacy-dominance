# Dominant Vertices of the Nilpotent Conjugacy Class Graph and Equalities in the Conjugacy Class Graph Hierarchy

This repository contains the manuscript (`main.tex`), unconditional **Lean 4** formalization (`lean/`), and standalone **Rust** computational verification suite (`scripts/verify_conjugacy_dominance.rs`) resolving open problems across the four-graph conjugacy class hierarchy $\mathcal{CyCC}(G) \subseteq \mathcal{CCC}(G) \subseteq \mathcal{NCC}(G) \subseteq \mathcal{SCC}(G)$ posed by Peter J. Cameron, Firdous Ee Jannat, Rajat Kanti Nath, and Reza Sharafdini in *"A survey on conjugacy class graphs of groups"*, *Expositiones Mathematicae* **42**(4) (2024), 125585 (`arXiv:2403.09423`):

1. **Exact Dominance and Completeness Theory of the Cyclic Conjugacy Class Graph $\mathcal{CyCC}(G)$**:
   - **Constructive Cyclicizer Subgroup & Cyclic Dominance (`cyclicizerSubgroup`, `dominantVertices_cyccGraph_eq_cyclicizer`, `card_dominantVertices_cyccGraph_eq`)**: Elementary proof (without the Fundamental Theorem of Finite Abelian Groups) that $\mathrm{Cyc}(G) = \{g \in G : \forall h \in G,\; \langle g, h \rangle \text{ is cyclic}\}$ is a central subgroup of every finite group $G$ satisfying $\operatorname{DV}(\mathcal{CyCC}(G)) = \operatorname{Cl}(\mathrm{Cyc}(G))$ and $|\operatorname{DV}(\mathcal{CyCC}(G))| = |\mathrm{Cyc}(G)|$.
   - **Completeness & Order-8 Separation (`cyccGraph_complete_iff_isCyclic`, `card_dominantVertices_cyccGraph_Q8Group`, `card_dominantVertices_cyccGraph_D8Group`)**: $\mathcal{CyCC}(G)$ is complete iff $G$ is cyclic, and $Q_8$ vs. $D_8$ separates $|\operatorname{DV}(\mathcal{CyCC}(G))|$ ($2$ vs. $1$) at order $8$ despite $|Z(Q_8)| = |Z(D_8)| = 2$.
2. **Problem 2.5 (`Prob-DV-set`) for the Nilpotent Conjugacy Class Graph $\mathcal{NCC}(G)$** (equivalently Problem 6.3 for isolated vertices of $\overline{\mathcal{NCC}(G)}$):
   - **Sylow-in-Centralizer Criterion (`mem_dominantVertices_nccGraph_prime_pow_iff`)**: For a $p$-element $g \in G$, $g^G \in \operatorname{DV}(\mathcal{NCC}(G))$ if and only if $C_G(g)$ meets every conjugacy class of $p'$-elements of $G$.
   - **Power Closure & Abelian-Sylow Centrality Obstruction (`dominantVertices_nccGraph_zpow`, `abelian_sylow_prime_pow_dominant_mem_center`)**: $\operatorname{DV}(\mathcal{NCC}(G))$ is closed under powers and primary components, and any $p$-element $g$ with $g^G \in \operatorname{DV}(\mathcal{NCC}(G))$ lies in $Z(G)$ whenever the Sylow $p$-subgroups of $G$ are abelian.
   - **General Primary Characterization (`mem_dominantVertices_nccGraph_general_primary_iff`)**: Exact characterization for elements $g \in G$ of arbitrary mixed order, implying $\operatorname{DV}(\mathcal{NCC}(G)) = \operatorname{Cl}(Z(G))$ and $Z_\infty(G) = \operatorname{Nil}(G) = Z(G)$ whenever $\mathcal{CCC}(G) = \mathcal{NCC}(G)$ (in particular, whenever all Sylow subgroups of $G$ are abelian).
3. **Disproof of $\operatorname{DV}(\mathcal{NCC}(G)) = \operatorname{Cl}(\operatorname{Nil}(G))$, Resolution of the $\mathcal{NCC}$-Analogue of Problem 6.1 (`size-DV`), Sharp Affine Minimality, and Unbounded Zero-Hypercentre Dominance**:
   - **Order-144 Counterexample (`G144 = AffineGroup 3 2 SD16Subgroup`)**: $G_{144} = \mathbb{F}_3^2 \rtimes SD_{16}$ is a finite solvable group of order $144$ with $Z(G_{144}) = Z_\infty(G_{144}) = \operatorname{Nil}(G_{144}) = \{1\}$, yet $\operatorname{DV}(\mathcal{NCC}(G_{144})) = \{1^{G_{144}}, (0, s)^{G_{144}}\}$ has cardinality `2` (`dominantVertices_nccGraph_G144_eq`, `card_dominantVertices_nccGraph_G144`).
   - **Affine Orbit–Stabilizer Minimality (`affine_orbit_stabilizer_minimality`)**: Across all distinct primes $p \neq q$, dimensions $d \ge 1$, and $p$-subgroups $P \le \mathrm{GL}_d(\mathbb{F}_q)$ with $Z(\mathbb{F}_q^d \rtimes P) = \bot$ and $\operatorname{DV}(\mathcal{NCC}(\mathbb{F}_q^d \rtimes P)) \neq \{1^G\}$, one has $|\mathbb{F}_q^d \rtimes P| \ge 144$.
   - **Direct-Product Factorization & Unbounded Zero-Hypercentre Dominance (`mem_dominantVertices_nccGraph_prod_iff`, `iterated_G144_unbounded_dominance`)**: $\operatorname{DV}(\mathcal{NCC}(G_1 \times G_2)) \simeq \operatorname{DV}(\mathcal{NCC}(G_1)) \times \operatorname{DV}(\mathcal{NCC}(G_2))$; in particular, for every $m \in \mathbb{N}$, $G_{144}^m$ is a finite solvable group of order $144^m$ with $Z(G_{144}^m) = Z_\infty(G_{144}^m) = \operatorname{Nil}(G_{144}^m) = \{1\}$ yet $|\operatorname{DV}(\mathcal{NCC}(G_{144}^m))| = 2^m$.
4. **Full Four-Graph Hierarchy `(2)` Equalities, Sharp Minimum-Order Separations, and CFSG-Free Solvable Collapse**:
   - **Minimum-Order Separation for $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$ at $|G| = 12$ (`cyccGraph_A4_eq_cccGraph_A4`, `min_order_cyccGraph_eq_cccGraph_with_elem_abelian_sq`)**: $A_4$ contains $V_4 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ yet satisfies $\mathcal{CyCC}(A_4) = \mathcal{CCC}(A_4) = \mathcal{NCC}(A_4)$, and `12` is the sharp minimum order.
   - **Minimum-Order Separation for $\mathcal{CCC}(G) = \mathcal{NCC}(G)$ at $|G| = 24$ (`cccGraph_SL2F3_eq_nccGraph_SL2F3`, `min_order_cccGraph_eq_nccGraph_with_nonabelian_sylow`)**: $\mathrm{SL}_2(\mathbb{F}_3)$ has non-abelian Sylow $2$-subgroup $Q_8$ yet satisfies $\mathcal{CyCC}(\mathrm{SL}_2(\mathbb{F}_3)) = \mathcal{CCC}(\mathrm{SL}_2(\mathbb{F}_3)) = \mathcal{NCC}(\mathrm{SL}_2(\mathbb{F}_3))$, and `24` is the sharp minimum order.
   - **CFSG-Free Solvable Collapse & Non-Solvable $A_5$ Separation (`solvable_nccGraph_complete_iff_isNilpotent`, `solvable_nccGraph_eq_sccGraph_iff_isNilpotent`, `cyccGraph_A5_eq_nccGraph_A5`, `nccGraph_A5_ne_sccGraph_A5`)**: Unconditional CFSG-free proof that for every finite solvable group $G$, $\mathcal{NCC}(G)$ is complete $\iff \mathcal{NCC}(G) = \mathcal{SCC}(G) \iff G$ is nilpotent, while $\mathcal{CyCC}(A_5) = \mathcal{CCC}(A_5) = \mathcal{NCC}(A_5) \neq \mathcal{SCC}(A_5)$.

---

## Repository Structure & Verified Line Counts

All line counts below are exact UTF-8 line counts:

| File | UTF-8 Lines | Purpose |
| :--- | ---: | :--- |
| `lean/NilpotentConjugacyDominance.lean` | `10` | Root library entry point |
| `lean/NilpotentConjugacyDominance/Basic.lean` | `689` | Graph definitions, conjugation invariance, Jordan's Lemma, $\operatorname{DV}(\mathcal{CCC}(G)) = \operatorname{Cl}(Z(G))$, hypercentre |
| `lean/NilpotentConjugacyDominance/Cyclicizer.lean` | `784` | Constructive cyclicizer subgroup, $\operatorname{DV}(\mathcal{CyCC}(G)) = \operatorname{Cl}(\mathrm{Cyc}(G))$, completeness iff cyclic, $Q_8$ vs. $D_8$ |
| `lean/NilpotentConjugacyDominance/Characterization.lean` | `869` | Primary decomposition, Theorem 1A, power closure, Abelian-Sylow obstruction, general primary criterion |
| `lean/NilpotentConjugacyDominance/Counterexample144.lean` | `1485` | Generic `AffineGroup q d P`, $SD_{16}$ and $G_{144}$, $|\operatorname{DV}(\mathcal{NCC}(G_{144}))| = 2$, order-72 obstruction, affine minimality |
| `lean/NilpotentConjugacyDominance/Products.lean` | `597` | Surjective quotient preservation, direct-product factorization, $|\operatorname{DV}(\mathcal{NCC}(G_{144}^m))| = 2^m$ with $Z_\infty = \bot$ |
| `lean/NilpotentConjugacyDominance/Hierarchy.lean` | `756` | Exact hierarchy criteria, $A_4$ separation & order-12 minimality, $\mathrm{SL}_2(\mathbb{F}_3)$ separation & order-24 minimality |
| `lean/NilpotentConjugacyDominance/SolvableHierarchy.lean` | `1008` | $\mathcal{SCC}(G)$, CFSG-free solvable $\mathcal{NCC}(G) = \mathcal{SCC}(G) \iff$ nilpotent, non-solvable $A_5$ separation |
| `lean/NilpotentConjugacyDominance/AxiomAudit.lean` | `642` | Compile-time `#guard_msgs in #print axioms` audit across all `84` theorem declarations |
| **Lean 4 Total (`9` files)** | **`6840`** | `0` unproved goals, `0` custom axioms, `0` `native_decide`, `0` warnings, `0` CFSG |
| `scripts/verify_conjugacy_dominance.rs` | `1363` | Standalone Rust suite across `23` benchmark groups, all `4` graphs, $G_{144}$, and $G_{144} \times G_{144}$ (`|G| = 20,736`) |
| **Combined Verified Code (`10` files)** | **`8203`** | Full formal + computational verification |

---

## Build & Verification Instructions

### 1. Lean 4 Formalization (`leanprover/lean4:v4.37.1`, `Mathlib4 v4.37.1`)

```powershell
Set-Location lean
lake build
```

`lake build` compiles all `9` Lean modules including `AxiomAudit.lean` (`84` `#guard_msgs in #print axioms` checks) with exit code `0` and `0` warnings, verifying that every theorem depends only on `{propext, Classical.choice, Quot.sound}`.

### 2. Standalone Rust Computational Verification Suite

```powershell
rustc --edition 2021 -O -D warnings scripts/verify_conjugacy_dominance.rs -o verify_conjugacy_dominance
./verify_conjugacy_dominance
```
