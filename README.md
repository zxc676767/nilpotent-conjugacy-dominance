# Dominant Vertices of the Nilpotent Conjugacy Class Graph and Equalities in the Conjugacy Class Graph Hierarchy

This repository contains the manuscript (`main.tex`), unconditional **Lean 4** formalization (`lean/`), and standalone **Rust** computational verification suite (`scripts/verify_conjugacy_dominance.rs`) resolving open problems posed by Peter J. Cameron, Firdous Ee Jannat, Rajat Kanti Nath, and Reza Sharafdini in *"A survey on conjugacy class graphs of groups"*, *Expositiones Mathematicae* **42**(4) (2024), 125585 (`arXiv:2403.09423`):

1. **Problem 2.5 (`Prob-DV-set`) for the Nilpotent Conjugacy Class Graph $\mathcal{NCC}(G)$** (equivalently Problem 6.3 for isolated vertices of $\overline{\mathcal{NCC}(G)}$):
   - **Sylow-in-Centralizer Criterion (`mem_dominantVertices_nccGraph_prime_pow_iff`)**: For a $p$-element $g \in G$, $g^G \in DV(\mathcal{NCC}(G))$ if and only if $C_G(g)$ meets every conjugacy class of $p'$-elements of $G$.
   - **Power Closure & Abelian-Sylow Centrality Obstruction (`dominantVertices_nccGraph_zpow`, `abelian_sylow_prime_pow_dominant_mem_center`)**: $DV(\mathcal{NCC}(G))$ is closed under powers and primary components, and any $p$-element $g$ with $g^G \in DV(\mathcal{NCC}(G))$ lies in $Z(G)$ whenever the Sylow $p$-subgroups of $G$ are abelian.
   - **General Primary Characterization (`mem_dominantVertices_nccGraph_general_primary_iff`)**: Exact characterization for elements $g \in G$ of arbitrary mixed order, implying $DV(\mathcal{NCC}(G)) = \operatorname{Cl}(Z(G))$ and $Z_\infty(G) = \operatorname{Nil}(G) = Z(G)$ whenever $\mathcal{CCC}(G) = \mathcal{NCC}(G)$ (in particular, whenever all Sylow subgroups of $G$ are abelian).
2. **Disproof of $DV(\mathcal{NCC}(G)) = \operatorname{Cl}(\operatorname{Nil}(G))$, Resolution of the $\mathcal{NCC}$-Analogue of Problem 6.1 (`size-DV`), and Sharp Affine Minimality**:
   - **Order-144 Counterexample (`G144 = AffineGroup 3 2 SD16Subgroup`)**: $G_{144} = \mathbb{F}_3^2 \rtimes SD_{16}$ has $|G_{144}| = 144$ and $Z(G_{144}) = Z_\infty(G_{144}) = \operatorname{Nil}(G_{144}) = \{1\}$, yet $DV(\mathcal{NCC}(G_{144})) = \{1^{G_{144}}, (0, s)^{G_{144}}\}$ has cardinality exactly `2` (`dominantVertices_nccGraph_G144_eq`, `card_dominantVertices_nccGraph_G144`).
   - **Affine Orbit–Stabilizer Minimality (`affine_orbit_stabilizer_minimality`)**: Across all distinct primes $p \neq q$, dimensions $d \ge 1$, and $p$-subgroups $P \le \mathrm{GL}_d(\mathbb{F}_q)$ with $Z(\mathbb{F}_q^d \rtimes P) = \bot$ and $DV(\mathcal{NCC}(\mathbb{F}_q^d \rtimes P)) \neq \{1^G\}$, one has $|\mathbb{F}_q^d \rtimes P| \ge 144$.
3. **Section 6 Hierarchy `(2)` Equalities and Sharp Minimum-Order Separations from Element Graphs**:
   - **Minimum-Order Separation for $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$ at $|G| = 12$ (`cyccGraph_A4_eq_cccGraph_A4`, `min_order_cyccGraph_eq_cccGraph_with_elem_abelian_sq`)**: $A_4$ contains $V_4 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ yet satisfies $\mathcal{CyCC}(A_4) = \mathcal{CCC}(A_4) = \mathcal{NCC}(A_4)$, and `12` is the sharp minimum order among all finite groups containing $\mathbb{Z}_p \times \mathbb{Z}_p$ with $\mathcal{CyCC}(G) = \mathcal{CCC}(G)$.
   - **Minimum-Order Separation for $\mathcal{CCC}(G) = \mathcal{NCC}(G)$ at $|G| = 24$ (`cccGraph_SL2F3_eq_nccGraph_SL2F3`, `min_order_cccGraph_eq_nccGraph_with_nonabelian_sylow`)**: $\mathrm{SL}_2(\mathbb{F}_3)$ has non-abelian Sylow $2$-subgroup $Q_8$ yet satisfies $\mathcal{CyCC}(\mathrm{SL}_2(\mathbb{F}_3)) = \mathcal{CCC}(\mathrm{SL}_2(\mathbb{F}_3)) = \mathcal{NCC}(\mathrm{SL}_2(\mathbb{F}_3))$, and `24` is the sharp minimum order among all finite groups with a non-abelian Sylow subgroup satisfying $\mathcal{CCC}(G) = \mathcal{NCC}(G)$.

---

## Repository Structure & Verified Line Counts

All line counts below are exact UTF-8 line counts:

| File | UTF-8 Lines | Purpose |
| :--- | ---: | :--- |
| `lean/NilpotentConjugacyDominance.lean` | `7` | Root library entry point |
| `lean/NilpotentConjugacyDominance/Basic.lean` | `689` | Graph definitions, conjugation invariance, Jordan's Lemma, $DV(\mathcal{CCC}(G)) = \operatorname{Cl}(Z(G))$, hypercentre |
| `lean/NilpotentConjugacyDominance/Characterization.lean` | `869` | Primary decomposition, Theorem 1A, power closure, Abelian-Sylow obstruction, general primary criterion |
| `lean/NilpotentConjugacyDominance/Counterexample144.lean` | `1485` | Generic `AffineGroup q d P`, $SD_{16}$ and $G_{144}$, $|DV(\mathcal{NCC}(G_{144}))| = 2$, order-72 obstruction, affine minimality |
| `lean/NilpotentConjugacyDominance/Hierarchy.lean` | `756` | Exact hierarchy criteria, $A_4$ separation & order-12 minimality, $\mathrm{SL}_2(\mathbb{F}_3)$ separation & order-24 minimality |
| `lean/NilpotentConjugacyDominance/AxiomAudit.lean` | `401` | Compile-time `#guard_msgs in #print axioms` audit across all `51` theorem declarations |
| **Lean 4 Total (`6` files)** | **`4207`** | `0` unproved goals, `0` custom axioms, `0` `native_decide`, `0` warnings |
| `scripts/verify_conjugacy_dominance.rs` | `999` | Standalone Rust verification suite across `23` benchmark groups and the `9`-class table of $G_{144}$ |
| **Combined Verified Code (`7` files)** | **`5206`** | Full formal + computational verification |

---

## Build & Verification Instructions

### 1. Lean 4 Formalization (`leanprover/lean4:v4.37.1`, `Mathlib4 v4.37.1`)

```powershell
Set-Location lean
lake build
```

`lake build` compiles all `6` Lean modules including `AxiomAudit.lean` (`51` `#guard_msgs in #print axioms` checks) with exit code `0` and `0` warnings, verifying that every theorem depends only on `{propext, Classical.choice, Quot.sound}`.

### 2. Standalone Rust Computational Verification Suite

```powershell
rustc --edition 2021 -O -D warnings scripts/verify_conjugacy_dominance.rs -o verify_conjugacy_dominance
./verify_conjugacy_dominance
```
