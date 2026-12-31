//! Computational verification suite for:
//! "Dominant Vertices of the Nilpotent Conjugacy Class Graph and Equalities
//!  in the Conjugacy Class Graph Hierarchy"
//!
//! Compiles standalone with zero external dependencies:
//!   rustc --edition 2021 -O -D warnings scripts/verify_conjugacy_dominance.rs

use std::collections::{HashMap, HashSet};

/// Finite group represented by an explicit Cayley table on `0..n` (`0` = identity).
struct FiniteGroup {
    name: String,
    n: usize,
    mul: Vec<Vec<usize>>,
    inv: Vec<usize>,
    ord: Vec<usize>,
}

/// Summary metrics for a finite group's four conjugacy class graphs and radical subgroups.
struct GroupSummary {
    name: String,
    order: usize,
    num_classes: usize,
    cyclicizer_size: usize,
    center_size: usize,
    hypercentre_size: usize,
    baer_nil_size: usize,
    dv_cycc: usize,
    dv_ccc: usize,
    dv_ncc: usize,
    dv_scc: usize,
    edges_cycc: usize,
    edges_ccc: usize,
    edges_ncc: usize,
    edges_scc: usize,
    is_cyclic: bool,
    is_abelian: bool,
    is_nilpotent: bool,
    is_solvable: bool,
    has_zp_sq: bool,
    all_sylow_abelian: bool,
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn lcm(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        0
    } else {
        (a / gcd(a, b)) * b
    }
}

fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

/// Returns `Some(p)` if `m == p^k` with `k >= 1` for a prime `p`, or `None` otherwise.
/// Note: for `m == 1`, returns `None` (handled separately as a `p`-element for every prime `p`).
fn prime_power_base(m: usize) -> Option<usize> {
    if m <= 1 {
        return None;
    }
    let mut p = 2;
    while p * p <= m {
        if m % p == 0 {
            let mut cur = m;
            while cur % p == 0 {
                cur /= p;
            }
            return if cur == 1 { Some(p) } else { None };
        }
        p += 1;
    }
    Some(m)
}

impl FiniteGroup {
    /// Generates a permutation group on `0..deg` from permutation generators.
    fn from_perms(name: &str, deg: usize, gens: &[Vec<usize>]) -> Self {
        let id: Vec<usize> = (0..deg).collect();
        let mut elems = vec![id.clone()];
        let mut index_of = HashMap::new();
        index_of.insert(id, 0usize);
        let mut head = 0;
        while head < elems.len() {
            let cur = elems[head].clone();
            head += 1;
            for g in gens {
                assert_eq!(g.len(), deg, "generator degree mismatch");
                let mut nxt = vec![0; deg];
                for i in 0..deg {
                    nxt[i] = g[cur[i]];
                }
                if !index_of.contains_key(&nxt) {
                    let idx = elems.len();
                    index_of.insert(nxt.clone(), idx);
                    elems.push(nxt);
                }
            }
        }
        let n = elems.len();
        let mut mul = vec![vec![0; n]; n];
        let mut inv = vec![0; n];
        let mut ord = vec![1; n];
        for i in 0..n {
            for j in 0..n {
                let mut prod = vec![0; deg];
                for k in 0..deg {
                    prod[k] = elems[j][elems[i][k]];
                }
                let idx = index_of[&prod];
                mul[i][j] = idx;
                if idx == 0 {
                    inv[i] = j;
                }
            }
        }
        for i in 0..n {
            let mut cur = i;
            let mut o = 1;
            while cur != 0 {
                cur = mul[cur][i];
                o += 1;
            }
            ord[i] = o;
        }
        FiniteGroup {
            name: name.to_string(),
            n,
            mul,
            inv,
            ord,
        }
    }

    /// Direct product of two finite groups.
    fn direct_product(name: &str, g1: &FiniteGroup, g2: &FiniteGroup) -> Self {
        let n = g1.n * g2.n;
        let mut mul = vec![vec![0; n]; n];
        let mut inv = vec![0; n];
        let mut ord = vec![1; n];
        for a1 in 0..g1.n {
            for a2 in 0..g2.n {
                let a = a1 * g2.n + a2;
                inv[a] = g1.inv[a1] * g2.n + g2.inv[a2];
                for b1 in 0..g1.n {
                    for b2 in 0..g2.n {
                        let b = b1 * g2.n + b2;
                        mul[a][b] = g1.mul[a1][b1] * g2.n + g2.mul[a2][b2];
                    }
                }
            }
        }
        for i in 0..n {
            let mut cur = i;
            let mut o = 1;
            while cur != 0 {
                cur = mul[cur][i];
                o += 1;
            }
            ord[i] = o;
        }
        FiniteGroup {
            name: name.to_string(),
            n,
            mul,
            inv,
            ord,
        }
    }

    #[inline]
    fn conj(&self, g: usize, x: usize) -> usize {
        // g * x * g^{-1}
        self.mul[self.mul[g][x]][self.inv[g]]
    }

    #[inline]
    fn commutator(&self, x: usize, y: usize) -> usize {
        // x * y * x^{-1} * y^{-1}
        self.mul[self.mul[x][y]][self.mul[self.inv[x]][self.inv[y]]]
    }

    #[inline]
    fn commutes(&self, x: usize, y: usize) -> bool {
        self.mul[x][y] == self.mul[y][x]
    }

    fn pow(&self, x: usize, mut e: usize) -> usize {
        let mut res = 0usize;
        let mut base = x;
        while e > 0 {
            if e & 1 == 1 {
                res = self.mul[res][base];
            }
            base = self.mul[base][base];
            e >>= 1;
        }
        res
    }

    fn conjugacy_classes(&self) -> Vec<Vec<usize>> {
        let mut seen = vec![false; self.n];
        let mut classes = Vec::new();
        for x in 0..self.n {
            if seen[x] {
                continue;
            }
            let mut set = HashSet::new();
            for g in 0..self.n {
                set.insert(self.conj(g, x));
            }
            let mut cls: Vec<usize> = set.into_iter().collect();
            cls.sort_unstable();
            for &y in &cls {
                seen[y] = true;
            }
            classes.push(cls);
        }
        classes
    }

    fn closure_slice(&self, gens: &[usize]) -> Vec<usize> {
        let mut vis = vec![false; self.n];
        let mut q = vec![0usize];
        vis[0] = true;
        let mut step_gens = Vec::with_capacity(2 * gens.len());
        for &g in gens {
            if !vis[g] {
                vis[g] = true;
                q.push(g);
            }
            step_gens.push(g);
            step_gens.push(self.inv[g]);
        }
        let mut head = 0;
        while head < q.len() {
            let u = q[head];
            head += 1;
            for &w in &step_gens {
                let p = self.mul[u][w];
                if !vis[p] {
                    vis[p] = true;
                    q.push(p);
                }
            }
        }
        q.sort_unstable();
        q
    }

    fn closure2(&self, a: usize, b: usize) -> Vec<usize> {
        let mut vis = vec![false; self.n];
        let mut q = vec![0usize];
        vis[0] = true;
        for &g in &[a, b] {
            if !vis[g] {
                vis[g] = true;
                q.push(g);
            }
        }
        let mut head = 0;
        while head < q.len() {
            let u = q[head];
            head += 1;
            for &w in &[a, b, self.inv[a], self.inv[b]] {
                let p = self.mul[u][w];
                if !vis[p] {
                    vis[p] = true;
                    q.push(p);
                }
            }
        }
        q.sort_unstable();
        q
    }

    fn is_cyclic_subgroup(&self, sub: &[usize]) -> bool {
        let m = sub.len();
        sub.iter().any(|&x| self.ord[x] == m)
    }

    fn is_abelian_subgroup(&self, sub: &[usize]) -> bool {
        for &x in sub {
            for &y in sub {
                if !self.commutes(x, y) {
                    return false;
                }
            }
        }
        true
    }

    /// A finite group H is nilpotent iff every pair of elements of coprime orders commute
    /// (equivalently H is the direct product of its Sylow subgroups).
    fn is_nilpotent_subgroup(&self, sub: &[usize]) -> bool {
        for &x in sub {
            for &y in sub {
                if gcd(self.ord[x], self.ord[y]) == 1 && !self.commutes(x, y) {
                    return false;
                }
            }
        }
        // Double-check via upper central series of `sub`!
        let mut z = vec![false; self.n];
        z[0] = true;
        loop {
            let mut added = false;
            for &x in sub {
                if z[x] {
                    continue;
                }
                let ok = sub.iter().all(|&g| z[self.commutator(x, g)]);
                if ok {
                    z[x] = true;
                    added = true;
                }
            }
            if !added {
                break;
            }
        }
        let ucs_nil = sub.iter().all(|&x| z[x]);
        assert!(ucs_nil, "coprime-commutation vs upper-central-series mismatch");
        true
    }

    /// Tests solvability of a subgroup `sub` by computing its derived series until stabilization.
    fn is_solvable_subgroup(&self, sub: &[usize]) -> bool {
        let mut cur: Vec<usize> = sub.to_vec();
        while cur.len() > 1 {
            let mut comms = Vec::new();
            for &x in &cur {
                for &y in &cur {
                    let c = self.commutator(x, y);
                    if c != 0 {
                        comms.push(c);
                    }
                }
            }
            if comms.is_empty() {
                return true;
            }
            let nxt = self.closure_slice(&comms);
            if nxt.len() == cur.len() {
                return false;
            }
            cur = nxt;
        }
        true
    }

    /// The cyclicizer `Cyc(G) = {g in G : <g, h> is cyclic for all h in G}`.
    fn cyclicizer(&self) -> Vec<usize> {
        (0..self.n)
            .filter(|&g| (0..self.n).all(|h| self.is_cyclic_subgroup(&self.closure2(g, h))))
            .collect()
    }

    fn center(&self) -> Vec<usize> {
        (0..self.n)
            .filter(|&z| (0..self.n).all(|g| self.commutes(z, g)))
            .collect()
    }

    fn hypercentre(&self) -> Vec<usize> {
        let mut z = vec![false; self.n];
        z[0] = true;
        loop {
            let mut added = false;
            for x in 0..self.n {
                if z[x] {
                    continue;
                }
                let ok = (0..self.n).all(|g| z[self.commutator(x, g)]);
                if ok {
                    z[x] = true;
                    added = true;
                }
            }
            if !added {
                break;
            }
        }
        (0..self.n).filter(|&x| z[x]).collect()
    }

    fn baer_nil_radical(&self) -> Vec<usize> {
        (0..self.n)
            .filter(|&g| (0..self.n).all(|h| self.is_nilpotent_subgroup(&self.closure2(g, h))))
            .collect()
    }

    /// Checks whether `G` contains a subgroup isomorphic to `Z_p x Z_p` for some prime `p`.
    fn has_elementary_abelian_p_sq(&self) -> bool {
        for x in 1..self.n {
            let p = self.ord[x];
            if !is_prime(p) {
                continue;
            }
            for y in (x + 1)..self.n {
                if self.ord[y] == p && self.commutes(x, y) {
                    let sub = self.closure2(x, y);
                    if sub.len() == p * p && !self.is_cyclic_subgroup(&sub) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Checks whether all Sylow subgroups of `G` are abelian.
    fn all_sylow_subgroups_abelian(&self) -> bool {
        for x in 0..self.n {
            for y in (x + 1)..self.n {
                let sub = self.closure2(x, y);
                if self.is_nilpotent_subgroup(&sub) && !self.commutes(x, y) {
                    return false;
                }
            }
        }
        true
    }

    /// Exhaustively audits all main theorems and extensions across the full 4-graph hierarchy.
    fn full_audit(&self) -> GroupSummary {
        let all_elems: Vec<usize> = (0..self.n).collect();
        let is_cyclic = self.is_cyclic_subgroup(&all_elems);
        let is_abelian = self.is_abelian_subgroup(&all_elems);
        let is_nilpotent = self.is_nilpotent_subgroup(&all_elems);
        let is_solvable = self.is_solvable_subgroup(&all_elems);

        let classes = self.conjugacy_classes();
        let k = classes.len();
        let cyc_vec = self.cyclicizer();
        let cyc_set: HashSet<usize> = cyc_vec.iter().copied().collect();
        let center_set: HashSet<usize> = self.center().into_iter().collect();

        // Extension 1 check: Cyc(G) is always a central subgroup of G!
        assert!(cyc_set.contains(&0), "1 must lie in Cyc(G) on {}", self.name);
        for &a in &cyc_vec {
            assert!(
                center_set.contains(&a),
                "Cyc(G) <= Z(G) failed on {}",
                self.name
            );
            assert!(
                cyc_set.contains(&self.inv[a]),
                "Cyc(G) inverse closure failed on {}",
                self.name
            );
            for &b in &cyc_vec {
                assert!(
                    cyc_set.contains(&self.mul[a][b]),
                    "Cyc(G) multiplication closure failed on {}",
                    self.name
                );
            }
        }

        let hyper_vec = self.hypercentre();
        let baer_vec = self.baer_nil_radical();
        assert_eq!(
            hyper_vec, baer_vec,
            "Baer's theorem Z_inf(G) == Nil(G) failed on {}",
            self.name
        );
        let hyper_set: HashSet<usize> = hyper_vec.iter().copied().collect();

        let mut adj_cy = vec![vec![false; k]; k];
        let mut adj_cc = vec![vec![false; k]; k];
        let mut adj_nc = vec![vec![false; k]; k];
        let mut adj_sc = vec![vec![false; k]; k];
        let mut edges_cycc = 0usize;
        let mut edges_ccc = 0usize;
        let mut edges_ncc = 0usize;
        let mut edges_scc = 0usize;

        for i in 0..k {
            let x = classes[i][0];
            for j in (i + 1)..k {
                let mut cy = false;
                let mut cc = false;
                let mut nc = false;
                let mut sc = false;
                for &y in &classes[j] {
                    let sub = self.closure2(x, y);
                    let ab_sub = self.is_abelian_subgroup(&sub);
                    assert_eq!(
                        self.commutes(x, y),
                        ab_sub,
                        "<x, y> abelian iff Commute x y failed"
                    );
                    if self.is_cyclic_subgroup(&sub) {
                        cy = true;
                        cc = true;
                        nc = true;
                        sc = true;
                        break;
                    }
                    if ab_sub {
                        cc = true;
                        nc = true;
                        sc = true;
                    } else if self.is_nilpotent_subgroup(&sub) {
                        nc = true;
                        sc = true;
                    } else if self.is_solvable_subgroup(&sub) {
                        sc = true;
                    }
                }
                adj_cy[i][j] = cy;
                adj_cy[j][i] = cy;
                adj_cc[i][j] = cc;
                adj_cc[j][i] = cc;
                adj_nc[i][j] = nc;
                adj_nc[j][i] = nc;
                adj_sc[i][j] = sc;
                adj_sc[j][i] = sc;
                if cy {
                    edges_cycc += 1;
                }
                if cc {
                    edges_ccc += 1;
                }
                if nc {
                    edges_ncc += 1;
                }
                if sc {
                    edges_scc += 1;
                }
            }
        }

        let is_dom = |adj: &[Vec<bool>], i: usize| -> bool {
            (0..k).all(|j| i == j || adj[i][j])
        };

        let mut dv_cycc = 0usize;
        let mut dv_ccc = 0usize;
        let mut dv_ncc = 0usize;
        let mut dv_scc = 0usize;
        let mut class_of = vec![0usize; self.n];
        for (idx, cls) in classes.iter().enumerate() {
            for &x in cls {
                class_of[x] = idx;
            }
        }

        let sylow_abelian = self.all_sylow_subgroups_abelian();

        for i in 0..k {
            let g = classes[i][0];
            let d_cy = is_dom(&adj_cy, i);
            let d_cc = is_dom(&adj_cc, i);
            let d_nc = is_dom(&adj_nc, i);
            let d_sc = is_dom(&adj_sc, i);

            if d_cy {
                dv_cycc += 1;
            }
            if d_cc {
                dv_ccc += 1;
            }
            if d_nc {
                dv_ncc += 1;
            }
            if d_sc {
                dv_scc += 1;
            }

            // Hierarchy monotonicity: DV(CyCC) <= DV(CCC) <= DV(NCC) <= DV(SCC)
            if d_cy {
                assert!(d_cc);
            }
            if d_cc {
                assert!(d_nc);
            }
            if d_nc {
                assert!(d_sc);
            }

            // Extension 1: DV(CyCC(G)) == Cl(Cyc(G))
            assert_eq!(
                d_cy,
                cyc_set.contains(&g),
                "DV(CyCC(G)) == Cl(Cyc(G)) failed on {}",
                self.name
            );

            // Proposition 2.6: DV(CCC(G)) == Cl(Z(G))
            assert_eq!(
                d_cc,
                center_set.contains(&g),
                "Proposition 2.6 failed on {}",
                self.name
            );

            // Cl(Z_inf(G)) <= DV(NCC(G))
            if hyper_set.contains(&g) {
                assert!(d_nc, "Hypercentre inclusion failed on {}", self.name);
            }

            // Theorem 1A: Sylow-in-Centralizer Characterization for every prime-power element g
            if g == 0 {
                assert!(d_nc);
            } else if let Some(p) = prime_power_base(self.ord[g]) {
                let meets_all_p_prime = (0..self.n)
                    .filter(|&u| gcd(p, self.ord[u]) == 1)
                    .all(|u| classes[class_of[u]].iter().any(|&u_conj| self.commutes(g, u_conj)));
                assert_eq!(
                    d_nc, meets_all_p_prime,
                    "Theorem 1A (Sylow-in-Centralizer) failed on {} for element order {}",
                    self.name, self.ord[g]
                );
            }

            // Theorem 1B(i): Power closure of DV(NCC(G))
            if d_nc {
                for m in 1..=self.ord[g] {
                    let gm = self.pow(g, m);
                    assert!(
                        is_dom(&adj_nc, class_of[gm]),
                        "Theorem 1B(i) power closure failed on {}",
                        self.name
                    );
                }
            }

            // Theorem 1B(iii): When CCC(G) == NCC(G) (in particular when all Sylow subgroups
            // are abelian), DV(NCC(G)) == Cl(Z(G)).
            if edges_ccc == edges_ncc || sylow_abelian {
                assert_eq!(
                    d_nc,
                    center_set.contains(&g),
                    "Theorem 1B(ii)-(iii) Abelian-Sylow obstruction failed on {}",
                    self.name
                );
            }
        }

        assert_eq!(dv_cycc, cyc_vec.len());
        assert_eq!(dv_ccc, center_set.len());

        // Completeness characterizations across CyCC, CCC, NCC, and SCC:
        let complete_edges = k * (k - 1) / 2;
        assert_eq!(
            edges_cycc == complete_edges,
            is_cyclic,
            "CyCC completeness iff cyclic failed on {}",
            self.name
        );
        assert_eq!(
            edges_ccc == complete_edges,
            is_abelian,
            "CCC completeness iff abelian failed on {}",
            self.name
        );
        assert_eq!(
            edges_scc == complete_edges,
            is_solvable,
            "SCC completeness iff solvable failed on {}",
            self.name
        );
        if is_solvable {
            assert_eq!(
                edges_ncc == complete_edges,
                is_nilpotent,
                "Extension 3 solvable NCC completeness iff nilpotent failed on {}",
                self.name
            );
            assert_eq!(
                edges_ncc == edges_scc,
                is_nilpotent,
                "Extension 3 solvable NCC == SCC iff nilpotent failed on {}",
                self.name
            );
        }

        // Element-level Cameron (2022) sanity checks:
        let has_zp_sq = self.has_elementary_abelian_p_sq();
        let mut elem_cy_eq_comm = true;
        'outer_cy: for x in 0..self.n {
            for y in (x + 1)..self.n {
                if self.commutes(x, y) && !self.is_cyclic_subgroup(&self.closure2(x, y)) {
                    elem_cy_eq_comm = false;
                    break 'outer_cy;
                }
            }
        }
        assert_eq!(
            elem_cy_eq_comm, !has_zp_sq,
            "Cameron element Cy=Comm characterization mismatch on {}",
            self.name
        );

        GroupSummary {
            name: self.name.clone(),
            order: self.n,
            num_classes: k,
            cyclicizer_size: cyc_vec.len(),
            center_size: center_set.len(),
            hypercentre_size: hyper_set.len(),
            baer_nil_size: baer_vec.len(),
            dv_cycc,
            dv_ccc,
            dv_ncc,
            dv_scc,
            edges_cycc,
            edges_ccc,
            edges_ncc,
            edges_scc,
            is_cyclic,
            is_abelian,
            is_nilpotent,
            is_solvable,
            has_zp_sq,
            all_sylow_abelian: sylow_abelian,
        }
    }
}

/// Builds the affine semidirect product `F_3^2 \rtimes H` on 9 points `3*x + y`
/// from `2x2` matrices over `F_3`.
fn build_affine_f3(name: &str, mats: &[[[usize; 2]; 2]]) -> FiniteGroup {
    let mut gens = Vec::new();
    for &(dx, dy) in &[(1usize, 0usize), (0, 1)] {
        let mut p = vec![0; 9];
        for x in 0..3 {
            for y in 0..3 {
                p[3 * x + y] = 3 * ((x + dx) % 3) + ((y + dy) % 3);
            }
        }
        gens.push(p);
    }
    for m in mats {
        let mut p = vec![0; 9];
        for x in 0..3 {
            for y in 0..3 {
                let nx = (m[0][0] * x + m[0][1] * y) % 3;
                let ny = (m[1][0] * x + m[1][1] * y) % 3;
                p[3 * x + y] = 3 * nx + ny;
            }
        }
        gens.push(p);
    }
    FiniteGroup::from_perms(name, 9, &gens)
}

/// Builds a linear group `H <= GL_2(F_3)` acting on the 9 points of `F_3^2`.
fn build_linear_f3(name: &str, mats: &[[[usize; 2]; 2]]) -> FiniteGroup {
    let mut gens = Vec::new();
    for m in mats {
        let mut p = vec![0; 9];
        for x in 0..3 {
            for y in 0..3 {
                let nx = (m[0][0] * x + m[0][1] * y) % 3;
                let ny = (m[1][0] * x + m[1][1] * y) % 3;
                p[3 * x + y] = 3 * nx + ny;
            }
        }
        gens.push(p);
    }
    FiniteGroup::from_perms(name, 9, &gens)
}

/// Builds cyclic group `Z_m`.
fn build_cyclic(name: &str, m: usize) -> FiniteGroup {
    let mut cyc: Vec<usize> = (1..m).collect();
    cyc.push(0);
    FiniteGroup::from_perms(name, m, &[cyc])
}

/// Builds dihedral group `D_{2m}` of order `2m`.
fn build_dihedral(name: &str, m: usize) -> FiniteGroup {
    let mut rot: Vec<usize> = (1..m).collect();
    rot.push(0);
    let mut refl = vec![0; m];
    for i in 0..m {
        refl[i] = (m - i) % m;
    }
    FiniteGroup::from_perms(name, m, &[rot, refl])
}

/// Builds generalized quaternion group `Q_{4m}` of order `4m` via regular action on `4m` points.
fn build_quaternion(name: &str, m: usize) -> FiniteGroup {
    let two_m = 2 * m;
    let four_m = 4 * m;
    let mut gen_a = vec![0; four_m];
    let mut gen_b = vec![0; four_m];
    for k in 0..two_m {
        gen_a[k] = (k + 1) % two_m;
        gen_a[two_m + k] = two_m + ((k + two_m - 1) % two_m);
        gen_b[k] = two_m + k;
        gen_b[two_m + k] = (k + m) % two_m;
    }
    FiniteGroup::from_perms(name, four_m, &[gen_a, gen_b])
}

/// Prints the detailed 9-class structure of `G_144 = F_3^2 \rtimes SD_{16}` and verifies
/// every claim of Main Theorem 2.
fn verify_g144_detailed() {
    type Elem = (usize, usize, [[usize; 2]; 2]); // (v0, v1, M)
    let id_mat = [[1usize, 0], [0, 1]];
    let mat_a = [[1usize, 1], [2, 1]]; // order 8 in GL_2(F_3), det = 1 - 2 = 2
    let mat_s = [[1usize, 0], [0, 2]]; // reflection of order 2, det = 2

    let mat_mul = |x: [[usize; 2]; 2], y: [[usize; 2]; 2]| -> [[usize; 2]; 2] {
        [
            [
                (x[0][0] * y[0][0] + x[0][1] * y[1][0]) % 3,
                (x[0][0] * y[0][1] + x[0][1] * y[1][1]) % 3,
            ],
            [
                (x[1][0] * y[0][0] + x[1][1] * y[1][0]) % 3,
                (x[1][0] * y[0][1] + x[1][1] * y[1][1]) % 3,
            ],
        ]
    };
    let mat_vec = |m: [[usize; 2]; 2], v: (usize, usize)| -> (usize, usize) {
        (
            (m[0][0] * v.0 + m[0][1] * v.1) % 3,
            (m[1][0] * v.0 + m[1][1] * v.1) % 3,
        )
    };

    // Generate SD_16 <= GL_2(F_3)
    let mut sd16 = vec![id_mat];
    let mut q = 0;
    while q < sd16.len() {
        let cur = sd16[q];
        q += 1;
        for g in [mat_a, mat_s] {
            let nxt = mat_mul(cur, g);
            if !sd16.contains(&nxt) {
                sd16.push(nxt);
            }
        }
    }
    assert_eq!(sd16.len(), 16, "SD_16 must have order 16");

    // Verify SD_16 relations: A^8 = I, s^2 = I, s A s^{-1} = A^3
    let a2 = mat_mul(mat_a, mat_a);
    let a3 = mat_mul(a2, mat_a);
    let a4 = mat_mul(a2, a2);
    let a8 = mat_mul(a4, a4);
    assert_eq!(a4, [[2, 0], [0, 2]]);
    assert_eq!(a8, id_mat);
    assert_eq!(mat_mul(mat_s, mat_s), id_mat);
    assert_eq!(mat_mul(mat_mul(mat_s, mat_a), mat_s), a3);

    // Check fixed-point subspaces ker(M - I) across all M in SD_16
    let mut reflections = 0usize;
    for &m in &sd16 {
        if m == id_mat {
            continue;
        }
        let mut fixed_nonzero = 0usize;
        for x in 0..3 {
            for y in 0..3 {
                if (x, y) != (0, 0) && mat_vec(m, (x, y)) == (x, y) {
                    fixed_nonzero += 1;
                }
            }
        }
        let tr = (m[0][0] + m[1][1]) % 3;
        let det = (m[0][0] * m[1][1] + 3 - (m[0][1] * m[1][0]) % 3) % 3;
        if fixed_nonzero > 0 {
            reflections += 1;
            assert_eq!(fixed_nonzero, 2);
            assert_eq!(det, 2, "every M != I in SD_16 fixing a nonzero vector is a reflection");
            assert_eq!(tr, 0, "every reflection in GL_2(F_3) has trace 0 and order 2");
            assert_eq!(mat_mul(m, m), id_mat);
        }
    }
    assert_eq!(reflections, 4, "SD_16 contains exactly 4 reflections");

    // Enumerate all 144 elements of G_144 = F_3^2 \rtimes SD_16 with (0,0,I) at index 0
    let mut elems: Vec<Elem> = Vec::with_capacity(144);
    elems.push((0, 0, id_mat));
    for v0 in 0..3 {
        for v1 in 0..3 {
            for &m in &sd16 {
                if (v0, v1, m) != (0, 0, id_mat) {
                    elems.push((v0, v1, m));
                }
            }
        }
    }
    assert_eq!(elems.len(), 144);

    let g144 = build_affine_f3("F_3^2 x| SD_16", &[mat_a, mat_s]);
    let summary = g144.full_audit();
    assert_eq!(summary.order, 144);
    assert_eq!(summary.num_classes, 9);
    assert_eq!(summary.cyclicizer_size, 1);
    assert_eq!(summary.center_size, 1);
    assert_eq!(summary.hypercentre_size, 1);
    assert_eq!(summary.baer_nil_size, 1);
    assert_eq!(summary.dv_cycc, 1);
    assert_eq!(summary.dv_ccc, 1);
    assert_eq!(summary.dv_ncc, 2);
    assert_eq!(summary.dv_scc, 9);
    assert!(summary.is_solvable);
    assert!(!summary.is_nilpotent);

    let mul_elem = |a: Elem, b: Elem| -> Elem {
        let mv = mat_vec(a.2, (b.0, b.1));
        ((a.0 + mv.0) % 3, (a.1 + mv.1) % 3, mat_mul(a.2, b.2))
    };
    let mut idx_map = HashMap::new();
    for (i, &e) in elems.iter().enumerate() {
        idx_map.insert(e, i);
    }
    let mut inv_idx = vec![0usize; 144];
    for i in 0..144 {
        for j in 0..144 {
            if mul_elem(elems[i], elems[j]) == (0, 0, id_mat) {
                inv_idx[i] = j;
            }
        }
    }
    let mut ord_idx = vec![1usize; 144];
    for i in 0..144 {
        let mut cur = elems[i];
        let mut o = 1;
        while cur != (0, 0, id_mat) {
            cur = mul_elem(cur, elems[i]);
            o += 1;
        }
        ord_idx[i] = o;
    }

    let mut seen = vec![false; 144];
    let mut classes = Vec::new();
    for i in 0..144 {
        if seen[i] {
            continue;
        }
        let mut cls = HashSet::new();
        for g in 0..144 {
            let c = mul_elem(mul_elem(elems[g], elems[i]), elems[inv_idx[g]]);
            cls.insert(idx_map[&c]);
        }
        let mut v: Vec<usize> = cls.into_iter().collect();
        v.sort_unstable();
        for &x in &v {
            seen[x] = true;
        }
        classes.push(v);
    }
    assert_eq!(classes.len(), 9);

    println!("=== Detailed 9-Class Table for G_144 = F_3^2 \\rtimes SD_16 ===");
    for (ci, cls) in classes.iter().enumerate() {
        let rep = elems[cls[0]];
        let ord = ord_idx[cls[0]];
        let mut deg_ncc = 0usize;
        let mut deg_ccc = 0usize;
        for (cj, cls_j) in classes.iter().enumerate() {
            if ci == cj {
                continue;
            }
            let mut has_cc = false;
            let mut has_nc = false;
            for &y_idx in cls_j {
                let mut sub_vis = vec![false; 144];
                let mut q = vec![0usize];
                sub_vis[0] = true;
                for &st in &[cls[0], y_idx] {
                    if !sub_vis[st] {
                        sub_vis[st] = true;
                        q.push(st);
                    }
                }
                let mut h = 0;
                while h < q.len() {
                    let u = q[h];
                    h += 1;
                    for &w in &[cls[0], y_idx, inv_idx[cls[0]], inv_idx[y_idx]] {
                        let p = idx_map[&mul_elem(elems[u], elems[w])];
                        if !sub_vis[p] {
                            sub_vis[p] = true;
                            q.push(p);
                        }
                    }
                }
                if mul_elem(rep, elems[y_idx]) == mul_elem(elems[y_idx], rep) {
                    has_cc = true;
                    has_nc = true;
                    break;
                }
                let nil = q.iter().all(|&x1| {
                    q.iter().all(|&x2| {
                        gcd(ord_idx[x1], ord_idx[x2]) != 1
                            || mul_elem(elems[x1], elems[x2]) == mul_elem(elems[x2], elems[x1])
                    })
                });
                if nil {
                    has_nc = true;
                }
            }
            if has_cc {
                deg_ccc += 1;
            }
            if has_nc {
                deg_ncc += 1;
            }
        }
        println!(
            "  Class {:2}: size={:2}, ord={:2}, deg_CCC={:2}, deg_NCC={:2}, dom_NCC={:5}, rep=(({},{}), [[{},{}],[{},{}]])",
            ci + 1,
            cls.len(),
            ord,
            deg_ccc,
            deg_ncc,
            deg_ncc == 8,
            rep.0,
            rep.1,
            rep.2[0][0],
            rep.2[0][1],
            rep.2[1][0],
            rep.2[1][1]
        );
    }
}

/// Directly verifies Extension 2 on `G_144 x G_144` (order 20,736, 81 conjugacy classes) without
/// allocating a 20,736 x 20,736 matrix: computes centre, hypercentre, and the exact 81 x 81
/// adjacency matrix of `NCC(G_144 x G_144)` directly from 2-generator subgroup closures!
fn verify_g144_square_direct_product(g144: &FiniteGroup) {
    let n = g144.n;
    assert_eq!(n, 144);
    let total = n * n;
    assert_eq!(total, 20_736);

    let mul2 = |a: usize, b: usize| -> usize {
        let (a1, a2) = (a / n, a % n);
        let (b1, b2) = (b / n, b % n);
        g144.mul[a1][b1] * n + g144.mul[a2][b2]
    };
    let inv2 = |a: usize| -> usize { g144.inv[a / n] * n + g144.inv[a % n] };
    let ord2 = |a: usize| -> usize { lcm(g144.ord[a / n], g144.ord[a % n]) };

    // 1. Direct centre check across all 20,736 elements (testing against generators of G_144 x G_144)
    let mut center_count = 0usize;
    for a in 0..total {
        let is_central = (0..n).all(|g| {
            let g_left = g * n;
            let g_right = g;
            mul2(a, g_left) == mul2(g_left, a) && mul2(a, g_right) == mul2(g_right, a)
        });
        if is_central {
            assert_eq!(a, 0, "Non-identity central element in G_144^2");
            center_count += 1;
        }
    }
    assert_eq!(center_count, 1);

    // Since Z(G_144^2) = {1}, the upper central series stabilizes at Z_0 = Z_1 = {1}, so |Z_inf| = 1.
    // Also verify directly on the 81 conjugacy classes of G_144^2:
    let classes1 = g144.conjugacy_classes();
    let k1 = classes1.len();
    assert_eq!(k1, 9);

    let mut classes2: Vec<Vec<usize>> = Vec::with_capacity(k1 * k1);
    for c1 in &classes1 {
        for c2 in &classes1 {
            let mut prod_cls = Vec::with_capacity(c1.len() * c2.len());
            for &x1 in c1 {
                for &x2 in c2 {
                    prod_cls.push(x1 * n + x2);
                }
            }
            classes2.push(prod_cls);
        }
    }
    let k2 = classes2.len();
    assert_eq!(k2, 81);
    let sum_sizes: usize = classes2.iter().map(|c| c.len()).sum();
    assert_eq!(sum_sizes, 20_736);

    // Identify single-factor dominant classes in G_144 (should be exactly 2)
    let mut dom1 = vec![false; k1];
    for i in 0..k1 {
        let x = classes1[i][0];
        dom1[i] = (0..k1).all(|j| {
            i == j
                || classes1[j]
                    .iter()
                    .any(|&y| g144.is_nilpotent_subgroup(&g144.closure2(x, y)))
        });
    }
    assert_eq!(dom1.iter().filter(|&&b| b).count(), 2);

    // Compute NCC(G_144 x G_144) directly by subgroup closures on 0..20,736!
    let mut vis = vec![0u32; total];
    let mut stamp = 1u32;
    let is_nilpotent_pair_closure =
        |a: usize, b: usize, vis: &mut Vec<u32>, stamp: &mut u32| -> bool {
            let oa = ord2(a);
            let ob = ord2(b);
            let ab_comm = mul2(a, b) == mul2(b, a);
            if ab_comm {
                return true;
            }
            if gcd(oa, ob) == 1 {
                return false;
            }
            *stamp += 1;
            let st = *stamp;
            let mut q = vec![0usize];
            vis[0] = st;
            for &g in &[a, b] {
                if vis[g] != st {
                    vis[g] = st;
                    q.push(g);
                }
            }
            let steps = [a, b, inv2(a), inv2(b)];
            let mut head = 0;
            while head < q.len() {
                let u = q[head];
                let ou = ord2(u);
                // Early coprime non-commutation exit against already-collected subgroup elements
                for &v in &q[..head] {
                    if gcd(ou, ord2(v)) == 1 && mul2(u, v) != mul2(v, u) {
                        return false;
                    }
                }
                head += 1;
                for &w in &steps {
                    let p = mul2(u, w);
                    if vis[p] != st {
                        vis[p] = st;
                        q.push(p);
                    }
                }
            }
            true
        };

    let mut adj2 = vec![vec![false; k2]; k2];
    let mut edges_ncc2 = 0usize;
    for i in 0..k2 {
        let x = classes2[i][0];
        for j in (i + 1)..k2 {
            let mut adj = false;
            for &y in &classes2[j] {
                if is_nilpotent_pair_closure(x, y, &mut vis, &mut stamp) {
                    adj = true;
                    break;
                }
            }
            adj2[i][j] = adj;
            adj2[j][i] = adj;
            if adj {
                edges_ncc2 += 1;
            }
        }
    }

    let mut dv_ncc2 = 0usize;
    for idx in 0..k2 {
        let (i1, i2) = (idx / k1, idx % k1);
        let is_dom2 = (0..k2).all(|j| idx == j || adj2[idx][j]);
        assert_eq!(
            is_dom2,
            dom1[i1] && dom1[i2],
            "Extension 2 direct-product DV factorization failed at ({}, {})",
            i1,
            i2
        );
        if is_dom2 {
            dv_ncc2 += 1;
        }
    }
    assert_eq!(dv_ncc2, 4, "G_144 x G_144 must have |DV(NCC)| = 2^2 = 4");

    println!(
        "\n=== Direct-Product Verification: G_144 x G_144 (|G| = {}, k = {}, |Z_inf| = 1) ===",
        total, k2
    );
    println!(
        "  Verified exhaustively: |DV(NCC(G_144^2))| = {} (= 2^2), |E(NCC(G_144^2))| = {}",
        dv_ncc2, edges_ncc2
    );
}

fn main() {
    println!("==================================================================================");
    println!(" Verification Suite: Full 4-Graph Conjugacy Class Hierarchy & Dominance Theory");
    println!("==================================================================================\n");

    // 1. Groups of order < 12 containing Z_p x Z_p (Hierarchy Separation 1 minimality)
    let z2 = build_cyclic("Z_2", 2);
    let z3 = build_cyclic("Z_3", 3);
    let z4 = build_cyclic("Z_4", 4);
    let v4 = FiniteGroup::direct_product("V_4 = Z_2 x Z_2", &z2, &z2);
    let z2_3 = FiniteGroup::direct_product("Z_2^3", &v4, &z2);
    let z4_z2 = FiniteGroup::direct_product("Z_4 x Z_2", &z4, &z2);
    let d8 = build_dihedral("D_8", 4);
    let q8 = build_quaternion("Q_8", 2);
    let z3_2 = FiniteGroup::direct_product("Z_3 x Z_3", &z3, &z3);

    // Order 12 groups
    let a4 = FiniteGroup::from_perms("A_4", 4, &[vec![1, 2, 0, 3], vec![1, 0, 3, 2]]);
    let d12 = build_dihedral("D_12", 6);
    let t12 = {
        let mut gen_a = vec![0; 12];
        let mut gen_b = vec![0; 12];
        for j in 0..4 {
            for i in 0..3 {
                gen_a[3 * j + i] = 3 * j + ((i + 1) % 3);
                gen_b[3 * j + i] = 3 * ((j + 1) % 4) + ((2 * i) % 3);
            }
        }
        FiniteGroup::from_perms("T_12", 12, &[gen_a, gen_b])
    };

    // Order 24 groups with non-abelian Sylow 2-subgroups (Hierarchy Separation 2 minimality)
    let sl23 = build_linear_f3("SL_2(F_3)", &[[[1, 1], [0, 1]], [[0, 2], [1, 0]]]);
    let s4 = FiniteGroup::from_perms("S_4", 4, &[vec![1, 2, 3, 0], vec![1, 0, 2, 3]]);
    let d24 = build_dihedral("D_24", 12);
    let q24 = build_quaternion("Q_24", 6);
    let d8_z3 = FiniteGroup::direct_product("D_8 x Z_3", &d8, &z3);
    let q8_z3 = FiniteGroup::direct_product("Q_8 x Z_3", &q8, &z3);
    let s3 = build_dihedral("S_3", 3);
    let s3_z4 = FiniteGroup::direct_product("S_3 x Z_4", &s3, &z4);

    // Higher-order benchmark groups
    let gl23 = build_linear_f3(
        "GL_2(F_3)",
        &[[[1, 1], [2, 1]], [[1, 0], [0, 2]], [[1, 1], [0, 1]]],
    );
    let a5 = FiniteGroup::from_perms("A_5", 5, &[vec![1, 2, 3, 4, 0], vec![1, 2, 0, 3, 4]]);
    let f3_q8 = build_affine_f3("F_3^2 x| Q_8", &[[[0, 2], [1, 0]], [[1, 1], [1, 2]]]);
    let f3_d8 = build_affine_f3("F_3^2 x| D_8", &[[[0, 2], [1, 0]], [[1, 0], [0, 2]]]);
    let f3_z8 = build_affine_f3("F_3^2 x| Z_8", &[[[1, 1], [2, 1]]]);
    let f3_sd16 = build_affine_f3("F_3^2 x| SD_16", &[[[1, 1], [2, 1]], [[1, 0], [0, 2]]]);
    let psl27 = FiniteGroup::from_perms(
        "PSL_2(F_7)",
        8,
        &[vec![1, 2, 3, 4, 5, 6, 0, 7], vec![7, 6, 3, 2, 5, 4, 1, 0]],
    );

    let all_groups = vec![
        v4, z2_3, z4_z2, d8, q8, z3_2, a4, d12, t12, sl23, s4, d24, q24, d8_z3, q8_z3, s3_z4,
        gl23, a5, f3_q8, f3_d8, f3_z8, f3_sd16, psl27,
    ];

    println!(
        "{:<16} | {:>3} | {:>2} | {:>3} | {:>3} | {:>4} | {:>16} | {:>19} | {:>4} | {:>5}",
        "Group", "|G|", "k", "Cyc", "|Z|", "Zinf", "DV(Cy,CC,NC,SC)", "E(CyCC,CCC,NCC,SCC)", "Zp2?", "AbSyl"
    );
    println!("{}", "-".repeat(112));

    for grp in &all_groups {
        let s = grp.full_audit();
        println!(
            "{:<16} | {:>3} | {:>2} | {:>3} | {:>3} | {:>4} | ({:>2},{:>2},{:>2},{:>2})    | ({:>3},{:>3},{:>3},{:>3})   | {:>4} | {:>5}",
            s.name,
            s.order,
            s.num_classes,
            s.cyclicizer_size,
            s.center_size,
            s.hypercentre_size,
            s.dv_cycc,
            s.dv_ccc,
            s.dv_ncc,
            s.dv_scc,
            s.edges_cycc,
            s.edges_ccc,
            s.edges_ncc,
            s.edges_scc,
            if s.has_zp_sq { "yes" } else { "no" },
            if s.all_sylow_abelian { "yes" } else { "no" }
        );

        // Extension 1: Order-8 cyclicizer separation Q_8 vs D_8
        if s.name == "Q_8" {
            assert_eq!(s.dv_cycc, 2);
            assert_eq!(s.dv_ccc, 2);
            assert!(!s.is_cyclic);
            assert!(!s.is_abelian);
            assert!(s.is_nilpotent);
        }
        if s.name == "D_8" {
            assert_eq!(s.dv_cycc, 1);
            assert_eq!(s.dv_ccc, 2);
            assert!(!s.is_cyclic);
            assert!(!s.is_abelian);
            assert!(s.is_nilpotent);
        }

        // Separation 1 (Main Theorem 3a): no group of order < 12 with Z_p^2 has CyCC == CCC
        if s.order < 12 && s.has_zp_sq {
            assert_ne!(
                s.edges_cycc, s.edges_ccc,
                "Unexpected CyCC == CCC below order 12 on {}",
                s.name
            );
        }
        if s.name == "A_4" {
            assert!(s.has_zp_sq);
            assert_eq!(s.edges_cycc, 4);
            assert_eq!(s.edges_ccc, 4);
            assert_eq!(s.edges_ncc, 4);
            assert_eq!(s.edges_scc, 6);
        }

        // Separation 2 (Main Theorem 3b): SL_2(F_3) has non-abelian Sylow 2-subgroup yet CyCC == CCC == NCC < SCC
        if s.name == "SL_2(F_3)" {
            assert!(!s.all_sylow_abelian);
            assert_eq!(s.edges_cycc, 17);
            assert_eq!(s.edges_ccc, 17);
            assert_eq!(s.edges_ncc, 17);
            assert_eq!(s.edges_scc, 21);
        }

        // Extension 3: Non-solvable separation on A_5 (CyCC == CCC == NCC != SCC)
        if s.name == "A_5" {
            assert!(!s.is_solvable);
            assert_eq!(s.edges_cycc, 5);
            assert_eq!(s.edges_ccc, 5);
            assert_eq!(s.edges_ncc, 5);
            assert!(s.edges_scc > s.edges_ncc);
        }

        // Affine Minimality at order 72 vs 144 (Main Theorem 2)
        if s.name == "F_3^2 x| Q_8" || s.name == "F_3^2 x| D_8" || s.name == "F_3^2 x| Z_8" {
            assert_eq!(s.order, 72);
            assert_eq!(s.center_size, 1);
            assert_eq!(s.hypercentre_size, 1);
            assert_eq!(s.dv_ncc, 1, "Order-72 affine groups must have |DV(NCC)| = 1");
        }
    }

    println!();
    verify_g144_detailed();
    let g144_ref = build_affine_f3("F_3^2 x| SD_16", &[[[1, 1], [2, 1]], [[1, 0], [0, 2]]]);
    verify_g144_square_direct_product(&g144_ref);
    println!("\nALL ASSERTIONS PASSED SUCCESSFULLY (0 warnings, 0 failures).");
}
