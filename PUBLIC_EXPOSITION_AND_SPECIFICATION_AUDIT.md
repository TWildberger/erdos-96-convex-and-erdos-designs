# Public Exposition & Specification Audit — Erdős Problems #96 (Disproof), #903, and #603

**Authors:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID: `0009-0007-0497-5998`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`

---

## 1. Mathematical Overview

This package provides complete, `0`-placeholder, `0`-`native_decide` Lean `v4.36.0` proofs over stock Mathlib for three Erdős problems spanning discrete geometry, combinatorial design theory, and infinite set-theoretic combinatorics:

### 1.1 Erdős Problem #96: Refutation of the Linear Unit-Distance Conjecture for Convex Polygons (`Erdos96.erdos_96_disproved`)

Erdős and Moser conjectured (`erdosproblems.com/96`) that the maximum number $U_c(n)$ of unit-distance pairs determined by the vertices of a strictly convex $n$-gon in $\mathbb{R}^2$ satisfies $U_c(n) = O(n)$ as $n \to \infty$. Upstream `FormalConjectures/ErdosProblems/96.lean` encodes this conjecture as `(fun n => (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ)` under `@[category research open]`.

In September 2026, Liam Kruer, Jensen Kohlmeyer, and Liam Price (*"Unit distances in convex polygons"*) disproved both Erdős Problem #97 and Erdős Problem #96 by embedding the $d$-regular middle-levels bipartite graph onto two opposing strictly convex arcs via base-$5$/base-$25$ coordinates, independent radial perturbations, commuting unit rotations, and finite-descent $k$-core extraction. In `Erdos96Proofs.lean`, we invoke `Erdos97Proofs.exists_convex_unit_distance k` at
$$k = \max\bigl(\max(N_0, 1),\; \lceil 2 \max(C, 0) \rceil + 1\bigr)$$
for any putative asymptotic constant $C$ and threshold $N_0$. Since the resulting nonempty convex-independent finite set $A \subset \mathbb{R}^2$ satisfies $|\{q \in A : \operatorname{dist}(p, q) = 1\}| \ge k$ for every $p \in A$, one immediately obtains $|A| \ge k \ge N_0$ and, by double-counting ordered unit-distance pairs against two-element `Sym2` fibers $\{u.\mathrm{out}, u.\mathrm{out}.\mathrm{swap}\}$,
$$|A| \cdot k \le 2 \, \mathrm{unitDistNum}(A) \le 2 \, \mathrm{maxConvexUnitDistances}(|A|),$$
contradicting $\mathrm{maxConvexUnitDistances}(|A|) \le C |A|$ because $k > 2C$ and $|A| \ge 1$.

### 1.2 Erdős Problem #903: Block-Count Gap for Pairwise Balanced Designs on $p^2 + p + 1$ Points (`Erdos903.erdos_903`)

Let $n = p^2 + p + 1$ for a prime power $p$ (so $p \ge 2$), and let $H$ be a pairwise balanced design on $n$ vertices: every block $e \in H$ satisfies $|e| \ge 2$, and every $2$-element subset $\{x, y\}$ lies in a unique block $e \in H$. By the de Bruijn–Erdős theorem, $|H| \ge n$ when no block equals the entire ground set, with $|H| = n$ realized by the finite projective plane $PG(2, p)$ and $|H| = n + p = p^2 + 2p + 1$ realized by replacing one line of $PG(2, p)$ by a near-pencil ($1$ block of size $p$ and $p$ blocks of size $2$). Erdős, Fowler, Sós, and Wilson (*J. Combin. Theory Ser. A* 38 (1985), 131–142, Theorem 2) proved that the open interval $(n, n + p)$ contains no realizable block count.

In `Erdos903Proofs.lean`, we formalize a self-contained two-regime proof for every integer $p \ge 2$:
1. **Large-block regime ($\exists e_0 \in H,\; |e_0| = k \ge p + 2$):** Since $|H| > n$, neither $m = n - k = 0$ ($|H| = 1$) nor $m = 1$ (near-pencil with $|H| = n$) can occur, so $2 \le m \le p^2 - 1$. For $W = V \setminus e_0$ and $s_e = |e \cap W|$ ($e \in H \setminus \{e_0\}$), cross-pair and internal-pair counting yield $\sum s_e \ge m k$ and $\sum s_e(s_e - 1) = m(m - 1)$. Summing the integer inequality $2 t s_e - s_e(s_e - 1) \le t(t + 1)$ at $t = \lfloor m / k \rfloor + 1$ establishes $t(t + 1)(|H| - 1) \ge m(2 t k - m + 1) > t(t + 1)(p^2 + 2p - 1)$, forcing $|H| \ge p^2 + 2p + 1$.
2. **Projective-cap regime ($\forall e \in H,\; |e| \le p + 1$):** Vertex-pair partitioning forces $\deg(x) \ge p + 1$ for every vertex $x$, with equality only if all blocks through $x$ have size $p + 1$. Every block $L$ of size $p + 1$ must contain a vertex of degree $\ge p + 2$ (otherwise the $1 + (p + 1)p = n$ blocks meeting $L$ all have size $p + 1$ and exhaust all $n(n - 1)$ ordered pairs, leaving no room for $|H| > n$). Selecting a pivot vertex $x_0$ of degree $p + 1$ (if one exists) or any vertex when all degrees are $\ge p + 2$ yields $S = \{e \in H : x_0 \in e\}$ with $|S| \ge p + 1$ and $d_e = \sum_{y \in e \setminus \{x_0\}} (\deg(y) - 1)^{-1} < 1$ for all $e \in S$. Defining the incidence operator $N : \mathbb{R}^H \to \mathbb{R}^V$ and its explicit Sherman–Morrison right-inverse Gram factor
   $$B_{x, y} = \frac{\delta_{x, y}}{\deg(x) - 1} - \frac{1}{\sigma (\deg(x) - 1)(\deg(y) - 1)}, \qquad \sigma = 1 + \sum_{z \in V} \frac{1}{\deg(z) - 1},$$
   satisfies $N N^T B = I_V$, so $\dim(\ker N) = |H| - n$. Projecting basis vectors via $q^{(e)} = \delta_e - N^T B N \delta_e \in \ker N$, if $|H| - n \le p - 1$ then $\Phi : \mathbb{R}^S \to (\ker N) \times \mathbb{R}$, $u \mapsto (\sum_{e \in S} u_e q^{(e)}, \sum_{e \in S} u_e)$, maps a space of dimension $|S| \ge p + 1$ into one of dimension $\le p$, producing $u \ne 0$ with $\sum_{e \in S} u_e = 0$ and
   $$0 = \sum_{e, f \in S} u_e u_f q^{(f)}_e = \sum_{e \in S} (1 - d_e) u_e^2 + \frac{1}{\sigma} \left(\sum_{e \in S} t_e u_e\right)^2 > 0,$$
   a contradiction.

### 1.3 Erdős Problem #603: Unbounded Cardinal Chromatic Number of $|A_i \cap A_j| \ne 2$ Families (`Erdos603.erdos_603`)

Posed by Péter Komjáth (`erdosproblems.com/603`), Problem #603 asks whether there is a uniform cardinal bound $C$ such that the union of any family $(A_i)$ of countably infinite sets satisfying $|A_i \cap A_j| \ne 2$ ($i \ne j$) admits a $C$-coloring with no monochromatic $A_i$ (contrasting with Komjáth's theorem that $\aleph_0$ colors always suffice when $|A_i \cap A_j| \ne 1$). Resolved in April 2026 by Przemek Chojecki and GPT-5.4 Pro, no uniform cardinal bound exists.

In `Erdos603Proofs.lean`, for any $C : \mathrm{Cardinal}.\{0\}$, we set $\kappa = \max(C, \aleph_0)$, $X = ((2^\kappa)^+).\mathrm{out}$, $V = \{e : \mathrm{Finset}\ X \mid e.\mathrm{card} = 2\}$, and $F = \{\mathrm{cliqueEdges}(S) \mid S \subseteq X,\; \#S = \aleph_0\}$. Every $A_S \in F$ has cardinality $\binom{\aleph_0}{2} = \aleph_0$, $\bigcup F = V$, and $A_{S_1} \cap A_{S_2} = A_{S_1 \cap S_2}$ can never have cardinality $2$ because any two distinct $2$-element subsets of $S_1 \cap S_2$ span at least $3$ vertices and hence at least $\binom{3}{2} = 3$ edges. To prove every coloring $c : V \to C.\mathrm{out}$ admits a monochromatic $A_S \in F$, we formalize the Erdős–Rado stepping-up tree $(2^\kappa)^+ \to (\aleph_0)_C^2$ by constructing its index well-order directly via `WellFounded.min` on `@WellOrderingRel`.

---

## 2. Specification & Multi-Kernel Parity Audit

1. **Verbatim Upstream Definition & Signature Alignment (`Challenge.lean` & `Solution.lean`):**
   - `unitDistNum` and `unitDistNum_le_choose_two`: aligned character-for-character with `FormalConjecturesForMathlib/Geometry/Metric.lean`.
   - `scoped[EuclideanGeometry] notation "ℝ²"` and `EuclideanGeometry.ConvexIndep`: aligned character-for-character with `FormalConjecturesForMathlib/Geometry/2d.lean`.
   - `Finset.IsPairwiseBalancedDesign`: aligned character-for-character with `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`.
   - `Erdos96.{convexUnitDistanceCounts, convexUnitDistanceCounts_bddAbove, maxConvexUnitDistances}`, `Erdos903.erdos_903`, and `Erdos603.erdos_603` match `FormalConjectures/ErdosProblems/{96,903,603}.lean` character-for-character at commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`, while `Erdos96.erdos_96_disproved` states and proves the exact logical negation (disproof) of the pinned upstream open conjecture `Erdos96.erdos_96`.
2. **Axiom & Kernel Replay Hygiene (`Audit.lean` & `leanchecker`):**
   - `Audit.lean` checks at compile time that all three target theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`) and enforces byte-for-byte declaration-skeleton parity between `Challenge.lean` and `Solution.lean`, independently replayed with `leanchecker --fresh Solution`.
