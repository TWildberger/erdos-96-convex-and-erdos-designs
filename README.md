# Erdős Problems #96 (Disproof), #903, and #603: Convex Unit Distances, Block-Count Gaps in Pairwise Balanced Designs, and Unbounded Cardinal Set-Family Coloring (`Lean v4.36.0`)

**Authors:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID: `0009-0007-0497-5998`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) proving three Erdős results relative to [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88) commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`: `Erdos96.erdos_96_disproved` disproves (negates) the pinned upstream conjecture `Erdos96.erdos_96` using the verbatim upstream helper definitions, while `Erdos903.erdos_903` and `Erdos603.erdos_603` match the pinned upstream theorem signatures character-for-character.

## Verified Public Theorems (`comparator.json`)

1. **`Erdos96.erdos_96_disproved`** (*Erdős–Moser convex unit-distance conjecture; disproved by Kruer–Kohlmeyer–Price, September 2026*):
   ```lean
   ¬ ((fun n => (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ))
   ```
2. **`Erdos903.erdos_903`** (*Erdős–Fowler–Sós–Wilson, J. Combin. Theory Ser. A 38 (1985), Theorem 2*):
   ```lean
   ∀ p : ℕ, IsPrimePow p →
   ∀ H : Finset (Finset (Fin (p ^ 2 + p + 1))),
     H.IsPairwiseBalancedDesign → p ^ 2 + p + 1 < H.card →
       p ^ 2 + p + 1 + p ≤ H.card
   ```
3. **`Erdos603.erdos_603`** (*P. Komjáth / `erdosproblems.com/603`; resolved by P. Chojecki and GPT-5.4 Pro, April 2026*):
   ```lean
   ∀ C : Cardinal.{0}, ∃ (V : Type) (F : Set (Set V)),
   (∀ A ∈ F, Cardinal.mk A = ℵ₀) ∧
   F.Pairwise (fun (A B : Set V) ↦ Cardinal.mk ↥(A ∩ B) ≠ 2) ∧
   ⋃₀ F = Set.univ ∧
   ∀ c : V → C.out, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, c x = c y
   ```

## Proof Architecture

- **`Erdos96Proofs.lean` (on top of `Erdos97Proofs.lean`):**
  For any putative asymptotic bound `maxConvexUnitDistances n ≤ C * n` for `n ≥ N₀`, chooses `k = max (max N₀ 1) (⌈2 * max C 0⌉ + 1)` in `Erdos97Proofs.exists_convex_unit_distance k` to obtain a nonempty convex-independent finite planar point set `A : Finset ℝ²` of minimum unit-distance degree `≥ k` (hence `A.card ≥ k ≥ N₀` and `A.card ≥ 1`). Double-counting ordered unit-distance pairs in `A ×ˢ A` against unordered pairs in `A.sym2` via `{u.out, u.out.swap}` fibers yields `A.card * k ≤ 2 * unitDistNum A ≤ 2 * maxConvexUnitDistances A.card`, refuting `maxConvexUnitDistances n ≤ C * n` since `k > 2 * C`.
- **`Erdos903Proofs.lean`:**
  Splits on the maximum block size of a pairwise balanced design `H` on `v = p² + p + 1` points (`p ≥ 2` via `IsPrimePow.two_le`) with `H.card > v`:
  - *Case A (`∃ e₀ ∈ H, p + 2 ≤ e₀.card`):* Rules out `m = v - e₀.card ∈ {0, 1}` (which force `H.card ∈ {1, v}`), counts cross pairs in `W ×ˢ e₀` (`m * k ≤ ∑ s_e`) and internal ordered pairs in `W = univ \ e₀` (`∑ s_e (s_e - 1) = m (m - 1)`), and evaluates the integer convexity inequality `(s_e - t)(s_e - t - 1) ≥ 0` at `t = m / k + 1` to prove `H.card - 1 ≥ p² + 2p`.
  - *Case B (`∀ e ∈ H, e.card ≤ p + 1`):* Proves every vertex has degree `deg H x ≥ p + 1` (with equality iff all incident blocks have size `p + 1`) and every block of size `p + 1` contains a vertex of degree `≥ p + 2`, guaranteeing a pivot vertex `x₀` whose `≥ p + 1` incident blocks `S` all satisfy `d_e = ∑_{y ∈ e \ {x₀}} 1 / (deg H y - 1) < 1`. Constructs the explicit Sherman–Morrison right inverse `B_map` to `N_map ∘ NT_map = diag(deg - 1) + J`, projects indicator vectors into `ker N_map` via `Q_vec s = δ_s - NT_map (B_map (N_map δ_s))`, and applies `finrank` pigeonhole to `Phi : (S → ℝ) →ₗ[ℝ] ker N_map × ℝ` under `H.card ≤ v + p - 1` to extract a nonzero `u` with `∑ u_s = 0` and `0 = ∑ (1 - d_s) u_s² + (1 / σ)(∑ t_s u_s)² > 0`.
- **`Erdos603Proofs.lean`:**
  Sets `κ = max C ℵ₀`, `X = (Order.succ (2 ^ κ)).out`, `V = {e : Finset X // e.card = 2}`, and `F = {cliqueEdges S | S : Set X, #S = ℵ₀}`. Since `cliqueEdges S₁ ∩ cliqueEdges S₂ = cliqueEdges (S₁ ∩ S₂)` and any two distinct 2-element subsets span `≥ 3` vertices and `≥ 3` edges, `#↥(A ∩ B) ≠ 2` holds unconditionally. Proves `(2 ^ κ)⁺ → (ℵ₀)_C^2` by constructing an index well-order `Idx` of cardinality `κ⁺` with `≤ κ`-bounded initial segments directly via `WellFounded.min` on `@WellOrderingRel` and building greedy color-agreement branches `node y : Idx → X`.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
