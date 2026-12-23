/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Erdős Problem 903: Block-Count Gap `t > p² + p + 1 ⇒ t ≥ p² + 2p + 1` for Pairwise Balanced Designs

Proves Theorem 2 of P. Erdős, J. C. Fowler, V. T. Sós, and R. M. Wilson (*"On 2-designs"*,
J. Combin. Theory Ser. A 38 (1985), 131–142): for every prime power `p` (indeed for every integer
`p ≥ 2`) and every pairwise balanced design `H` on `v = p² + p + 1` points with `v < H.card`,
one has `v + p ≤ H.card`.

## Proof Architecture
1. **Case A (`∃ e₀ ∈ H, p + 2 ≤ e₀.card`):**
   Let `W = univ \ e₀` have cardinality `m = v - k`. Since `H.card > v`, `m = 0` (`H.card = 1`)
   and `m = 1` (near-pencil with `H.card = v`) are impossible, so `2 ≤ m ≤ p² - 1`. Counting cross
   pairs in `W ×ˢ e₀` and internal pairs in `W` across `e ∈ H.erase e₀` with `s_e = (e ∩ W).card`
   gives `∑ s_e ≥ m k` and `∑ s_e (s_e - 1) = m (m - 1)`. Applying the integer convexity bound
   `(s_e - t)(s_e - t - 1) ≥ 0` at `t = m / k + 1` forces `H.card - 1 ≥ p² + 2p`.
2. **Case B (`∀ e ∈ H, e.card ≤ p + 1`):**
   Every vertex `x` has degree `deg x ≥ p + 1`, with equality iff all incident blocks have size
   `p + 1`. Moreover, every block `L` of size `p + 1` contains at least one vertex of degree
   `≥ p + 2` (otherwise the `1 + (p + 1) p = v` blocks meeting `L` would already have size `p + 1`
   and exhaust all `v(v - 1)` ordered pairs, leaving no room for `H.card > v`). Thus there exists a
   pivot vertex `x₀` and a subset `S` of `≥ p + 1` blocks containing `x₀` such that every `e ∈ S`
   satisfies `d_e = ∑_{y ∈ e \ {x₀}} 1 / (deg y - 1) < 1`. Applying the Sherman–Morrison inverse
   `B` of `N Nᵀ = diag(deg - 1) + J` to construct `ker N`-vectors `Q_vec e = δ_e - Nᵀ B N δ_e`,
   if `H.card - v ≤ p - 1` then `finrank (ker N × ℝ) ≤ p < S.card`, yielding a nonzero vector
   `u : S → ℝ` with `∑ u_e = 0` and `∑ u_e Q_vec e = 0`, contradicting strict positivity of the
   quadratic form `∑ (1 - d_e) u_e² + (1 / σ) (∑ t_e u_e)² > 0`.
-/

namespace Erdos903Proofs

open scoped BigOperators

noncomputable section

section PBDHelpers

variable {p : ℕ}

abbrev V (p : ℕ) := Fin (p ^ 2 + p + 1)

def deg (H : Finset (Finset (V p))) (x : V p) : ℕ :=
  (H.filter fun e ↦ x ∈ e).card

lemma exists_unique_pair
    (H : Finset (Finset (V p)))
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    {x y : V p} (hxy : x ≠ y) :
    ∃! e, e ∈ H ∧ x ∈ e ∧ y ∈ e := by
  have hcard : ({x, y} : Finset (V p)).card = 2 := Finset.card_pair hxy
  obtain ⟨e, ⟨heH, hsub⟩, huniq⟩ := hpair {x, y} hcard
  refine ⟨e, ⟨heH, hsub (by simp), hsub (by simp)⟩, ?_⟩
  rintro f ⟨hfH, hfx, hfy⟩
  refine huniq f ⟨hfH, fun z hz ↦ ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hzy
  · exact hfx
  · rw [Finset.mem_singleton.mp hzy]; exact hfy

lemma inter_card_le_one
    (H : Finset (Finset (V p)))
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    {e f : Finset (V p)} (he : e ∈ H) (hf : f ∈ H) (hne : e ≠ f) :
    (e ∩ f).card ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨_, _, huniq⟩ := exists_unique_pair H hpair hxy
  have he_eq := huniq e ⟨he, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩
  have hf_eq := huniq f ⟨hf, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2⟩
  exact hne (he_eq.trans hf_eq.symm)

lemma block_ne_univ
    (H : Finset (Finset (V p)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    (hgt : p ^ 2 + p + 1 < H.card)
    {e : Finset (V p)} (he : e ∈ H) :
    e ≠ Finset.univ := by
  intro he_univ
  have hsub : H ⊆ {Finset.univ} := by
    intro f hf
    rw [Finset.mem_singleton]
    by_contra hne
    have h2 : 1 < f.card := by have := hsize f hf; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    have h1 := inter_card_le_one H hpair hf he (by rwa [he_univ])
    have hsub_inter : ({x, y} : Finset (V p)) ⊆ f ∩ e := by
      intro z hz
      rw [Finset.mem_inter, he_univ]
      refine ⟨?_, Finset.mem_univ z⟩
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact hx
      · rw [Finset.mem_singleton.mp hzy]; exact hy
    have h2_le := Finset.card_le_card hsub_inter
    rw [Finset.card_pair hxy] at h2_le
    omega
  have hle1 : H.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
  omega

lemma sum_card_sub_one_at_vertex
    (H : Finset (Finset (V p)))
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    (x : V p) :
    ∑ e ∈ H.filter (fun e ↦ x ∈ e), (e.card - 1) = p ^ 2 + p := by
  have hpart : (Finset.univ : Finset (V p)).erase x =
      (H.filter fun e ↦ x ∈ e).biUnion (fun e ↦ e.erase x) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hyx
      obtain ⟨e, ⟨heH, hex, hey⟩, _⟩ := exists_unique_pair H hpair (Ne.symm hyx)
      exact ⟨e, ⟨heH, hex⟩, hyx, hey⟩
    · rintro ⟨_, _, hyx, _⟩
      exact hyx
  have hdisj :
      ((H.filter fun e ↦ x ∈ e) : Set (Finset (V p))).PairwiseDisjoint (fun e ↦ e.erase x) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hyx : y ≠ x := (Finset.mem_erase.mp hy₁).1
    obtain ⟨_, _, huniq⟩ := exists_unique_pair H hpair (Ne.symm hyx)
    have h1 := huniq e₁ ⟨(Finset.mem_filter.mp he₁).1, (Finset.mem_filter.mp he₁).2,
      (Finset.mem_erase.mp hy₁).2⟩
    have h2 := huniq e₂ ⟨(Finset.mem_filter.mp he₂).1, (Finset.mem_filter.mp he₂).2,
      (Finset.mem_erase.mp hy₂).2⟩
    exact hne (h1.trans h2.symm)
  have hcard_univ : ((Finset.univ : Finset (V p)).erase x).card = p ^ 2 + p := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    omega
  have hbi : ((Finset.univ : Finset (V p)).erase x).card =
      ∑ e ∈ H.filter (fun e ↦ x ∈ e), (e.card - 1) := by
    calc
      ((Finset.univ : Finset (V p)).erase x).card
        = ((H.filter fun e ↦ x ∈ e).biUnion (fun e ↦ e.erase x)).card :=
          congrArg Finset.card hpart
      _ = ∑ e ∈ H.filter (fun e ↦ x ∈ e), (e.erase x).card :=
          Finset.card_biUnion hdisj
      _ = ∑ e ∈ H.filter (fun e ↦ x ∈ e), (e.card - 1) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          exact Finset.card_erase_of_mem (Finset.mem_filter.mp he).2
  exact hbi.symm.trans hcard_univ

lemma sum_ordered_pairs_eq
    (H : Finset (Finset (V p)))
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e) :
    ∑ e ∈ H, e.card * (e.card - 1) = (p ^ 2 + p + 1) * (p ^ 2 + p) := by
  have h1 : ∑ x : V p, ∑ e ∈ H.filter (fun e ↦ x ∈ e), (e.card - 1) =
      (p ^ 2 + p + 1) * (p ^ 2 + p) := by
    simp only [sum_card_sub_one_at_vertex H hpair, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [← h1]
  trans ∑ x : V p, ∑ e ∈ H, (if x ∈ e then e.card - 1 else 0)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have : ∑ x : V p, (if x ∈ e then e.card - 1 else 0) = ∑ _x ∈ e, (e.card - 1) := by
      rw [← Finset.sum_filter]
      congr 1; ext x; simp
    rw [this, Finset.sum_const, smul_eq_mul]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter]

lemma two_le_deg
    (hp : 2 ≤ p)
    (H : Finset (Finset (V p)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    (hgt : p ^ 2 + p + 1 < H.card)
    (x : V p) :
    2 ≤ deg H x := by
  have hv_card : (Finset.univ : Finset (V p)).card ≥ 7 := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have herase_ne : ((Finset.univ : Finset (V p)).erase x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := Finset.card_erase_of_mem (Finset.mem_univ x)
    rw [hemp, Finset.card_empty] at hc
    omega
  obtain ⟨y, hy_er⟩ := herase_ne
  have hyx : x ≠ y := (Finset.mem_erase.mp hy_er).1.symm
  obtain ⟨e₁, ⟨he₁H, he₁x, _⟩, _⟩ := exists_unique_pair H hpair hyx
  have he₁_ne : e₁ ≠ Finset.univ := block_ne_univ H hsize hpair hgt he₁H
  have hcompl_ne : (Finset.univ \ e₁).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact he₁_ne (Finset.eq_univ_of_card e₁ (le_antisymm (Finset.card_le_univ _) (Finset.card_le_card hsub)))
  obtain ⟨z, hz_sdiff⟩ := hcompl_ne
  have hz_not : z ∉ e₁ := (Finset.mem_sdiff.mp hz_sdiff).2
  have hxz : x ≠ z := fun h ↦ hz_not (h ▸ he₁x)
  obtain ⟨e₂, ⟨he₂H, he₂x, he₂z⟩, _⟩ := exists_unique_pair H hpair hxz
  have he12 : e₁ ≠ e₂ := fun h ↦ hz_not (h ▸ he₂z)
  have hsub : ({e₁, e₂} : Finset (Finset (V p))) ⊆ H.filter (fun e ↦ x ∈ e) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact Finset.mem_filter.mpr ⟨he₁H, he₁x⟩
    · rw [Finset.mem_singleton.mp he']
      exact Finset.mem_filter.mpr ⟨he₂H, he₂x⟩
  have h2 := Finset.card_le_card hsub
  rwa [Finset.card_pair he12] at h2

/-! ### Case A: Some Block Has Size `≥ p + 2` -/

lemma case_a_poly_pos (t k r : ℤ) (ht : 2 ≤ t) (hk : t + 3 ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ k - 1) :
    0 < ((t - 1) * k + r) * ((t + 1) * k - r + 1) -
      t * (t + 1) * ((t + 1) * k + r - 4) := by
  let F : ℤ → ℤ := fun x ↦
    ((t - 1) * k + x) * ((t + 1) * k - x + 1) -
      t * (t + 1) * ((t + 1) * k + x - 4)
  change 0 < F r
  have hF0_pos : 0 < F 0 := by
    dsimp [F]
    have hexp :
        ((t - 1) * k + 0) * ((t + 1) * k - 0 + 1) -
          t * (t + 1) * ((t + 1) * k + 0 - 4) =
        (14 + 33 * (t - 2) + 12 * (t - 2) ^ 2 + (t - 2) ^ 3) +
          (13 + 26 * (t - 2) + 10 * (t - 2) ^ 2 + (t - 2) ^ 3) * (k - (t + 3)) +
          (t - 1) * (t + 1) * (k - (t + 3)) ^ 2 := by ring
    rw [hexp]
    have hw : 0 ≤ t - 2 := by linarith
    have hu : 0 ≤ k - (t + 3) := by linarith
    have ht1 : 0 ≤ t - 1 := by linarith
    have ht2 : 0 ≤ t + 1 := by linarith
    positivity
  have hFk1_pos : 0 < F (k - 1) := by
    dsimp [F]
    have hexp :
        ((t - 1) * k + (k - 1)) * ((t + 1) * k - (k - 1) + 1) -
          t * (t + 1) * ((t + 1) * k + (k - 1) - 4) =
        (18 + 18 * (t - 2) + 4 * (t - 2) ^ 2) +
          t * (9 + 7 * (t - 2) + (t - 2) ^ 2) * (k - (t + 3)) +
          t ^ 2 * (k - (t + 3)) ^ 2 := by ring
    rw [hexp]
    have hw : 0 ≤ t - 2 := by linarith
    have hu : 0 ≤ k - (t + 3) := by linarith
    have ht0 : 0 ≤ t := by linarith
    positivity
  have hconc :
      (k - 1) * F r =
        (k - 1 - r) * F 0 + r * F (k - 1) + (k - 1) * r * (k - 1 - r) := by
    dsimp [F]; ring
  have hk1_pos : 0 < k - 1 := by linarith
  have hmul_pos : 0 < (k - 1) * F r := by
    rw [hconc]
    have h1 : 0 ≤ (k - 1 - r) * F 0 := mul_nonneg (by linarith) (le_of_lt hF0_pos)
    have h2 : 0 ≤ r * F (k - 1) := mul_nonneg hr0 (le_of_lt hFk1_pos)
    have h3 : 0 ≤ (k - 1) * r * (k - 1 - r) :=
      mul_nonneg (mul_nonneg (by linarith) hr0) (by linarith)
    by_cases hr_zero : r = 0
    · rw [hr_zero]
      nlinarith
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have : 0 < r * F (k - 1) := mul_pos hr_pos hFk1_pos
      linarith
  nlinarith

lemma case_a_large_block
    (hp : 2 ≤ p)
    (H : Finset (Finset (V p)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    (hgt : p ^ 2 + p + 1 < H.card)
    (e₀ : Finset (V p)) (he₀ : e₀ ∈ H) (hk : p + 2 ≤ e₀.card) :
    p ^ 2 + p + 1 + p ≤ H.card := by
  let k : ℕ := e₀.card
  let W : Finset (V p) := Finset.univ \ e₀
  let m : ℕ := W.card
  have hk_lt : k < p ^ 2 + p + 1 := by
    have hne := block_ne_univ H hsize hpair hgt he₀
    have hle : e₀.card ≤ (Finset.univ : Finset (V p)).card := Finset.card_le_univ e₀
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact lt_of_le_of_ne hle fun heq ↦ hne (Finset.eq_univ_of_card e₀ (by simpa using heq))
  have hmk_sum : m + k = p ^ 2 + p + 1 := by
    dsimp [m, W, k]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    obtain ⟨w, hwW⟩ := Finset.card_eq_one.mp hm1
    have hw_not : w ∉ e₀ := by
      have hmem : w ∈ W := by rw [hwW]; simp
      exact (Finset.mem_sdiff.mp hmem).2
    have hfilt_eq : H.filter (fun e ↦ w ∈ e) = H.erase e₀ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨heH, hwe⟩
        exact ⟨fun h ↦ hw_not (h ▸ hwe), heH⟩
      · rintro ⟨hne, heH⟩
        refine ⟨heH, ?_⟩
        by_contra hnw
        have hsub : e ⊆ e₀ := by
          intro z hze
          by_contra hnz
          have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnz⟩
          rw [hwW, Finset.mem_singleton] at hzW
          exact hnw (hzW ▸ hze)
        have hcard_inter : (e ∩ e₀).card = e.card := by
          rw [Finset.inter_eq_left.mpr hsub]
        have hle1 := inter_card_le_one H hpair heH he₀ hne
        have hge2 := hsize e heH
        omega
    have he_card2 : ∀ e ∈ H.erase e₀, e.card = 2 := by
      intro e he_er
      obtain ⟨hne, heH⟩ := Finset.mem_erase.mp he_er
      have hge2 := hsize e heH
      have hunion : e = (e ∩ e₀) ∪ (e ∩ W) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, W, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        tauto
      have hle_sum : e.card ≤ (e ∩ e₀).card + (e ∩ W).card := by
        calc
          e.card = ((e ∩ e₀) ∪ (e ∩ W)).card := congrArg Finset.card hunion
          _ ≤ (e ∩ e₀).card + (e ∩ W).card := Finset.card_union_le _ _
      have h1 : (e ∩ e₀).card ≤ 1 := inter_card_le_one H hpair heH he₀ hne
      have h2 : (e ∩ W).card ≤ 1 := by
        calc (e ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
        _ = 1 := hm1
      omega
    have hsum_w := sum_card_sub_one_at_vertex H hpair w
    rw [hfilt_eq] at hsum_w
    have hsum_ones : ∑ e ∈ H.erase e₀, (e.card - 1) = (H.erase e₀).card := by
      trans ∑ _e ∈ H.erase e₀, 1
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [he_card2 e he]
      · simp
    rw [hsum_ones] at hsum_w
    have hHcard : H.card = p ^ 2 + p + 1 := by
      have := Finset.card_erase_of_mem he₀
      omega
    omega
  have hm_ge2 : 2 ≤ m := by omega
  let H' : Finset (Finset (V p)) := H.erase e₀
  let s : Finset (V p) → ℕ := fun e ↦ (e ∩ W).card
  -- (1) Cross pairs in W ×ˢ e₀: m * k ≤ ∑ e ∈ H', s e
  have hcross : m * k ≤ ∑ e ∈ H', s e := by
    have hcov : W ×ˢ e₀ ⊆ H'.biUnion (fun e ↦ (e ∩ W) ×ˢ (e ∩ e₀)) := by
      rintro ⟨w, y⟩ hwy
      have hwW : w ∈ W := (Finset.mem_product.mp hwy).1
      have hy0 : y ∈ e₀ := (Finset.mem_product.mp hwy).2
      have hwnot : w ∉ e₀ := (Finset.mem_sdiff.mp hwW).2
      have hwy_ne : w ≠ y := fun h ↦ hwnot (h ▸ hy0)
      obtain ⟨e, ⟨heH, hew, hey⟩, _⟩ := exists_unique_pair H hpair hwy_ne
      have he_ne : e ≠ e₀ := fun h ↦ hwnot (h ▸ hew)
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨he_ne, heH⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hew, hwW⟩,
        Finset.mem_inter.mpr ⟨hey, hy0⟩⟩
    calc
      m * k = (W ×ˢ e₀).card := (Finset.card_product W e₀).symm
      _ ≤ (H'.biUnion (fun e ↦ (e ∩ W) ×ˢ (e ∩ e₀))).card := Finset.card_le_card hcov
      _ ≤ ∑ e ∈ H', ((e ∩ W) ×ˢ (e ∩ e₀)).card := Finset.card_biUnion_le
      _ = ∑ e ∈ H', s e * (e ∩ e₀).card := by
        refine Finset.sum_congr rfl fun e _ ↦ Finset.card_product _ _
      _ ≤ ∑ e ∈ H', s e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        obtain ⟨hne, heH⟩ := Finset.mem_erase.mp he
        have h1 : (e ∩ e₀).card ≤ 1 := inter_card_le_one H hpair heH he₀ hne
        nlinarith
  -- (2) Internal ordered pairs in W: ∑ e ∈ H', s e * (s e - 1) = m * (m - 1)
  have hinternal : ∑ e ∈ H', s e * (s e - 1) = m * (m - 1) := by
    have h_at_w : ∀ w ∈ W, ∑ e ∈ H'.filter (fun e ↦ w ∈ e), (s e - 1) = m - 1 := by
      intro w hwW
      have hwnot : w ∉ e₀ := (Finset.mem_sdiff.mp hwW).2
      have hpart : W.erase w = (H'.filter fun e ↦ w ∈ e).biUnion (fun e ↦ (e ∩ W).erase w) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hzw, hzW⟩
          obtain ⟨e, ⟨heH, hew, hez⟩, _⟩ := exists_unique_pair H hpair hzw.symm
          have hne : e ≠ e₀ := fun h ↦ hwnot (h ▸ hew)
          exact ⟨e, ⟨Finset.mem_erase.mpr ⟨hne, heH⟩, hew⟩, hzw, hez, hzW⟩
        · rintro ⟨_, _, hzw, _, hzW⟩
          exact ⟨hzw, hzW⟩
      have hdisj :
          ((H'.filter fun e ↦ w ∈ e) : Set (Finset (V p))).PairwiseDisjoint
            (fun e ↦ (e ∩ W).erase w) := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        have hzw : z ≠ w := (Finset.mem_erase.mp hz₁).1
        obtain ⟨_, _, huniq⟩ := exists_unique_pair H hpair hzw.symm
        have h1 := huniq e₁ ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp he₁).1).2,
          (Finset.mem_filter.mp he₁).2, (Finset.mem_inter.mp (Finset.mem_erase.mp hz₁).2).1⟩
        have h2 := huniq e₂ ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp he₂).1).2,
          (Finset.mem_filter.mp he₂).2, (Finset.mem_inter.mp (Finset.mem_erase.mp hz₂).2).1⟩
        exact hne (h1.trans h2.symm)
      have hW_er : (W.erase w).card = m - 1 := Finset.card_erase_of_mem hwW
      rw [← hW_er, hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      exact (Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hwW⟩)).symm
    have hsum_W : ∑ w ∈ W, ∑ e ∈ H'.filter (fun e ↦ w ∈ e), (s e - 1) = m * (m - 1) := by
      trans ∑ _w ∈ W, (m - 1)
      · exact Finset.sum_congr rfl fun w hw ↦ h_at_w w hw
      · simp [m]
    rw [← hsum_W]
    trans ∑ w ∈ W, ∑ e ∈ H', (if w ∈ e then s e - 1 else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have : ∑ w ∈ W, (if w ∈ e then s e - 1 else 0) = ∑ _w ∈ e ∩ W, (s e - 1) := by
        rw [← Finset.sum_filter]
        congr 1; ext w; simp [Finset.mem_inter, and_comm]
      rw [this, Finset.sum_const, smul_eq_mul]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_filter]
  -- (3) Quadratic integer bound at t = m / k + 1
  let q : ℕ := m / k
  let r : ℕ := m % k
  let t : ℕ := q + 1
  have hdiv : q * k + r = m := by
    rw [mul_comm]; exact Nat.div_add_mod m k
  have hr_lt : r < k := Nat.mod_lt m (by omega)
  have hquad_Z :
      (m : ℤ) * (2 * (t : ℤ) * k - m + 1) ≤ (t : ℤ) * (t + 1) * ((H.card : ℤ) - 1) := by
    have hpt : ∀ e ∈ H', 2 * (t : ℤ) * (s e : ℤ) - (s e : ℤ) * ((s e : ℤ) - 1) ≤
        (t : ℤ) * ((t : ℤ) + 1) := by
      intro e _
      have hcases : (s e : ℤ) ≤ t ∨ (t : ℤ) + 1 ≤ (s e : ℤ) := by omega
      rcases hcases with h | h <;> nlinarith
    have hsum_pt := Finset.sum_le_sum hpt
    have hH'_card : ((H'.card : ℤ)) = (H.card : ℤ) - 1 := by
      dsimp [H']
      have hc := Finset.card_erase_of_mem he₀
      have hge1 : 1 ≤ H.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
      omega
    have hrhs : ∑ _e ∈ H', (t : ℤ) * ((t : ℤ) + 1) = (t : ℤ) * (t + 1) * ((H.card : ℤ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, hH'_card]; ring
    have hcross_Z : (m : ℤ) * k ≤ ∑ e ∈ H', (s e : ℤ) := by
      exact_mod_cast hcross
    have hint_Z : ∑ e ∈ H', (s e : ℤ) * ((s e : ℤ) - 1) = (m : ℤ) * ((m : ℤ) - 1) := by
      have hnat_cast : ∀ n : ℕ, (n : ℤ) * ((n : ℤ) - 1) = ((n * (n - 1) : ℕ) : ℤ) := by
        intro n; rcases n with _ | n <;> simp
      calc
        ∑ e ∈ H', (s e : ℤ) * ((s e : ℤ) - 1) = ∑ e ∈ H', ((s e * (s e - 1) : ℕ) : ℤ) :=
          Finset.sum_congr rfl fun e _ ↦ hnat_cast (s e)
        _ = ((∑ e ∈ H', s e * (s e - 1) : ℕ) : ℤ) := by push_cast; rfl
        _ = ((m * (m - 1) : ℕ) : ℤ) := by rw [hinternal]
        _ = (m : ℤ) * ((m : ℤ) - 1) := (hnat_cast m).symm
    have hlhs_eq :
        ∑ e ∈ H', (2 * (t : ℤ) * (s e : ℤ) - (s e : ℤ) * ((s e : ℤ) - 1)) =
          2 * (t : ℤ) * (∑ e ∈ H', (s e : ℤ)) - (m : ℤ) * ((m : ℤ) - 1) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hint_Z]
    rw [hrhs, hlhs_eq] at hsum_pt
    have ht_pos : (0 : ℤ) < t := by positivity
    nlinarith
  -- (4) Strict algebraic margin `(m : ℤ) * (2 * t * k - m + 1) > t * (t + 1) * (p^2 + 2*p - 1)`
  have hstrict_Z :
      (t : ℤ) * (t + 1) * ((p : ℤ) ^ 2 + 2 * p - 1) < (m : ℤ) * (2 * (t : ℤ) * k - m + 1) := by
    by_cases hq0 : q = 0
    · have ht1 : (t : ℤ) = 1 := by simp [t, hq0]
      have hm_eq_r : m = r := by simpa [hq0] using hdiv.symm
      have hm_le_k1 : m ≤ k - 1 := by omega
      have h2m : 2 * m ≤ p ^ 2 + p := by omega
      have hmZ_ge2 : (2 : ℤ) ≤ m := by exact_mod_cast hm_ge2
      have h2mZ : 2 * (m : ℤ) ≤ (p : ℤ) ^ 2 + p := by exact_mod_cast h2m
      have hsumZ : (m : ℤ) + k = (p : ℤ) ^ 2 + p + 1 := by exact_mod_cast hmk_sum
      have hpZ : (2 : ℤ) ≤ p := by exact_mod_cast hp
      rw [ht1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hmZ_ge2)
        (show (0 : ℤ) ≤ 2 * (p : ℤ) ^ 2 + 2 * p - 3 * m - 3 by nlinarith)]
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      have ht_ge2 : (2 : ℤ) ≤ t := by dsimp [t]; omega
      -- Show t ≤ p - 1, hence k ≥ p + 2 ≥ t + 3
      have ht_lt_p : t < p := by
        by_contra hge
        push_neg at hge
        have htk : p * (p + 2) ≤ t * k := Nat.mul_le_mul hge hk
        have htk_le : t * k ≤ p ^ 2 + p + 1 := by
          have : t * k + r = p ^ 2 + p + 1 := by
            calc t * k + r = (q + 1) * k + r := rfl
            _ = (q * k + r) + k := by ring
            _ = m + k := by rw [hdiv]
            _ = p ^ 2 + p + 1 := hmk_sum
          omega
        nlinarith
      have hk_ge_t3 : (t : ℤ) + 3 ≤ k := by
        have : t + 3 ≤ k := by omega
        exact_mod_cast this
      have hp_le_k2 : (p : ℤ) ≤ (k : ℤ) - 2 := by
        have : p + 2 ≤ k := hk
        omega
      have hm_eqZ : (m : ℤ) = ((t : ℤ) - 1) * k + r := by
        have : m = q * k + r := hdiv.symm
        have h1 : (m : ℤ) = (q : ℤ) * k + r := by exact_mod_cast this
        have h2 : (q : ℤ) = (t : ℤ) - 1 := by dsimp [t]; omega
        rw [h1, h2]
      have hp2_eqZ : (p : ℤ) ^ 2 + 2 * p - 1 = (t : ℤ) * k + r + p - 2 := by
        have hsumZ : (m : ℤ) + k = (p : ℤ) ^ 2 + p + 1 := by exact_mod_cast hmk_sum
        linarith
      have hr_nonneg : (0 : ℤ) ≤ r := Nat.cast_nonneg r
      have hr_le_k1 : (r : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hFr_pos :
          0 < (((t : ℤ) - 1) * k + r) * (((t : ℤ) + 1) * k - r + 1) -
            (t : ℤ) * ((t : ℤ) + 1) * (((t : ℤ) + 1) * k + r - 4) :=
        case_a_poly_pos (t : ℤ) (k : ℤ) (r : ℤ) ht_ge2 hk_ge_t3 hr_nonneg hr_le_k1
      have hdiff_eq :
          ((m : ℤ) * (2 * (t : ℤ) * k - m + 1) -
            (t : ℤ) * (t + 1) * ((p : ℤ) ^ 2 + 2 * p - 1)) -
          ((((t : ℤ) - 1) * k + r) * (((t : ℤ) + 1) * k - r + 1) -
            (t : ℤ) * ((t : ℤ) + 1) * (((t : ℤ) + 1) * k + r - 4)) =
          (t : ℤ) * ((t : ℤ) + 1) * ((k : ℤ) - 2 - (p : ℤ)) := by
        rw [hm_eqZ, hp2_eqZ]; ring
      have hdiff_nn : (0 : ℤ) ≤ (t : ℤ) * ((t : ℤ) + 1) * ((k : ℤ) - 2 - (p : ℤ)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
  have hlt_H :
      ((t : ℤ) * (t + 1)) * ((p : ℤ) ^ 2 + 2 * p - 1) < ((t : ℤ) * (t + 1)) * ((H.card : ℤ) - 1) :=
    lt_of_lt_of_le hstrict_Z hquad_Z
  have htt_nn : (0 : ℤ) ≤ (t : ℤ) * (t + 1) := by positivity
  have hcard_gtZ : (p : ℤ) ^ 2 + 2 * p - 1 < (H.card : ℤ) - 1 :=
    lt_of_mul_lt_mul_left hlt_H htt_nn
  have hcast_final : ((p ^ 2 + p + 1 + p : ℕ) : ℤ) ≤ (H.card : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hcast_final

/-! ### Case B: Every Block Has Size `≤ p + 1` (Sherman–Morrison–Wilson Kernel Rank Bound) -/

lemma case_b_bounded_blocks
    (hp : 2 ≤ p)
    (H : Finset (Finset (V p)))
    (hsize : ∀ e ∈ H, 2 ≤ e.card)
    (hpair : ∀ S : Finset (V p), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e)
    (hgt : p ^ 2 + p + 1 < H.card)
    (hmax : ∀ e ∈ H, e.card ≤ p + 1) :
    p ^ 2 + p + 1 + p ≤ H.card := by
  classical
  by_contra hlt_target
  push_neg at hlt_target
  -- (1) Every vertex has degree ≥ p + 1, with equality iff all incident blocks have size p + 1
  have hdeg_ge : ∀ x : V p, p + 1 ≤ deg H x := by
    intro x
    have hsum := sum_card_sub_one_at_vertex H hpair x
    have hle : ∑ e ∈ H.filter (fun e ↦ x ∈ e), (e.card - 1) ≤ deg H x * p := by
      dsimp [deg]
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have := hmax e (Finset.mem_filter.mp he).1
      omega
    rw [hsum] at hle
    have : (p + 1) * p ≤ deg H x * p := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hdeg_eq_imp : ∀ x : V p, deg H x = p + 1 → ∀ e ∈ H, x ∈ e → e.card = p + 1 := by
    intro x hdx e heH hxe
    by_contra hne_card
    have hlt_card : e.card - 1 < p := by
      have h1 := hmax e heH
      have h2 := hsize e heH
      omega
    have hsum := sum_card_sub_one_at_vertex H hpair x
    have hlt_sum : ∑ f ∈ H.filter (fun f ↦ x ∈ f), (f.card - 1) <
        ∑ _f ∈ H.filter (fun f ↦ x ∈ f), p := by
      refine Finset.sum_lt_sum (fun f hf ↦ ?_) ⟨e, Finset.mem_filter.mpr ⟨heH, hxe⟩, hlt_card⟩
      have := hmax f (Finset.mem_filter.mp hf).1
      omega
    rw [hsum, Finset.sum_const, smul_eq_mul] at hlt_sum
    change p ^ 2 + p < deg H x * p at hlt_sum
    rw [hdx] at hlt_sum
    nlinarith
  -- (2) Every block L of size p + 1 contains at least one vertex y with deg H y ≥ p + 2
  have hlong_has_high : ∀ L ∈ H, L.card = p + 1 → ∃ y ∈ L, p + 2 ≤ deg H y := by
    intro L hLH hLcard
    by_contra hno
    push_neg at hno
    have hall_eq : ∀ y ∈ L, deg H y = p + 1 := fun y hy ↦
      le_antisymm (by have := hno y hy; omega) (hdeg_ge y)
    let fam : V p → Finset (Finset (V p)) := fun y ↦ (H.filter fun e ↦ y ∈ e).erase L
    let M : Finset (Finset (V p)) := insert L (L.biUnion fam)
    have hM_sub : M ⊆ H := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hLH
      · rcases Finset.mem_biUnion.mp he' with ⟨y, _, hyf⟩
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp hyf).2).1
    have hL_not_bi : L ∉ L.biUnion fam := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨y, _, hyf⟩
      exact (Finset.mem_erase.mp hyf).1 rfl
    have hfam_disj : (L : Set (V p)).PairwiseDisjoint fam := by
      intro y₁ hy₁ y₂ hy₂ hne_y
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have he_ne_L : e ≠ L := (Finset.mem_erase.mp he₁).1
      have heH : e ∈ H := (Finset.mem_filter.mp (Finset.mem_erase.mp he₁).2).1
      have hy₁e : y₁ ∈ e := (Finset.mem_filter.mp (Finset.mem_erase.mp he₁).2).2
      have hy₂e : y₂ ∈ e := (Finset.mem_filter.mp (Finset.mem_erase.mp he₂).2).2
      have hsub_inter : ({y₁, y₂} : Finset (V p)) ⊆ e ∩ L := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzy
        · exact Finset.mem_inter.mpr ⟨hy₁e, hy₁⟩
        · rw [Finset.mem_singleton.mp hzy]
          exact Finset.mem_inter.mpr ⟨hy₂e, hy₂⟩
      have h1 := inter_card_le_one H hpair heH hLH he_ne_L
      have h2 := Finset.card_le_card hsub_inter
      rw [Finset.card_pair hne_y] at h2
      omega
    have hM_card : M.card = p ^ 2 + p + 1 := by
      dsimp [M]
      rw [Finset.card_insert_of_notMem hL_not_bi, Finset.card_biUnion hfam_disj]
      have hfam_card : ∀ y ∈ L, (fam y).card = p := by
        intro y hy
        dsimp [fam]
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hLH, hy⟩)]
        have := hall_eq y hy
        dsimp [deg] at this
        omega
      rw [Finset.sum_congr rfl hfam_card, Finset.sum_const, hLcard, smul_eq_mul]
      ring
    have hM_all_long : ∀ e ∈ M, e.card = p + 1 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hLcard
      · rcases Finset.mem_biUnion.mp he' with ⟨y, hyL, hyf⟩
        have heH : e ∈ H := (Finset.mem_filter.mp (Finset.mem_erase.mp hyf).2).1
        have hye : y ∈ e := (Finset.mem_filter.mp (Finset.mem_erase.mp hyf).2).2
        exact hdeg_eq_imp y (hall_eq y hyL) e heH hye
    have hM_pairs : ∑ e ∈ M, e.card * (e.card - 1) = (p ^ 2 + p + 1) * (p ^ 2 + p) := by
      trans ∑ _e ∈ M, (p + 1) * p
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [hM_all_long e he]; simp
      · rw [Finset.sum_const, hM_card, smul_eq_mul]; ring
    have hsdiff_ne : (H \ M).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨e_extra, he_extra⟩ := hsdiff_ne
    have hex_H : e_extra ∈ H := (Finset.mem_sdiff.mp he_extra).1
    have hex_notM : e_extra ∉ M := (Finset.mem_sdiff.mp he_extra).2
    have hex_pos : 2 ≤ e_extra.card * (e_extra.card - 1) := by
      have h2 := hsize e_extra hex_H
      exact le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
    have hsub_ins : insert e_extra M ⊆ H := Finset.insert_subset_iff.mpr ⟨hex_H, hM_sub⟩
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub_ins
      (f := fun e ↦ e.card * (e.card - 1)) (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_insert hex_notM, hM_pairs, sum_ordered_pairs_eq H hpair] at hsum_ge
    omega
  -- (3) Choose pivot vertex `x₀` such that EVERY incident block `e ∋ x₀` has `d_e < 1`
  have hex_pivot :
      ∃ x₀ : V p, p + 1 ≤ deg H x₀ ∧
        ∀ e ∈ H, x₀ ∈ e →
          ∑ y ∈ e.erase x₀, (1 : ℝ) / ((deg H y : ℝ) - 1) < 1 := by
    by_cases hex_low : ∃ x₀ : V p, deg H x₀ = p + 1
    · obtain ⟨x₀, hx₀⟩ := hex_low
      refine ⟨x₀, by omega, fun e heH hxe ↦ ?_⟩
      have he_card : e.card = p + 1 := hdeg_eq_imp x₀ hx₀ e heH hxe
      obtain ⟨y₁, hy₁e, hy₁_deg⟩ := hlong_has_high e heH he_card
      have hy₁_ne : y₁ ≠ x₀ := fun h ↦ by subst h; omega
      have hy₁_er : y₁ ∈ e.erase x₀ := Finset.mem_erase.mpr ⟨hy₁_ne, hy₁e⟩
      have hterm_lt : (1 : ℝ) / ((deg H y₁ : ℝ) - 1) < 1 / (p : ℝ) := by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        have hlt : (p : ℝ) < (deg H y₁ : ℝ) - 1 := by
          have : p + 1 ≤ deg H y₁ - 1 := by omega
          have h1 : (p : ℝ) + 1 ≤ (deg H y₁ : ℝ) - 1 := by
            have hd2 : 1 ≤ deg H y₁ := by omega
            exact_mod_cast this
          linarith
        exact one_div_lt_one_div_of_lt hp_pos hlt
      have hterms_le : ∀ y ∈ e.erase x₀, (1 : ℝ) / ((deg H y : ℝ) - 1) ≤ 1 / (p : ℝ) := by
        intro y _
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        have hle : (p : ℝ) ≤ (deg H y : ℝ) - 1 := by
          have := hdeg_ge y
          have h1 : (p : ℝ) + 1 ≤ (deg H y : ℝ) := by exact_mod_cast this
          linarith
        exact one_div_le_one_div_of_le hp_pos hle
      have hsum_lt := Finset.sum_lt_sum hterms_le ⟨y₁, hy₁_er, hterm_lt⟩
      have hcard_er : (e.erase x₀).card = p := by
        rw [Finset.card_erase_of_mem hxe, he_card]; simp
      rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hsum_lt
      have hp_ne0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      rwa [mul_one_div_cancel hp_ne0] at hsum_lt
    · push_neg at hex_low
      have hall_high : ∀ y : V p, p + 2 ≤ deg H y := fun y ↦ by
        have h1 := hdeg_ge y
        have h2 := hex_low y
        omega
      let x₀ : V p := ⟨0, by positivity⟩
      refine ⟨x₀, le_trans (by omega) (hall_high x₀), fun e heH hxe ↦ ?_⟩
      have hterms_le :
          ∀ y ∈ e.erase x₀, (1 : ℝ) / ((deg H y : ℝ) - 1) ≤ 1 / ((p : ℝ) + 1) := by
        intro y _
        have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
        have hle : (p : ℝ) + 1 ≤ (deg H y : ℝ) - 1 := by
          have h1 : (p : ℝ) + 2 ≤ (deg H y : ℝ) := by exact_mod_cast hall_high y
          linarith
        exact one_div_le_one_div_of_le hp1_pos hle
      have hsum_le := Finset.sum_le_sum hterms_le
      have hcard_er : (e.erase x₀).card ≤ p := by
        rw [Finset.card_erase_of_mem hxe]
        have := hmax e heH
        omega
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hcard_R : ((e.erase x₀).card : ℝ) ≤ p := by exact_mod_cast hcard_er
      have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      calc
        ∑ y ∈ e.erase x₀, (1 : ℝ) / ((deg H y : ℝ) - 1)
          ≤ ((e.erase x₀).card : ℝ) * (1 / ((p : ℝ) + 1)) := hsum_le
        _ ≤ (p : ℝ) * (1 / ((p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_R (by positivity)
        _ < 1 := by
          rw [mul_one_div, div_lt_one hp1_pos]
          linarith
  obtain ⟨x₀, hx₀_deg, hx₀_dlt⟩ := hex_pivot
  -- (4) Linear algebra setup on `B_ty := {e : Finset (V p) // e ∈ H}`
  let B_ty : Type := {e : Finset (V p) // e ∈ H}
  let rSub : V p → ℝ := fun x ↦ (deg H x : ℝ) - 1
  have hrSub_pos : ∀ x : V p, 0 < rSub x := by
    intro x
    dsimp [rSub]
    have h1 : (p : ℝ) + 1 ≤ (deg H x : ℝ) := by exact_mod_cast hdeg_ge x
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hrSub_ne : ∀ x : V p, rSub x ≠ 0 := fun x ↦ ne_of_gt (hrSub_pos x)
  let σ : ℝ := 1 + ∑ x : V p, (1 : ℝ) / rSub x
  have hσ_pos : 0 < σ := by
    dsimp [σ]
    have : 0 ≤ ∑ x : V p, (1 : ℝ) / rSub x :=
      Finset.sum_nonneg fun x _ ↦ le_of_lt (one_div_pos.mpr (hrSub_pos x))
    linarith
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  let inc (x : V p) (b : B_ty) : ℝ := if x ∈ b.1 then 1 else 0
  let Bmat (x y : V p) : ℝ :=
    (if x = y then 1 / rSub x else 0) - 1 / (σ * rSub x * rSub y)
  -- IncidenceGram identity: ∑ b : B_ty, inc x b * inc y b = (if x = y then rSub x else 0) + 1
  have hgram : ∀ x y : V p,
      ∑ b : B_ty, inc x b * inc y b = (if x = y then rSub x else 0) + 1 := by
    intro x y
    have hattach :
        ∑ b : B_ty, inc x b * inc y b =
          ∑ e ∈ H, (if x ∈ e then (1 : ℝ) else 0) * (if y ∈ e then (1 : ℝ) else 0) := by
      simpa [B_ty, inc] using (Finset.sum_coe_sort H
        (fun e ↦ (if x ∈ e then (1 : ℝ) else 0) * (if y ∈ e then (1 : ℝ) else 0)))
    rw [hattach]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have : ∑ e ∈ H, (if x ∈ e then (1 : ℝ) else 0) * (if x ∈ e then (1 : ℝ) else 0) =
          ∑ e ∈ H, (if x ∈ e then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> ring
      rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp [rSub, deg]; ring
    · simp only [hxy, ↓reduceIte, zero_add]
      obtain ⟨e_xy, ⟨heH, hex, hey⟩, huniq⟩ := exists_unique_pair H hpair hxy
      have : ∑ e ∈ H, (if x ∈ e then (1 : ℝ) else 0) * (if y ∈ e then (1 : ℝ) else 0) =
          ∑ e ∈ H, (if e = e_xy then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        by_cases hboth : x ∈ e ∧ y ∈ e
        · have heq := huniq e ⟨he, hboth.1, hboth.2⟩
          simp [heq, hex, hey]
        · have hne_e : e ≠ e_xy := by
            rintro rfl; exact hboth ⟨hex, hey⟩
          by_cases hx_in : x ∈ e
          · have hy_not : y ∉ e := fun hy_in ↦ hboth ⟨hx_in, hy_in⟩
            simp [hx_in, hy_not, hne_e]
          · simp [hx_in, hne_e]
      rw [this, Finset.sum_ite_eq' H e_xy (fun _ ↦ (1 : ℝ))]
      simp [heH]
  -- Sherman-Morrison right inverse: ∑ z : V p, ((if x = z then rSub x else 0) + 1) * Bmat z y = if x = y then 1 else 0
  have hinv : ∀ x y : V p,
      ∑ z : V p, ((if x = z then rSub x else 0) + 1) * Bmat z y = if x = y then 1 else 0 := by
    intro x y
    dsimp [Bmat]
    have hsplit :
        ∑ z : V p, ((if x = z then rSub x else 0) + 1) *
            ((if z = y then 1 / rSub z else 0) - 1 / (σ * rSub z * rSub y)) =
          ∑ z : V p, (if x = z then rSub x else 0) * (if z = y then 1 / rSub z else 0) +
          ∑ z : V p, (if z = y then 1 / rSub z else 0) -
          ∑ z : V p, (if x = z then rSub x else 0) * (1 / (σ * rSub z * rSub y)) -
          ∑ z : V p, (1 / (σ * rSub z * rSub y)) := by
      simp only [ ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    rw [hsplit]
    have hs1 : ∑ z : V p, (if x = z then rSub x else 0) * (if z = y then 1 / rSub z else 0) =
        if x = y then 1 else 0 := by
      trans ∑ z : V p, (if z = x then (if x = y then (1 : ℝ) else 0) else 0)
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hzx : z = x
        · subst hzx
          by_cases hzy : z = y
          · subst hzy; simp only [↓reduceIte]; exact mul_one_div_cancel (hrSub_ne z)
          · simp [hzy]
        · have hxz : x ≠ z := Ne.symm hzx
          simp [hzx, hxz]
      · simp
    have hs2 : ∑ z : V p, (if z = y then 1 / rSub z else 0) = 1 / rSub y := by simp
    have hs3 : ∑ z : V p, (if x = z then rSub x else 0) * (1 / (σ * rSub z * rSub y)) =
        1 / (σ * rSub y) := by
      trans ∑ z : V p, (if z = x then 1 / (σ * rSub y) else 0)
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte]
          have hrx := hrSub_ne z
          field_simp
        · have hxz : x ≠ z := Ne.symm hzx
          simp [hzx, hxz]
      · simp
    have hs4 : ∑ z : V p, (1 / (σ * rSub z * rSub y)) = (σ - 1) / (σ * rSub y) := by
      have : ∑ z : V p, (1 / (σ * rSub z * rSub y)) =
          (1 / (σ * rSub y)) * ∑ z : V p, (1 / rSub z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [one_div, mul_inv]
        ring
      rw [this]
      have hsum_r : ∑ z : V p, (1 / rSub z) = σ - 1 := by dsimp [σ]; ring
      rw [hsum_r]; ring
    rw [hs1, hs2, hs3, hs4]
    have hry := hrSub_ne y
    have hcancel : 1 / rSub y - 1 / (σ * rSub y) - (σ - 1) / (σ * rSub y) = 0 := by
      field_simp
      ring
    linarith
  -- Construct linear maps N_map, NT_map, B_map
  let N_map : (B_ty → ℝ) →ₗ[ℝ] (V p → ℝ) :=
    { toFun := fun w x ↦ ∑ b : B_ty, inc x b * w b
      map_add' := fun w₁ w₂ ↦ by
        ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext x; simp [Finset.mul_sum, mul_left_comm] }
  let NT_map : (V p → ℝ) →ₗ[ℝ] (B_ty → ℝ) :=
    { toFun := fun u b ↦ ∑ x : V p, inc x b * u x
      map_add' := fun u₁ u₂ ↦ by
        ext b; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext b; simp [Finset.mul_sum, mul_left_comm] }
  let B_map : (V p → ℝ) →ₗ[ℝ] (V p → ℝ) :=
    { toFun := fun u x ↦ ∑ y : V p, Bmat x y * u y
      map_add' := fun u₁ u₂ ↦ by
        ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext x; simp [Finset.mul_sum, mul_left_comm] }
  have hright_inv : ∀ u : V p → ℝ, N_map (NT_map (B_map u)) = u := by
    intro u
    ext x
    change ∑ b : B_ty, inc x b * (∑ z : V p, inc z b * (∑ y : V p, Bmat z y * u y)) = u x
    have h1 :
        ∑ b : B_ty, inc x b * (∑ z : V p, inc z b * (∑ y : V p, Bmat z y * u y)) =
          ∑ y : V p, (∑ z : V p, (∑ b : B_ty, inc x b * inc z b) * Bmat z y) * u y := by
      trans ∑ b : B_ty, ∑ z : V p, ∑ y : V p, inc x b * inc z b * Bmat z y * u y
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      · rw [Finset.sum_comm]
        trans ∑ z : V p, ∑ y : V p, ∑ b : B_ty, inc x b * inc z b * Bmat z y * u y
        · refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1]
    have h2 : ∀ y : V p,
        ∑ z : V p, (∑ b : B_ty, inc x b * inc z b) * Bmat z y = if x = y then 1 else 0 := by
      intro y
      simp_rw [hgram x, hinv x y]
    simp_rw [h2]
    simp
  have hN_surj : Function.Surjective N_map := fun u ↦ ⟨NT_map (B_map u), hright_inv u⟩
  have hrange_top : LinearMap.range N_map = ⊤ := LinearMap.range_eq_top.mpr hN_surj
  have hker_dim : Module.finrank ℝ (LinearMap.ker N_map) = H.card - (p ^ 2 + p + 1) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker N_map
    rw [hrange_top, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_coe] at hrn
    omega
  -- Define `S_ty := {b : B_ty // x₀ ∈ b.1}`
  let S_fin : Finset B_ty := Finset.univ.filter fun b ↦ x₀ ∈ b.1
  have hS_card : S_fin.card = deg H x₀ := by
    dsimp [S_fin, deg]
    apply Finset.card_bij (fun (b : B_ty) _ ↦ b.1)
    · intro b hb
      exact Finset.mem_filter.mpr ⟨b.2, (Finset.mem_filter.mp hb).2⟩
    · intro b₁ _ b₂ _ h
      exact Subtype.ext h
    · intro e he
      exact ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩
  let S_ty : Type := {b : B_ty // b ∈ S_fin}
  let delta (b₀ : B_ty) : B_ty → ℝ := fun b ↦ if b = b₀ then 1 else 0
  let Q_vec (s : S_ty) : B_ty → ℝ := delta s.1 - NT_map (B_map (N_map (delta s.1)))
  have hQ_ker : ∀ s : S_ty, Q_vec s ∈ LinearMap.ker N_map := by
    intro s
    rw [LinearMap.mem_ker]
    dsimp [Q_vec]
    rw [map_sub, hright_inv (N_map (delta s.1)), sub_self]
  let Phi : (S_ty → ℝ) →ₗ[ℝ] (LinearMap.ker N_map) × ℝ :=
    { toFun := fun u ↦ (∑ s : S_ty, u s • ⟨Q_vec s, hQ_ker s⟩, ∑ s : S_ty, u s)
      map_add' := fun u₁ u₂ ↦ by
        apply Prod.ext
        · show (∑ s : S_ty, (u₁ s + u₂ s) • (⟨Q_vec s, hQ_ker s⟩ : LinearMap.ker N_map)) =
            (∑ s : S_ty, u₁ s • ⟨Q_vec s, hQ_ker s⟩) + (∑ s : S_ty, u₂ s • ⟨Q_vec s, hQ_ker s⟩)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ add_smul (u₁ s) (u₂ s) _
        · show (∑ s : S_ty, (u₁ s + u₂ s)) = (∑ s : S_ty, u₁ s) + (∑ s : S_ty, u₂ s)
          rw [← Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        apply Prod.ext
        · show (∑ s : S_ty, (c * u s) • (⟨Q_vec s, hQ_ker s⟩ : LinearMap.ker N_map)) =
            c • (∑ s : S_ty, u s • ⟨Q_vec s, hQ_ker s⟩)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ mul_smul c (u s) _
        · show (∑ s : S_ty, c * u s) = c * (∑ s : S_ty, u s)
          rw [Finset.mul_sum] }
  have hker_Phi_pos : 0 < Module.finrank ℝ (LinearMap.ker Phi) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Phi
    have hdom : Module.finrank ℝ (S_ty → ℝ) = deg H x₀ := by
      rw [Module.finrank_pi, Fintype.card_coe, hS_card]
    have hcod : Module.finrank ℝ ((LinearMap.ker N_map) × ℝ) ≤ p := by
      rw [Module.finrank_prod, Module.finrank_self, hker_dim]
      omega
    have hrange_le :
        Module.finrank ℝ (LinearMap.range Phi) ≤ Module.finrank ℝ ((LinearMap.ker N_map) × ℝ) :=
      Submodule.finrank_le (LinearMap.range Phi)
    omega
  obtain ⟨⟨u, hu_ker⟩, hu_ne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_Phi_pos
  have hu_ne : u ≠ 0 := fun h ↦ hu_ne_sub (Subtype.ext h)
  rw [LinearMap.mem_ker] at hu_ker
  have hu_sum_zero : ∑ s : S_ty, u s = 0 := congrArg Prod.snd hu_ker
  have hu_Q_zero : ∀ s₁ : S_ty, ∑ s₂ : S_ty, u s₂ * Q_vec s₂ s₁.1 = 0 := by
    intro s₁
    have hfst0 : (Phi u).1 = 0 := congrArg Prod.fst hu_ker
    change (∑ s₂ : S_ty, u s₂ • (⟨Q_vec s₂, hQ_ker s₂⟩ : LinearMap.ker N_map)) = 0 at hfst0
    have hfst : (∑ s₂ : S_ty, u s₂ • (⟨Q_vec s₂, hQ_ker s₂⟩ : LinearMap.ker N_map)).1 s₁.1 = 0 := by
      rw [hfst0]; rfl
    have hcoe :
        (∑ s₂ : S_ty, u s₂ • (⟨Q_vec s₂, hQ_ker s₂⟩ : LinearMap.ker N_map)).1 s₁.1 =
          ∑ s₂ : S_ty, u s₂ * Q_vec s₂ s₁.1 := by
      simp
    rwa [← hcoe]
  have hquad_zero : ∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * Q_vec s₂ s₁.1 = 0 := by
    have : ∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * Q_vec s₂ s₁.1 =
        ∑ s₁ : S_ty, u s₁ * (∑ s₂ : S_ty, u s₂ * Q_vec s₂ s₁.1) := by
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      ring
    rw [this]
    simp [hu_Q_zero]
  -- Evaluate `Q_vec s₂ s₁.1` explicitly for `s₁, s₂ : S_ty`
  let tBlock (s : S_ty) : ℝ := ∑ x ∈ s.1.1, 1 / rSub x
  let dBlock (s : S_ty) : ℝ := ∑ x ∈ s.1.1.erase x₀, 1 / rSub x
  have hd_lt1 : ∀ s : S_ty, dBlock s < 1 := fun s ↦
    hx₀_dlt s.1.1 s.1.2 (Finset.mem_filter.mp s.2).2
  have hQ_entry : ∀ s₁ s₂ : S_ty,
      Q_vec s₂ s₁.1 =
        (if s₁ = s₂ then 1 - dBlock s₁ else 0) - 1 / rSub x₀ +
          (tBlock s₁ * tBlock s₂) / σ := by
    intro s₁ s₂
    have hx₀_s₁ : x₀ ∈ s₁.1.1 := (Finset.mem_filter.mp s₁.2).2
    have hx₀_s₂ : x₀ ∈ s₂.1.1 := (Finset.mem_filter.mp s₂.2).2
    have hN_delta : ∀ x : V p, N_map (delta s₂.1) x = inc x s₂.1 := by
      intro x
      change ∑ b : B_ty, inc x b * (if b = s₂.1 then 1 else 0) = inc x s₂.1
      simp
    have hP_eval :
        NT_map (B_map (N_map (delta s₂.1))) s₁.1 =
          (∑ x ∈ s₁.1.1 ∩ s₂.1.1, 1 / rSub x) - (tBlock s₁ * tBlock s₂) / σ := by
      change ∑ x : V p, inc x s₁.1 * (∑ y : V p, Bmat x y * N_map (delta s₂.1) y) = _
      simp_rw [hN_delta]
      have hdouble :
          ∑ x : V p, inc x s₁.1 * (∑ y : V p, Bmat x y * inc y s₂.1) =
            ∑ x ∈ s₁.1.1, ∑ y ∈ s₂.1.1, Bmat x y := by
        trans ∑ x : V p, (if x ∈ s₁.1.1 then ∑ y ∈ s₂.1.1, Bmat x y else 0)
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [inc]
          split_ifs with hx
          · rw [one_mul]
            trans ∑ y : V p, (if y ∈ s₂.1.1 then Bmat x y else 0)
            · refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
            · rw [← Finset.sum_filter]
              have hfilt2 : Finset.univ.filter (fun y ↦ y ∈ s₂.1.1) = s₂.1.1 := by
                ext y; simp
              rw [hfilt2]
          · ring
        · rw [← Finset.sum_filter]
          have hfilt1 : Finset.univ.filter (fun x ↦ x ∈ s₁.1.1) = s₁.1.1 := by ext x; simp
          rw [hfilt1]
      rw [hdouble]
      dsimp [Bmat]
      simp only [Finset.sum_sub_distrib]
      congr 1
      · -- diagonal sum `∑ x ∈ s₁.1.1, ∑ y ∈ s₂.1.1, (if x = y then 1 / rSub x else 0)`
        trans ∑ x ∈ s₁.1.1, (if x ∈ s₂.1.1 then 1 / rSub x else 0)
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [Finset.sum_ite_eq]
        · rw [← Finset.sum_filter]
          rfl
      · -- rank-1 sum `∑ x ∈ s₁.1.1, ∑ y ∈ s₂.1.1, 1 / (σ * rSub x * rSub y)`
        dsimp [tBlock]
        have hrhs_eq :
            ((∑ x ∈ s₁.1.1, 1 / rSub x) * (∑ y ∈ s₂.1.1, 1 / rSub y)) / σ =
              ∑ x ∈ s₁.1.1, ∑ y ∈ s₂.1.1, 1 / (σ * rSub x * rSub y) := by
          rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [one_div, mul_inv]
          ring
        exact hrhs_eq.symm
    have hQ_def : Q_vec s₂ s₁.1 = delta s₂.1 s₁.1 - NT_map (B_map (N_map (delta s₂.1))) s₁.1 := rfl
    rw [hQ_def, hP_eval]
    by_cases hs12 : s₁ = s₂
    · subst hs12
      have hdelta1 : delta s₁.1 s₁.1 = 1 := by simp [delta]
      have hinter_self : s₁.1.1 ∩ s₁.1.1 = s₁.1.1 := Finset.inter_self _
      have hsplit_x₀ :
          ∑ x ∈ s₁.1.1, 1 / rSub x = 1 / rSub x₀ + dBlock s₁ := by
        dsimp [dBlock]
        rw [← Finset.add_sum_erase s₁.1.1 (fun x ↦ 1 / rSub x) hx₀_s₁]
      rw [hdelta1, hinter_self, hsplit_x₀]
      simp; ring
    · have hb12 : s₁.1 ≠ s₂.1 := fun h ↦ hs12 (Subtype.ext h)
      have he12 : s₁.1.1 ≠ s₂.1.1 := fun h ↦ hb12 (Subtype.ext h)
      have hdelta0 : delta s₂.1 s₁.1 = 0 := by simp [delta, hb12]
      have hinter_x₀ : s₁.1.1 ∩ s₂.1.1 = {x₀} := by
        have hx₀_in : x₀ ∈ s₁.1.1 ∩ s₂.1.1 := Finset.mem_inter.mpr ⟨hx₀_s₁, hx₀_s₂⟩
        have hle1 : (s₁.1.1 ∩ s₂.1.1).card ≤ 1 :=
          inter_card_le_one H hpair s₁.1.2 s₂.1.2 he12
        have hge1 : 1 ≤ (s₁.1.1 ∩ s₂.1.1).card := Finset.card_pos.mpr ⟨x₀, hx₀_in⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (le_antisymm hle1 hge1)
        rw [hz] at hx₀_in
        rw [hz, Finset.mem_singleton.mp hx₀_in]
      rw [hdelta0, hinter_x₀]
      simp [hs12]; ring
  -- Expand quadratic form and reach strict positivity contradiction
  have hquad_eval :
      ∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * Q_vec s₂ s₁.1 =
        (∑ s : S_ty, (1 - dBlock s) * (u s) ^ 2) +
          (1 / σ) * (∑ s : S_ty, tBlock s * u s) ^ 2 := by
    simp_rw [hQ_entry]
    have hsplit :
        ∑ s₁ : S_ty, ∑ s₂ : S_ty,
            u s₁ * u s₂ *
              ((if s₁ = s₂ then 1 - dBlock s₁ else 0) - 1 / rSub x₀ +
                (tBlock s₁ * tBlock s₂) / σ) =
          (∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * (if s₁ = s₂ then 1 - dBlock s₁ else 0)) -
          (∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * (1 / rSub x₀)) +
          (∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * ((tBlock s₁ * tBlock s₂) / σ)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
      ring
    rw [hsplit]
    have ht1 :
        ∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * (if s₁ = s₂ then 1 - dBlock s₁ else 0) =
          ∑ s : S_ty, (1 - dBlock s) * (u s) ^ 2 := by
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      trans ∑ s₂ : S_ty, (if s₂ = s₁ then (1 - dBlock s₁) * (u s₁) ^ 2 else 0)
      · refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        by_cases h : s₂ = s₁
        · subst h; simp; ring
        · have h' : s₁ ≠ s₂ := Ne.symm h
          simp [h, h']
      · simp
    have ht2 :
        ∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * (1 / rSub x₀) = 0 := by
      trans ∑ s₁ : S_ty, (u s₁ * (1 / rSub x₀)) * (∑ s₂ : S_ty, u s₂)
      · refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        ring
      · simp [hu_sum_zero]
    have ht3 :
        ∑ s₁ : S_ty, ∑ s₂ : S_ty, u s₁ * u s₂ * ((tBlock s₁ * tBlock s₂) / σ) =
          (1 / σ) * (∑ s : S_ty, tBlock s * u s) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      ring
    rw [ht1, ht2, ht3]; ring
  rw [hquad_eval] at hquad_zero
  have hex_nz : ∃ s₀ : S_ty, u s₀ ≠ 0 := Function.ne_iff.mp hu_ne
  obtain ⟨s₀, hs₀_nz⟩ := hex_nz
  have hterm_pos : 0 < (1 - dBlock s₀) * (u s₀) ^ 2 :=
    mul_pos (sub_pos.mpr (hd_lt1 s₀)) (sq_pos_of_ne_zero hs₀_nz)
  have hsum_pos : 0 < ∑ s : S_ty, (1 - dBlock s) * (u s) ^ 2 :=
    Finset.sum_pos' (fun s _ ↦ mul_nonneg (le_of_lt (sub_pos.mpr (hd_lt1 s))) (sq_nonneg _))
      ⟨s₀, Finset.mem_univ s₀, hterm_pos⟩
  have hsecond_nn : 0 ≤ (1 / σ) * (∑ s : S_ty, tBlock s * u s) ^ 2 :=
    mul_nonneg (le_of_lt (one_div_pos.mpr hσ_pos)) (sq_nonneg _)
  linarith

end PBDHelpers

/-- Main solution to Erdős Problem #903 (Erdős–Fowler–Sós–Wilson 1985, Theorem 2). -/
public theorem erdos_903_proof :
    ∀ p : ℕ, IsPrimePow p →
    ∀ H : Finset (Finset (Fin (p ^ 2 + p + 1))),
      (∀ e ∈ H, 2 ≤ e.card) →
      (∀ S : Finset (Fin (p ^ 2 + p + 1)), S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e) →
      p ^ 2 + p + 1 < H.card →
        p ^ 2 + p + 1 + p ≤ H.card := by
  intro p hp H hsize hpair hgt
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hex_large : ∃ e₀ ∈ H, p + 2 ≤ e₀.card
  · obtain ⟨e₀, he₀, hk⟩ := hex_large
    exact case_a_large_block hp2 H hsize hpair hgt e₀ he₀ hk
  · push_neg at hex_large
    have hmax : ∀ e ∈ H, e.card ≤ p + 1 := fun e he ↦ by
      have := hex_large e he; omega
    exact case_b_bounded_blocks hp2 H hsize hpair hgt hmax

end

end Erdos903Proofs
