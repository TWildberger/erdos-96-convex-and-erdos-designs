/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Erdős Problem 97: Strictly Convex Point Sets with Arbitrary Unit-Distance Multiplicity

Proves the September 2026 theorem of Liam Kruer, Jensen Kohlmeyer, and Liam Price
(*"Unit distances in convex polygons"*) resolving Erdős Problem #97 in the negative:
for every `k : ℕ`, there exists a nonempty finite subset `A : Finset (EuclideanSpace ℝ (Fin 2))`
in strictly convex position (`ConvexIndep`) such that every point `p ∈ A` has at least `k`
points of `A` at exact Euclidean distance `1` from `p`.
-/

namespace Erdos97Proofs

open scoped BigOperators

noncomputable section

/-! ## Section 1: Embedding `ℂ → EuclideanSpace ℝ (Fin 2)` and Radial Supporting Functionals -/

def toR2 (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]

@[simp]
lemma toR2_zero_apply (z : ℂ) : toR2 z 0 = z.re := rfl

@[simp]
lemma toR2_one_apply (z : ℂ) : toR2 z 1 = z.im := rfl

lemma toR2_injective : Function.Injective toR2 := by
  intro z w h
  have h0 : toR2 z 0 = toR2 w 0 := congrArg (fun p ↦ p 0) h
  have h1 : toR2 z 1 = toR2 w 1 := congrArg (fun p ↦ p 1) h
  exact Complex.ext h0 h1

lemma dist_sq_toR2 (z w : ℂ) :
    dist (toR2 z) (toR2 w) ^ 2 = Complex.normSq (z - w) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [toR2_zero_apply, toR2_one_apply, Real.dist_eq, sq_abs, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

lemma dist_toR2_eq_one_iff (z w : ℂ) :
    dist (toR2 z) (toR2 w) = 1 ↔ Complex.normSq (z - w) = 1 := by
  constructor
  · intro h
    rw [← dist_sq_toR2, h, one_pow]
  · intro h
    have hsq : dist (toR2 z) (toR2 w) ^ 2 = 1 := by rw [dist_sq_toR2, h]
    have hnn : 0 ≤ dist (toR2 z) (toR2 w) := dist_nonneg
    nlinarith

/-- Radial inner-product functional `H(z, w) = ⟨z, w - z⟩ = Re(z * conj(w - z))`. -/
def H (z w : ℂ) : ℝ :=
  z.re * (w.re - z.re) + z.im * (w.im - z.im)

lemma convexIndep_image_toR2 (P : Finset ℂ)
    (hH : ∀ z ∈ P, ∀ w ∈ P, z ≠ w → H z w < 0) :
    ∀ a ∈ (P.image toR2 : Set (EuclideanSpace ℝ (Fin 2))),
      a ∉ convexHull ℝ ((P.image toR2 : Set (EuclideanSpace ℝ (Fin 2))) \ {a}) := by
  intro a ha
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨z, hzP, rfl⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | z.re * p 0 + z.im * p 1 < z.re * z.re + z.im * z.im}
  have hU_conv : Convex ℝ U := by
    intro p hp q hq s t hs ht hst
    change z.re * p 0 + z.im * p 1 < z.re * z.re + z.im * z.im at hp
    change z.re * q 0 + z.im * q 1 < z.re * z.re + z.im * z.im at hq
    change z.re * (s • p + t • q) 0 + z.im * (s • p + t • q) 1 < z.re * z.re + z.im * z.im
    have hp0 : (s • p + t • q) 0 = s * p 0 + t * q 0 := rfl
    have hp1 : (s • p + t • q) 1 = s * p 1 + t * q 1 := rfl
    rw [hp0, hp1, show z.re * (s * p 0 + t * q 0) + z.im * (s * p 1 + t * q 1) =
        s * (z.re * p 0 + z.im * p 1) + t * (z.re * q 0 + z.im * q 1) by ring]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1; linarith
    · nlinarith
  have hsub : ((P.image toR2 : Set (EuclideanSpace ℝ (Fin 2))) \ {toR2 z}) ⊆ U := by
    intro b hb
    rcases hb with ⟨hbP, hbz⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hbP) with ⟨w, hwP, rfl⟩
    have hzw : z ≠ w := fun h ↦ hbz (by simp [h])
    have hlt := hH z hzP w hwP hzw
    change z.re * (toR2 w) 0 + z.im * (toR2 w) 1 < z.re * z.re + z.im * z.im
    simp only [toR2_zero_apply, toR2_one_apply]
    simp only [H] at hlt
    linarith
  intro hmem
  have hzU : toR2 z ∈ U := convexHull_min hsub hU_conv hmem
  change z.re * (toR2 z) 0 + z.im * (toR2 z) 1 < z.re * z.re + z.im * z.im at hzU
  simp only [toR2_zero_apply, toR2_one_apply] at hzU
  exact lt_irrefl _ hzU

lemma H_mul_unit (z w u : ℂ) (hu : Complex.normSq u = 1) :
    H (z * u) (w * u) = H z w := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by simpa [Complex.normSq_apply] using hu
  simp only [H, Complex.mul_re, Complex.mul_im]
  linear_combination (z.re * (w.re - z.re) + z.im * (w.im - z.im)) * hu'

lemma H_same_mul_unit (z u v : ℂ) (hz : Complex.normSq z ≠ 0)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) (huv : u ≠ v) :
    H (z * u) (z * v) < 0 := by
  have hz_pos : 0 < z.re * z.re + z.im * z.im := by
    have hnn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    simpa [Complex.normSq_apply] using lt_of_le_of_ne hnn hz.symm
  have huv_pos : 0 < (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2 := by
    by_contra hle
    have h1 : v.re = u.re := by nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
    have h2 : v.im = u.im := by nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
    exact huv (Complex.ext h1.symm h2.symm)
  have hu' : u.re * u.re + u.im * u.im = 1 := by simpa [Complex.normSq_apply] using hu
  have hv' : v.re * v.re + v.im * v.im = 1 := by simpa [Complex.normSq_apply] using hv
  have hid : H (z * u) (z * v) =
      -(z.re * z.re + z.im * z.im) * ((v.re - u.re) ^ 2 + (v.im - u.im) ^ 2) / 2 := by
    simp only [H, Complex.mul_re, Complex.mul_im]
    linear_combination
      -((z.re * z.re + z.im * z.im) / 2) * hu' + ((z.re * z.re + z.im * z.im) / 2) * hv'
  rw [hid]
  nlinarith

lemma H_perturb_sq (z w ξ : ℂ) :
    (H z (w * ξ) - H z w) ^ 2 ≤
      Complex.normSq z * Complex.normSq w * Complex.normSq (ξ - 1) := by
  have hdiff : H z (w * ξ) - H z w =
      z.re * (w * (ξ - 1)).re + z.im * (w * (ξ - 1)).im := by
    simp only [H, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [hdiff, mul_assoc, ← Complex.normSq_mul w (ξ - 1)]
  set u := w * (ξ - 1)
  simp only [Complex.normSq_apply]
  nlinarith [sq_nonneg (z.re * u.im - z.im * u.re)]

/-! ## Section 2: Finite-Descent `k`-Core Extraction -/

private def udeg (P : Finset ℂ) (p : ℂ) : ℕ :=
  (P.filter fun q ↦ Complex.normSq (p - q) = 1).card

private lemma normSq_sub_comm (p q : ℂ) :
    Complex.normSq (p - q) = Complex.normSq (q - p) := by
  rw [← neg_sub q p, Complex.normSq_neg]

private lemma sum_udeg_erase_ge (P : Finset ℂ) {p₀ : ℂ} (hp₀ : p₀ ∈ P) :
    ∑ p ∈ P, udeg P p ≤ 2 * udeg P p₀ + ∑ p ∈ P.erase p₀, udeg (P.erase p₀) p := by
  rw [← Finset.add_sum_erase P (fun p ↦ udeg P p) hp₀]
  have hstep : ∀ p ∈ P.erase p₀,
      udeg P p ≤ udeg (P.erase p₀) p + (if Complex.normSq (p₀ - p) = 1 then 1 else 0) := by
    intro p _
    unfold udeg
    split_ifs with hadj
    · have hsub : P.filter (fun q ↦ Complex.normSq (p - q) = 1) ⊆
          insert p₀ ((P.erase p₀).filter (fun q ↦ Complex.normSq (p - q) = 1)) := by
        intro q hq
        rw [Finset.mem_filter] at hq
        by_cases hqp : q = p₀
        · subst hqp; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqp, hq.1⟩, hq.2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · rw [add_zero]
      apply Finset.card_le_card
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_erase.mpr ⟨?_, hq.1⟩, hq.2⟩
      rintro rfl
      rw [normSq_sub_comm] at hq
      exact hadj hq.2
  have hsum_le : ∑ p ∈ P.erase p₀, udeg P p ≤
      ∑ p ∈ P.erase p₀, udeg (P.erase p₀) p +
        ∑ p ∈ P.erase p₀, (if Complex.normSq (p₀ - p) = 1 then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep
  have hcnt : ∑ p ∈ P.erase p₀, (if Complex.normSq (p₀ - p) = 1 then 1 else 0) ≤ udeg P p₀ := by
    rw [Finset.sum_boole]
    unfold udeg
    simp only [Nat.cast_id]
    apply Finset.card_le_card
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_of_mem_erase hq.1, hq.2⟩
  omega

lemma exists_unit_core :
    ∀ (n : ℕ) (P : Finset ℂ) {k : ℕ}, P.card = n → 1 ≤ k →
      2 * (k - 1) * P.card < ∑ p ∈ P, udeg P p →
      ∃ A ⊆ P, A.Nonempty ∧ ∀ p ∈ A, k ≤ udeg A p
  | 0, P, k, hcard, _, hsum => by
      rw [Finset.card_eq_zero.mp hcard] at hsum
      simp at hsum
  | n + 1, P, k, hcard, hk, hsum => by
      have hne : P.Nonempty := Finset.card_pos.mp (by omega)
      by_cases hgood : ∀ p ∈ P, k ≤ udeg P p
      · exact ⟨P, Finset.Subset.rfl, hne, hgood⟩
      · have ⟨p₀, hp₀, hlt⟩ : ∃ p₀ ∈ P, udeg P p₀ < k := by
          by_contra hnot
          exact hgood fun p hp ↦ le_of_not_gt fun h ↦ hnot ⟨p, hp, h⟩
        have hle : udeg P p₀ ≤ k - 1 := by omega
        have herase_card : (P.erase p₀).card = n := by
          rw [Finset.card_erase_of_mem hp₀, hcard]
          rfl
        have hbound := sum_udeg_erase_ge P hp₀
        have hsum' : 2 * (k - 1) * (P.erase p₀).card < ∑ p ∈ P.erase p₀, udeg (P.erase p₀) p := by
          rw [herase_card]
          rw [hcard] at hsum
          have : 2 * (k - 1) * (n + 1) = 2 * (k - 1) * n + 2 * (k - 1) := by ring
          omega
        obtain ⟨A, hAP', hAne, hAdeg⟩ := exists_unit_core n (P.erase p₀) herase_card hk hsum'
        exact ⟨A, hAP'.trans (Finset.erase_subset p₀ P), hAne, hAdeg⟩

/-! ## Section 3: Lemma 3.1 — Base-5 and Base-25 Subset Sums -/

def XZ {N : ℕ} (A : Finset (Fin N)) : ℤ :=
  ∑ j ∈ A, (5 : ℤ) ^ (j : ℕ)

def TZ {N : ℕ} (A : Finset (Fin N)) : ℤ :=
  ∑ j ∈ A, (25 : ℤ) ^ (j : ℕ)

def XR {N : ℕ} (A : Finset (Fin N)) : ℝ :=
  (XZ A : ℝ)

def TR {N : ℕ} (A : Finset (Fin N)) : ℝ :=
  (TZ A : ℝ)

lemma four_mul_geom5 : ∀ n : ℕ, 4 * (∑ j ∈ Finset.range n, (5 : ℤ) ^ j) = (5 : ℤ) ^ n - 1
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, mul_add, four_mul_geom5 n, pow_succ]
      ring

lemma twentyfour_mul_geom25 :
    ∀ n : ℕ, 24 * (∑ j ∈ Finset.range n, (25 : ℤ) ^ j) = (25 : ℤ) ^ n - 1
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, mul_add, twentyfour_mul_geom25 n, pow_succ]
      ring

private lemma sum_pow_sdiff_le_range {N : ℕ} {b : ℤ} (hb : 0 ≤ b)
    (S : Finset (Fin N)) (m : ℕ) (hm : ∀ j ∈ S, (j : ℕ) < m) :
    ∑ j ∈ S, b ^ (j : ℕ) ≤ ∑ k ∈ Finset.range m, b ^ k := by
  let f : Fin N → ℕ := fun j ↦ (j : ℕ)
  have hf : Set.InjOn f S := fun x _ y _ hxy ↦ Fin.ext hxy
  rw [← Finset.sum_image (f := fun k ↦ b ^ k) hf]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hjS, rfl⟩
    exact Finset.mem_range.mpr (hm j hjS)
  · intro k _ _
    exact pow_nonneg hb k

private lemma sum_sdiff_sub_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℤ) :
    (∑ x ∈ B, f x) - (∑ x ∈ A, f x) = (∑ x ∈ B \ A, f x) - (∑ x ∈ A \ B, f x) := by
  have hB : ∑ x ∈ B, f x = (∑ x ∈ B \ A, f x) + ∑ x ∈ B ∩ A, f x := by
    conv_lhs => rw [← Finset.sdiff_union_inter B A]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter B A)
  have hA : ∑ x ∈ A, f x = (∑ x ∈ A \ B, f x) + ∑ x ∈ A ∩ B, f x := by
    conv_lhs => rw [← Finset.sdiff_union_inter A B]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter A B)
  rw [Finset.inter_comm A B] at hA
  linarith

private lemma xz_tz_dominant {N : ℕ} {A B : Finset (Fin N)}
    (h : Fin N) (hhB : h ∈ B \ A)
    (hmax : ∀ j ∈ symmDiff A B, j ≤ h) :
    1 ≤ XZ B - XZ A ∧
      1 ≤ TZ B - TZ A ∧
      27 * |TZ B - TZ A| < 50 * (XZ B - XZ A) ^ 2 := by
  have hdiffX : XZ B - XZ A =
      (∑ j ∈ B \ A, (5 : ℤ) ^ (j : ℕ)) - ∑ j ∈ A \ B, (5 : ℤ) ^ (j : ℕ) :=
    sum_sdiff_sub_sdiff A B _
  have hdiffT : TZ B - TZ A =
      (∑ j ∈ B \ A, (25 : ℤ) ^ (j : ℕ)) - ∑ j ∈ A \ B, (25 : ℤ) ^ (j : ℕ) :=
    sum_sdiff_sub_sdiff A B _
  have hAB_lt : ∀ j ∈ A \ B, (j : ℕ) < (h : ℕ) := by
    intro j hj
    have hjD : j ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hj))
    have hjle : (j : ℕ) ≤ (h : ℕ) := Fin.le_iff_val_le_val.mp (hmax j hjD)
    have hjne : (j : ℕ) ≠ (h : ℕ) := by
      intro heq
      have : j = h := Fin.ext heq
      subst this
      exact (Finset.mem_sdiff.mp hhB).2 (Finset.mem_sdiff.mp hj).1
    omega
  have hBA_le : ∀ j ∈ B \ A, (j : ℕ) < (h : ℕ) + 1 := by
    intro j hj
    have hjD : j ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hj))
    have hjle : (j : ℕ) ≤ (h : ℕ) := Fin.le_iff_val_le_val.mp (hmax j hjD)
    omega
  have hX_pos_part : (5 : ℤ) ^ (h : ℕ) ≤ ∑ j ∈ B \ A, (5 : ℤ) ^ (j : ℕ) := by
    rw [← Finset.add_sum_erase (B \ A) _ hhB]
    have : 0 ≤ ∑ j ∈ (B \ A).erase h, (5 : ℤ) ^ (j : ℕ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hX_neg_part : ∑ j ∈ A \ B, (5 : ℤ) ^ (j : ℕ) ≤ ∑ k ∈ Finset.range (h : ℕ), (5 : ℤ) ^ k :=
    sum_pow_sdiff_le_range (by norm_num) (A \ B) (h : ℕ) hAB_lt
  have hT_pos_part : (25 : ℤ) ^ (h : ℕ) ≤ ∑ j ∈ B \ A, (25 : ℤ) ^ (j : ℕ) := by
    rw [← Finset.add_sum_erase (B \ A) _ hhB]
    have : 0 ≤ ∑ j ∈ (B \ A).erase h, (25 : ℤ) ^ (j : ℕ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hT_neg_part : ∑ j ∈ A \ B, (25 : ℤ) ^ (j : ℕ) ≤ ∑ k ∈ Finset.range (h : ℕ), (25 : ℤ) ^ k :=
    sum_pow_sdiff_le_range (by norm_num) (A \ B) (h : ℕ) hAB_lt
  have hT_upper_part : ∑ j ∈ B \ A, (25 : ℤ) ^ (j : ℕ) ≤
      ∑ k ∈ Finset.range ((h : ℕ) + 1), (25 : ℤ) ^ k :=
    sum_pow_sdiff_le_range (by norm_num) (B \ A) ((h : ℕ) + 1) hBA_le
  have hT_neg_nonneg : 0 ≤ ∑ j ∈ A \ B, (25 : ℤ) ^ (j : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hg5 := four_mul_geom5 (h : ℕ)
  have hg25 := twentyfour_mul_geom25 (h : ℕ)
  have hg25_succ := twentyfour_mul_geom25 ((h : ℕ) + 1)
  have hp5_pos : (1 : ℤ) ≤ (5 : ℤ) ^ (h : ℕ) := one_le_pow₀ (by norm_num)
  have hp25_eq : (25 : ℤ) ^ (h : ℕ) = ((5 : ℤ) ^ (h : ℕ)) ^ 2 := by
    rw [show (25 : ℤ) = (5 : ℤ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hp25_pos : (1 : ℤ) ≤ (25 : ℤ) ^ (h : ℕ) := one_le_pow₀ (by norm_num)
  have h4X : 3 * (5 : ℤ) ^ (h : ℕ) + 1 ≤ 4 * (XZ B - XZ A) := by linarith
  have hX1 : 1 ≤ XZ B - XZ A := by linarith
  have h24T_lo : 23 * (25 : ℤ) ^ (h : ℕ) + 1 ≤ 24 * (TZ B - TZ A) := by linarith
  have hT1 : 1 ≤ TZ B - TZ A := by linarith
  have h24T_hi : 24 * (TZ B - TZ A) ≤ 25 * (25 : ℤ) ^ (h : ℕ) - 1 := by
    rw [pow_succ'] at hg25_succ
    linarith
  have h16X2 : 9 * (25 : ℤ) ^ (h : ℕ) < 16 * (XZ B - XZ A) ^ 2 := by
    rw [hp25_eq]
    nlinarith
  have habsT : |TZ B - TZ A| = TZ B - TZ A := abs_of_pos (by omega)
  refine ⟨hX1, hT1, ?_⟩
  rw [habsT]
  nlinarith

lemma lemma_3_1 {N : ℕ} {A B : Finset (Fin N)} (hAB : A ≠ B) :
    1 ≤ |XZ B - XZ A| ∧
      1 ≤ |TZ B - TZ A| ∧
      27 * |TZ B - TZ A| < 50 * (XZ B - XZ A) ^ 2 := by
  have hD : (symmDiff A B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hAB (symmDiff_eq_bot.mp hemp)
  let h : Fin N := (symmDiff A B).max' hD
  have hh_mem : h ∈ symmDiff A B := Finset.max'_mem (symmDiff A B) hD
  have hh_max : ∀ j ∈ symmDiff A B, j ≤ h := fun j hj ↦ Finset.le_max' (symmDiff A B) j hj
  rcases Finset.mem_symmDiff.mp hh_mem with hhA | hhB
  · have hsymm : ∀ j ∈ symmDiff B A, j ≤ h := by
      intro j hj; rw [symmDiff_comm] at hj; exact hh_max j hj
    obtain ⟨h1, h2, h3⟩ := xz_tz_dominant h (Finset.mem_sdiff.mpr hhA) hsymm
    have hx_abs : |XZ B - XZ A| = |XZ A - XZ B| := by
      rw [← abs_neg, neg_sub]
    have ht_abs : |TZ B - TZ A| = |TZ A - TZ B| := by
      rw [← abs_neg, neg_sub]
    refine ⟨by rw [hx_abs]; exact le_trans h1 (le_abs_self _),
      by rw [ht_abs]; exact le_trans h2 (le_abs_self _), ?_⟩
    rw [ht_abs, show (XZ B - XZ A) ^ 2 = (XZ A - XZ B) ^ 2 by ring]
    exact h3
  · obtain ⟨h1, h2, h3⟩ := xz_tz_dominant h (Finset.mem_sdiff.mpr hhB) hh_max
    exact ⟨le_trans h1 (le_abs_self _), le_trans h2 (le_abs_self _), h3⟩

lemma lemma_3_1_real {N : ℕ} {A B : Finset (Fin N)} (hAB : A ≠ B) :
    1 ≤ |XR B - XR A| ∧
      1 ≤ |TR B - TR A| ∧
      27 * |TR B - TR A| < 50 * (XR B - XR A) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := lemma_3_1 hAB
  have h1' : ((1 : ℤ) : ℝ) ≤ ((|XZ B - XZ A| : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((1 : ℤ) : ℝ) ≤ ((|TZ B - TZ A| : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((27 * |TZ B - TZ A| : ℤ) : ℝ) < ((50 * (XZ B - XZ A) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast h3
  unfold XR TR
  push_cast at h1' h2' h3'
  exact ⟨h1', h2', h3'⟩

lemma xz_tz_insert {N : ℕ} (A : Finset (Fin N)) {j : Fin N} (hj : j ∉ A) :
    XR (insert j A) - XR A = (5 : ℝ) ^ (j : ℕ) ∧
      TR (insert j A) - TR A = (XR (insert j A) - XR A) ^ 2 := by
  have hx : XZ (insert j A) - XZ A = (5 : ℤ) ^ (j : ℕ) := by
    unfold XZ; rw [Finset.sum_insert hj]; ring
  have ht : TZ (insert j A) - TZ A = (25 : ℤ) ^ (j : ℕ) := by
    unfold TZ; rw [Finset.sum_insert hj]; ring
  have hsq : TZ (insert j A) - TZ A = (XZ (insert j A) - XZ A) ^ 2 := by
    rw [hx, ht, show (25 : ℤ) = (5 : ℤ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hx' : ((XZ (insert j A) - XZ A : ℤ) : ℝ) = (((5 : ℤ) ^ (j : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hx
  have hsq' : ((TZ (insert j A) - TZ A : ℤ) : ℝ) = (((XZ (insert j A) - XZ A) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hsq
  unfold XR TR
  push_cast at hx' hsq'
  exact ⟨hx', hsq'⟩

lemma xr_tr_bounds {N : ℕ} {A : Finset (Fin N)} (hne : A.Nonempty) :
    1 ≤ XR A ∧ XR A < (25 : ℝ) ^ N ∧ 1 ≤ TR A ∧ TR A < (25 : ℝ) ^ N := by
  rcases hne with ⟨j₀, hj₀⟩
  have hX_lo : (1 : ℤ) ≤ XZ A := by
    unfold XZ
    rw [← Finset.add_sum_erase A _ hj₀]
    have h1 : (1 : ℤ) ≤ (5 : ℤ) ^ (j₀ : ℕ) := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ ∑ j ∈ A.erase j₀, (5 : ℤ) ^ (j : ℕ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hT_lo : (1 : ℤ) ≤ TZ A := by
    unfold TZ
    rw [← Finset.add_sum_erase A _ hj₀]
    have h1 : (1 : ℤ) ≤ (25 : ℤ) ^ (j₀ : ℕ) := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ ∑ j ∈ A.erase j₀, (25 : ℤ) ^ (j : ℕ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hltN : ∀ j ∈ A, (j : ℕ) < N := fun j _ ↦ j.isLt
  have hX_hi : XZ A < (25 : ℤ) ^ N := by
    have h1 : XZ A ≤ ∑ k ∈ Finset.range N, (5 : ℤ) ^ k :=
      sum_pow_sdiff_le_range (by norm_num) A N hltN
    have hg := four_mul_geom5 N
    have h5_25 : (5 : ℤ) ^ N ≤ (25 : ℤ) ^ N :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) N
    linarith
  have hT_hi : TZ A < (25 : ℤ) ^ N := by
    have h1 : TZ A ≤ ∑ k ∈ Finset.range N, (25 : ℤ) ^ k :=
      sum_pow_sdiff_le_range (by norm_num) A N hltN
    have hg := twentyfour_mul_geom25 N
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, (25 : ℤ) ^ k :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  unfold XR TR
  exact ⟨by exact_mod_cast hX_lo, by exact_mod_cast hX_hi,
    by exact_mod_cast hT_lo, by exact_mod_cast hT_hi⟩

/-! ## Section 4: Middle-Levels Bipartite Seed Graph `G_d` -/

abbrev LVert (d : ℕ) := {A : Finset (Fin (2 * d - 1)) // A.card = d - 1}
abbrev RVert (d : ℕ) := {B : Finset (Fin (2 * d - 1)) // B.card = d}
abbrev Vert (d : ℕ) := LVert d ⊕ RVert d
abbrev Edge (d : ℕ) := {p : LVert d × RVert d // p.1.1 ⊆ p.2.1}

lemma lvert_nonempty_set {d : ℕ} (hd : 2 ≤ d) (A : LVert d) : A.1.Nonempty :=
  Finset.card_pos.mp (by omega)

lemma rvert_nonempty_set {d : ℕ} (hd : 2 ≤ d) (B : RVert d) : B.1.Nonempty :=
  Finset.card_pos.mp (by omega)

lemma lvert_type_nonempty {d : ℕ} (hd : 2 ≤ d) : Nonempty (LVert d) := by
  let emb : {x // x ∈ Finset.range (d - 1)} ↪ Fin (2 * d - 1) :=
    ⟨fun x ↦ ⟨x.1, by have hx := Finset.mem_range.mp x.2; omega⟩,
     fun x y h ↦ Subtype.ext (Fin.val_eq_of_eq h)⟩
  let S : Finset (Fin (2 * d - 1)) := (Finset.range (d - 1)).attach.map emb
  have hcard : S.card = d - 1 := by simp [S]
  exact ⟨⟨S, hcard⟩⟩

lemma vert_type_nonempty {d : ℕ} (hd : 2 ≤ d) : Nonempty (Vert d) :=
  let ⟨A⟩ := lvert_type_nonempty hd
  ⟨.inl A⟩

lemma edge_exists_insert {d : ℕ} (hd : 2 ≤ d) (e : Edge d) :
    ∃ j : Fin (2 * d - 1), j ∉ e.1.1.1 ∧ e.1.2.1 = insert j e.1.1.1 := by
  have hcard : (e.1.2.1 \ e.1.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset e.2, e.1.2.2, e.1.1.2]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hmem : j ∈ e.1.2.1 \ e.1.1.1 := by rw [hj]; exact Finset.mem_singleton_self j
  refine ⟨j, (Finset.mem_sdiff.mp hmem).2, ?_⟩
  ext x
  simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxA : x ∈ e.1.1.1
    · exact Or.inr hxA
    · have : x ∈ ({j} : Finset _) := hj ▸ Finset.mem_sdiff.mpr ⟨hx, hxA⟩
      exact Or.inl (Finset.mem_singleton.mp this)
  · rintro (rfl | hxA)
    · exact (Finset.mem_sdiff.mp hmem).1
    · exact e.2 hxA

def lvertEquivRvert {d : ℕ} (hd : 2 ≤ d) : LVert d ≃ RVert d where
  toFun A := ⟨A.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, A.2]
    omega⟩
  invFun B := ⟨B.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, B.2]
    omega⟩
  left_inv A := Subtype.ext (compl_compl A.1)
  right_inv B := Subtype.ext (compl_compl B.1)

private lemma insert_sdiff_self_of_notMem {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) : insert a s \ s = {a} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hxs, hxns⟩
    · rfl
    · exact False.elim (hxns hxs)
  · rintro rfl
    exact ⟨Or.inl rfl, ha⟩

lemma two_mul_card_edge_eq {d : ℕ} (hd : 2 ≤ d) :
    2 * Fintype.card (Edge d) = d * Fintype.card (Vert d) := by
  have hV : Fintype.card (Vert d) = 2 * Fintype.card (LVert d) := by
    rw [Fintype.card_sum, Fintype.card_congr (lvertEquivRvert hd)]
    ring
  have hE : Fintype.card (Edge d) = d * Fintype.card (LVert d) := by
    let eqv : Edge d ≃ Σ A : LVert d, {j : Fin (2 * d - 1) // j ∉ A.1} :=
      { toFun := fun e ↦
          let h1 : (e.1.2.1 \ e.1.1.1).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_sdiff_of_subset e.2, e.1.2.2, e.1.1.2]; omega
          ⟨e.1.1, ⟨(e.1.2.1 \ e.1.1.1).min' h1,
            (Finset.mem_sdiff.mp (Finset.min'_mem _ h1)).2⟩⟩
        invFun := fun ⟨A, ⟨j, hj⟩⟩ ↦
          ⟨(A, ⟨insert j A.1, by rw [Finset.card_insert_of_notMem hj, A.2]; omega⟩),
            Finset.subset_insert j A.1⟩
        left_inv := fun ⟨⟨A, B⟩, hAB⟩ ↦ by
          dsimp only
          obtain ⟨j₀, hj₀, hB⟩ := edge_exists_insert hd ⟨(A, B), hAB⟩
          dsimp only at hj₀ hB
          have hne_sdiff : (B.1 \ A.1).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_sdiff_of_subset hAB, B.2, A.2]; omega
          have hsdiff : B.1 \ A.1 = {j₀} := by
            rw [hB, insert_sdiff_self_of_notMem hj₀]
          have hmin : (B.1 \ A.1).min' hne_sdiff = j₀ := by
            have hmem : (B.1 \ A.1).min' hne_sdiff ∈ B.1 \ A.1 :=
              Finset.min'_mem _ hne_sdiff
            have hmem' : (B.1 \ A.1).min' hne_sdiff ∈ ({j₀} : Finset _) :=
              hsdiff ▸ hmem
            exact Finset.mem_singleton.mp hmem'
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          dsimp only
          rw [hmin, ← hB]
        right_inv := fun ⟨A, ⟨j, hj⟩⟩ ↦ by
          dsimp only
          have hsdiff : insert j A.1 \ A.1 = {j} := insert_sdiff_self_of_notMem hj
          have hne_ins : (insert j A.1 \ A.1).Nonempty := by
            rw [hsdiff]; exact Finset.singleton_nonempty j
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          dsimp only
          have hmem : (insert j A.1 \ A.1).min' hne_ins ∈ insert j A.1 \ A.1 :=
            Finset.min'_mem _ hne_ins
          have hmem' : (insert j A.1 \ A.1).min' hne_ins ∈ ({j} : Finset _) :=
            hsdiff ▸ hmem
          exact Finset.mem_singleton.mp hmem' }
    rw [Fintype.card_congr eqv, Fintype.card_sigma]
    have hfiber : ∀ A : LVert d, Fintype.card {j : Fin (2 * d - 1) // j ∉ A.1} = d := by
      intro A
      have : Fintype.card {j : Fin (2 * d - 1) // j ∉ A.1} = (A.1ᶜ).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
            invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [this, Finset.card_compl, Fintype.card_fin, A.2]
      omega
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hV, hE]
  ring

/-! ## Section 5: Base Points `aPt`, Perturbed Points `bPt`, and Unit Rotations `wEdge` -/

@[irreducible] def Mbound (d : ℕ) : ℝ :=
  (25 : ℝ) ^ (2 * d)

lemma mbound_ge_thousand {d : ℕ} (hd : 2 ≤ d) : (1000 : ℝ) ≤ Mbound d := by
  unfold Mbound
  have h4 : (25 : ℝ) ^ 4 ≤ (25 : ℝ) ^ (2 * d) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h4
  linarith

lemma pow25_sub_le_mbound {d : ℕ} : (25 : ℝ) ^ (2 * d - 1) ≤ Mbound d := by
  unfold Mbound
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma xr_tr_mbound {d : ℕ} {S : Finset (Fin (2 * d - 1))} (hne : S.Nonempty) :
    1 ≤ XR S ∧ XR S ≤ Mbound d ∧ 1 ≤ TR S ∧ TR S ≤ Mbound d := by
  obtain ⟨hx1, hx2, ht1, ht2⟩ := xr_tr_bounds hne
  have hsub : (25 : ℝ) ^ (2 * d - 1) ≤ Mbound d := pow25_sub_le_mbound
  exact ⟨hx1, le_of_lt (lt_of_lt_of_le hx2 hsub), ht1, le_of_lt (lt_of_lt_of_le ht2 hsub)⟩

lemma eps_scale_bounds {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6)) :
    ε ≤ 1 / 1000 ∧
      ε * Mbound d ^ 4 ≤ 1 / 1000 ∧
      ε ^ 2 * Mbound d ^ 4 ≤ 1 / 1000 ∧
      ε ^ 2 * Mbound d ^ 2 ≤ 1 / 1000 ∧
      ε ^ 2 * Mbound d ≤ 1 / 1000 ∧
      ε ^ 4 * Mbound d ^ 4 ≤ (1 / 1000 : ℝ) * ε ^ 2 ∧
      ε ^ 3 ≤ ε ^ 2 ∧
      ε ^ 5 ≤ (1 / 1000 : ℝ) * ε ^ 2 := by
  have hM : (1000 : ℝ) ≤ Mbound d := mbound_ge_thousand hd
  have hM1 : (1 : ℝ) ≤ Mbound d := by linarith
  have hM6 : ε * (1000 * Mbound d ^ 6) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε_hi
  have hM2_ge : (1 : ℝ) ≤ Mbound d ^ 2 := one_le_pow₀ hM1
  have hM4_ge : (1 : ℝ) ≤ Mbound d ^ 4 := one_le_pow₀ hM1
  have hε_M4 : ε * Mbound d ^ 4 ≤ 1 / 1000 := by
    have : Mbound d ^ 6 = Mbound d ^ 4 * Mbound d ^ 2 := by ring
    rw [this] at hM6
    have : 0 ≤ ε * Mbound d ^ 4 := by positivity
    nlinarith
  have hε_sm : ε ≤ 1 / 1000 := by nlinarith
  have hε_le1 : ε ≤ 1 := by linarith
  have hε2_M4 : ε ^ 2 * Mbound d ^ 4 ≤ 1 / 1000 := by
    have : ε ^ 2 * Mbound d ^ 4 = ε * (ε * Mbound d ^ 4) := by ring
    rw [this]; nlinarith
  have hε2_M2 : ε ^ 2 * Mbound d ^ 2 ≤ 1 / 1000 := by
    have : Mbound d ^ 4 = Mbound d ^ 2 * Mbound d ^ 2 := by ring
    have : 0 ≤ ε ^ 2 * Mbound d ^ 2 := by positivity
    nlinarith
  have hε2_M1 : ε ^ 2 * Mbound d ≤ 1 / 1000 := by
    have : Mbound d ^ 2 = Mbound d * Mbound d := by ring
    have : 0 ≤ ε ^ 2 * Mbound d := by positivity
    nlinarith
  have hε4_M4 : ε ^ 4 * Mbound d ^ 4 ≤ (1 / 1000 : ℝ) * ε ^ 2 := by
    calc
      ε ^ 4 * Mbound d ^ 4 = (ε ^ 2 * Mbound d ^ 4) * ε ^ 2 := by ring
      _ ≤ (1 / 1000 : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hε2_M4 (sq_nonneg ε)
  have hε3_2 : ε ^ 3 ≤ ε ^ 2 := by
    calc
      ε ^ 3 = ε * ε ^ 2 := by ring
      _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hε_le1 (sq_nonneg ε)
      _ = ε ^ 2 := one_mul _
  have hε5_sm : ε ^ 5 ≤ (1 / 1000 : ℝ) * ε ^ 2 := by
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
    have hε3_sm : ε ^ 3 ≤ 1 / 1000 := by
      calc
        ε ^ 3 = ε * ε ^ 2 := by ring
        _ ≤ (1 / 1000 : ℝ) * 1 := mul_le_mul hε_sm hε2_le1 (sq_nonneg ε) (by norm_num)
        _ = 1 / 1000 := mul_one _
    calc
      ε ^ 5 = ε ^ 3 * ε ^ 2 := by ring
      _ ≤ (1 / 1000 : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hε3_sm (sq_nonneg ε)
  exact ⟨hε_sm, hε_M4, hε2_M4, hε2_M2, hε2_M1, hε4_M4, hε3_2, hε5_sm⟩

def cCoeff {N : ℕ} (A : Finset (Fin N)) : ℝ :=
  XR A ^ 2 + TR A / 2

def dCoeff {N : ℕ} (B : Finset (Fin N)) : ℝ :=
  -XR B ^ 2 + TR B / 2

def aPt (d : ℕ) (ε : ℝ) : Vert d → ℂ
  | .inl A => ⟨ε * XR A.1, -1 / 2 + ε ^ 2 * cCoeff A.1⟩
  | .inr B => ⟨-ε * XR B.1, 1 / 2 + ε ^ 2 * dCoeff B.1⟩

def bPt (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (v : Vert d) : ℂ :=
  ⟨(1 + ρ v) * (aPt d ε v).re, (1 + ρ v) * (aPt d ε v).im⟩

def rot (θ : ℝ) : ℂ :=
  ⟨Real.cos θ, Real.sin θ⟩

lemma rot_zero : rot 0 = 1 := by
  apply Complex.ext <;> simp [rot]

lemma rot_add (α β : ℝ) : rot (α + β) = rot α * rot β := by
  apply Complex.ext
  · simp [rot, Real.cos_add]
  · simp [rot, Real.sin_add]; ring

lemma rot_normSq (θ : ℝ) : Complex.normSq (rot θ) = 1 := by
  simp only [rot, Complex.normSq_apply]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

lemma prod_rot {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ S, rot (f i) = rot (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rot_zero]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, rot_add, ih]

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  nlinarith [sq_nonneg a]

lemma normSq_prod_sub_one_le {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (hunit : ∀ i ∈ S, Complex.normSq (z i) = 1) :
    √(Complex.normSq ((∏ i ∈ S, z i) - 1)) ≤ ∑ i ∈ S, √(Complex.normSq (z i - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha1 : Complex.normSq (z a) = 1 := hunit a (Finset.mem_insert_self a s)
      have hs1 : ∀ i ∈ s, Complex.normSq (z i) = 1 :=
        fun i hi ↦ hunit i (Finset.mem_insert_of_mem hi)
      set P := ∏ i ∈ s, z i
      have htri : √(Complex.normSq (z a * P - 1)) ≤
          √(Complex.normSq (z a - 1)) + √(Complex.normSq (P - 1)) := by
        have hdecomp : z a * P - 1 = (z a - 1) + z a * (P - 1) := by ring
        rw [hdecomp]
        set u := z a - 1
        set v := z a * (P - 1)
        have hv : Complex.normSq v = Complex.normSq (P - 1) := by
          simp only [v, Complex.normSq_mul, ha1, one_mul]
        rw [← hv]
        have hsq_le : (√(Complex.normSq (u + v))) ^ 2 ≤
            (√(Complex.normSq u) + √(Complex.normSq v)) ^ 2 := by
          rw [Real.sq_sqrt (Complex.normSq_nonneg (u + v))]
          have hcs : (u.re * v.re + u.im * v.im) ^ 2 ≤
              Complex.normSq u * Complex.normSq v := by
            simp only [Complex.normSq_apply]
            nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
          have hab : u.re * v.re + u.im * v.im ≤
              √(Complex.normSq u) * √(Complex.normSq v) := by
            have hprod : √(Complex.normSq u) * √(Complex.normSq v) =
                √(Complex.normSq u * Complex.normSq v) :=
              (Real.sqrt_mul (Complex.normSq_nonneg u) _).symm
            rw [hprod]
            exact le_trans (le_abs_self _)
              (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
          have hexp : Complex.normSq (u + v) =
              Complex.normSq u + Complex.normSq v + 2 * (u.re * v.re + u.im * v.im) := by
            simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
          rw [hexp]
          have hsu := Real.sq_sqrt (Complex.normSq_nonneg u)
          have hsv := Real.sq_sqrt (Complex.normSq_nonneg v)
          nlinarith
        exact le_of_sq_le_sq_nonneg hsq_le (by positivity)
      linarith [ih hs1]

/-! ### Modular Bounds on `aPt` and `bPt` -/

lemma coeff_abs_bounds {d : ℕ} (hd : 2 ≤ d) :
    (∀ A : LVert d, |cCoeff A.1| ≤ 2 * Mbound d ^ 2) ∧
      (∀ B : RVert d, |dCoeff B.1| ≤ 2 * Mbound d ^ 2) := by
  have hM : (1000 : ℝ) ≤ Mbound d := mbound_ge_thousand hd
  constructor
  · intro A
    obtain ⟨hx1, hxM, ht1, htM⟩ := xr_tr_mbound (lvert_nonempty_set hd A)
    unfold cCoeff
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · intro B
    obtain ⟨hx1, hxM, ht1, htM⟩ := xr_tr_mbound (rvert_nonempty_set hd B)
    unfold dCoeff
    rw [abs_le]
    constructor <;> nlinarith

lemma aPt_normSq_L {d : ℕ} (ε : ℝ) (A : LVert d) :
    Complex.normSq (aPt d ε (.inl A)) =
      1 / 4 - ε ^ 2 * TR A.1 / 2 + ε ^ 4 * cCoeff A.1 ^ 2 := by
  simp only [aPt, cCoeff, Complex.normSq_apply]
  ring

lemma aPt_normSq_R {d : ℕ} (ε : ℝ) (B : RVert d) :
    Complex.normSq (aPt d ε (.inr B)) =
      1 / 4 + ε ^ 2 * TR B.1 / 2 + ε ^ 4 * dCoeff B.1 ^ 2 := by
  simp only [aPt, dCoeff, Complex.normSq_apply]
  ring

lemma bPt_normSq (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (v : Vert d) :
    Complex.normSq (bPt d ε ρ v) = (1 + ρ v) ^ 2 * Complex.normSq (aPt d ε v) := by
  simp only [bPt, Complex.normSq_apply]
  ring

lemma aPt_normSq_range {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6)) (v : Vert d) :
    (1 / 8 : ℝ) ≤ Complex.normSq (aPt d ε v) ∧ Complex.normSq (aPt d ε v) ≤ 1 / 2 := by
  obtain ⟨hε_sm, _, _, _, hε2_M1, hε4_M4, _, _⟩ := eps_scale_bounds hd hε_pos hε_hi
  obtain ⟨hcB, hdB⟩ := coeff_abs_bounds hd
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  rcases v with A | B
  · rw [aPt_normSq_L]
    obtain ⟨ht1, htM⟩ := (xr_tr_mbound (lvert_nonempty_set hd A)).2.2
    have hc2 : cCoeff A.1 ^ 2 ≤ 4 * Mbound d ^ 4 := by
      have := abs_le.mp (hcB A); nlinarith
    have h4 : ε ^ 4 * cCoeff A.1 ^ 2 ≤ (4 / 1000 : ℝ) * ε ^ 2 := by
      calc
        ε ^ 4 * cCoeff A.1 ^ 2 ≤ ε ^ 4 * (4 * Mbound d ^ 4) :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
        _ = 4 * (ε ^ 4 * Mbound d ^ 4) := by ring
        _ ≤ (4 / 1000 : ℝ) * ε ^ 2 := by linarith
    have hT_nn : 0 ≤ ε ^ 2 * TR A.1 := by positivity
    have hT_hi : ε ^ 2 * TR A.1 ≤ 1 / 1000 := by
      have := mul_le_mul_of_nonneg_left htM (sq_nonneg ε)
      linarith
    have hc_nn : 0 ≤ ε ^ 4 * cCoeff A.1 ^ 2 := by positivity
    constructor <;> linarith
  · rw [aPt_normSq_R]
    obtain ⟨ht1, htM⟩ := (xr_tr_mbound (rvert_nonempty_set hd B)).2.2
    have hd2 : dCoeff B.1 ^ 2 ≤ 4 * Mbound d ^ 4 := by
      have := abs_le.mp (hdB B); nlinarith
    have h4 : ε ^ 4 * dCoeff B.1 ^ 2 ≤ (4 / 1000 : ℝ) * ε ^ 2 := by
      calc
        ε ^ 4 * dCoeff B.1 ^ 2 ≤ ε ^ 4 * (4 * Mbound d ^ 4) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = 4 * (ε ^ 4 * Mbound d ^ 4) := by ring
        _ ≤ (4 / 1000 : ℝ) * ε ^ 2 := by linarith
    have hT_nn : 0 ≤ ε ^ 2 * TR B.1 := by positivity
    have hT_hi : ε ^ 2 * TR B.1 ≤ 1 / 1000 := by
      have := mul_le_mul_of_nonneg_left htM (sq_nonneg ε)
      linarith
    have hd_nn : 0 ≤ ε ^ 4 * dCoeff B.1 ^ 2 := by positivity
    constructor <;> linarith

lemma bPt_sub_aPt_normSq {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {ρ : Vert d → ℝ} (hρ : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5) (v : Vert d) :
    |Complex.normSq (bPt d ε ρ v) - Complex.normSq (aPt d ε v)| ≤ 3 * ε ^ 5 := by
  obtain ⟨hε_sm, _, _, _, _, _, _, hε5_sm⟩ := eps_scale_bounds hd hε_pos hε_hi
  obtain ⟨ha1, ha2⟩ := aPt_normSq_range hd hε_pos hε_hi v
  obtain ⟨hρ0, hρ1⟩ := hρ v
  rw [bPt_normSq, show (1 + ρ v) ^ 2 * Complex.normSq (aPt d ε v) - Complex.normSq (aPt d ε v) =
      (2 * ρ v + ρ v ^ 2) * Complex.normSq (aPt d ε v) by ring]
  have hnn : 0 ≤ (2 * ρ v + ρ v ^ 2) * Complex.normSq (aPt d ε v) := by positivity
  rw [abs_of_nonneg hnn]
  have hε5_le1 : ε ^ 5 ≤ 1 := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    linarith
  have hρ_sq : ρ v ^ 2 ≤ ρ v := by
    have : ρ v ≤ 1 := le_trans hρ1 hε5_le1
    nlinarith
  nlinarith

lemma bPt_normSq_range {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {ρ : Vert d → ℝ} (hρ : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5) (v : Vert d) :
    (1 / 9 : ℝ) ≤ Complex.normSq (bPt d ε ρ v) ∧ Complex.normSq (bPt d ε ρ v) ≤ 9 / 16 := by
  obtain ⟨hε_sm, _, _, _, _, _, _, hε5_sm⟩ := eps_scale_bounds hd hε_pos hε_hi
  obtain ⟨ha1, ha2⟩ := aPt_normSq_range hd hε_pos hε_hi v
  have hdiff := abs_le.mp (bPt_sub_aPt_normSq hd hε_pos hε_hi hρ v)
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  constructor <;> linarith

lemma bPt_normSq_injective {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {ρ : Vert d → ℝ} (hρ : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5)
    {u v : Vert d} (huv : u ≠ v) :
    Complex.normSq (bPt d ε ρ u) ≠ Complex.normSq (bPt d ε ρ v) := by
  obtain ⟨_, _, _, _, _, hε4_M4, _, hε5_sm⟩ := eps_scale_bounds hd hε_pos hε_hi
  obtain ⟨hcB, hdB⟩ := coeff_abs_bounds hd
  have hc_term : ∀ A : LVert d, 0 ≤ ε ^ 4 * cCoeff A.1 ^ 2 ∧ ε ^ 4 * cCoeff A.1 ^ 2 ≤ (4 / 1000 : ℝ) * ε ^ 2 := by
    intro A
    have hc2 : cCoeff A.1 ^ 2 ≤ 4 * Mbound d ^ 4 := by have := abs_le.mp (hcB A); nlinarith
    have hmul : ε ^ 4 * cCoeff A.1 ^ 2 ≤ 4 * (ε ^ 4 * Mbound d ^ 4) := by
      calc
        ε ^ 4 * cCoeff A.1 ^ 2 ≤ ε ^ 4 * (4 * Mbound d ^ 4) :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
        _ = 4 * (ε ^ 4 * Mbound d ^ 4) := by ring
    exact ⟨by positivity, by linarith⟩
  have hd_term : ∀ B : RVert d, 0 ≤ ε ^ 4 * dCoeff B.1 ^ 2 ∧ ε ^ 4 * dCoeff B.1 ^ 2 ≤ (4 / 1000 : ℝ) * ε ^ 2 := by
    intro B
    have hd2 : dCoeff B.1 ^ 2 ≤ 4 * Mbound d ^ 4 := by have := abs_le.mp (hdB B); nlinarith
    have hmul : ε ^ 4 * dCoeff B.1 ^ 2 ≤ 4 * (ε ^ 4 * Mbound d ^ 4) := by
      calc
        ε ^ 4 * dCoeff B.1 ^ 2 ≤ ε ^ 4 * (4 * Mbound d ^ 4) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = 4 * (ε ^ 4 * Mbound d ^ 4) := by ring
    exact ⟨by positivity, by linarith⟩
  have ha_gap : (3 / 8 : ℝ) * ε ^ 2 ≤ |Complex.normSq (aPt d ε u) - Complex.normSq (aPt d ε v)| := by
    rcases u with A | B <;> rcases v with A' | B'
    · have hne : A.1 ≠ A'.1 := fun h ↦ huv (congrArg Sum.inl (Subtype.ext h))
      obtain ⟨_, hTgap, _⟩ := lemma_3_1_real hne
      rw [aPt_normSq_L, aPt_normSq_L]
      obtain ⟨hcA0, hcA1⟩ := hc_term A
      obtain ⟨hcA'0, hcA'1⟩ := hc_term A'
      have hrem : |ε ^ 4 * cCoeff A'.1 ^ 2 - ε ^ 4 * cCoeff A.1 ^ 2| ≤ (1 / 16 : ℝ) * ε ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have hmain : (1 / 2 : ℝ) * ε ^ 2 ≤ |(ε ^ 2 / 2) * (TR A'.1 - TR A.1)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have := mul_le_mul_of_nonneg_left hTgap (by positivity : 0 ≤ ε ^ 2 / 2)
        linarith
      have htri := abs_sub_abs_le_abs_sub
        ((ε ^ 2 / 2) * (TR A'.1 - TR A.1)) (ε ^ 4 * cCoeff A'.1 ^ 2 - ε ^ 4 * cCoeff A.1 ^ 2)
      rw [show (1 / 4 - ε ^ 2 * TR A.1 / 2 + ε ^ 4 * cCoeff A.1 ^ 2) -
          (1 / 4 - ε ^ 2 * TR A'.1 / 2 + ε ^ 4 * cCoeff A'.1 ^ 2) =
          (ε ^ 2 / 2) * (TR A'.1 - TR A.1) - (ε ^ 4 * cCoeff A'.1 ^ 2 - ε ^ 4 * cCoeff A.1 ^ 2) by ring]
      linarith
    · rw [aPt_normSq_L, aPt_normSq_R]
      have htA := (xr_tr_mbound (lvert_nonempty_set hd A)).2.2.1
      have htB := (xr_tr_mbound (rvert_nonempty_set hd B')).2.2.1
      obtain ⟨hcA0, hcA1⟩ := hc_term A
      obtain ⟨hdB0, hdB1⟩ := hd_term B'
      have hTA : ε ^ 2 ≤ ε ^ 2 * TR A.1 := by
        simpa using mul_le_mul_of_nonneg_left htA (sq_nonneg ε)
      have hTB : ε ^ 2 ≤ ε ^ 2 * TR B'.1 := by
        simpa using mul_le_mul_of_nonneg_left htB (sq_nonneg ε)
      have hneg : (1 / 4 - ε ^ 2 * TR A.1 / 2 + ε ^ 4 * cCoeff A.1 ^ 2) -
          (1 / 4 + ε ^ 2 * TR B'.1 / 2 + ε ^ 4 * dCoeff B'.1 ^ 2) ≤ -(3 / 8 : ℝ) * ε ^ 2 := by
        linarith
      have hnonpos : (1 / 4 - ε ^ 2 * TR A.1 / 2 + ε ^ 4 * cCoeff A.1 ^ 2) -
          (1 / 4 + ε ^ 2 * TR B'.1 / 2 + ε ^ 4 * dCoeff B'.1 ^ 2) ≤ 0 :=
        le_trans hneg (by nlinarith [sq_nonneg ε])
      rw [abs_of_nonpos hnonpos]
      linarith
    · rw [aPt_normSq_R, aPt_normSq_L]
      have htA := (xr_tr_mbound (lvert_nonempty_set hd A')).2.2.1
      have htB := (xr_tr_mbound (rvert_nonempty_set hd B)).2.2.1
      obtain ⟨hcA0, hcA1⟩ := hc_term A'
      obtain ⟨hdB0, hdB1⟩ := hd_term B
      have hTA : ε ^ 2 ≤ ε ^ 2 * TR A'.1 := by
        simpa using mul_le_mul_of_nonneg_left htA (sq_nonneg ε)
      have hTB : ε ^ 2 ≤ ε ^ 2 * TR B.1 := by
        simpa using mul_le_mul_of_nonneg_left htB (sq_nonneg ε)
      have hpos : (3 / 8 : ℝ) * ε ^ 2 ≤
          (1 / 4 + ε ^ 2 * TR B.1 / 2 + ε ^ 4 * dCoeff B.1 ^ 2) -
            (1 / 4 - ε ^ 2 * TR A'.1 / 2 + ε ^ 4 * cCoeff A'.1 ^ 2) := by
        linarith
      exact le_trans hpos (le_abs_self _)
    · have hne : B.1 ≠ B'.1 := fun h ↦ huv (congrArg Sum.inr (Subtype.ext h))
      obtain ⟨_, hTgap, _⟩ := lemma_3_1_real hne
      rw [aPt_normSq_R, aPt_normSq_R]
      obtain ⟨hd10, hd11⟩ := hd_term B
      obtain ⟨hd20, hd21⟩ := hd_term B'
      have hrem : |ε ^ 4 * dCoeff B'.1 ^ 2 - ε ^ 4 * dCoeff B.1 ^ 2| ≤ (1 / 16 : ℝ) * ε ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have hmain : (1 / 2 : ℝ) * ε ^ 2 ≤ |-(ε ^ 2 / 2) * (TR B'.1 - TR B.1)| := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
        have := mul_le_mul_of_nonneg_left hTgap (by positivity : 0 ≤ ε ^ 2 / 2)
        linarith
      have htri := abs_sub_abs_le_abs_sub
        (-(ε ^ 2 / 2) * (TR B'.1 - TR B.1)) (ε ^ 4 * dCoeff B'.1 ^ 2 - ε ^ 4 * dCoeff B.1 ^ 2)
      rw [show (1 / 4 + ε ^ 2 * TR B.1 / 2 + ε ^ 4 * dCoeff B.1 ^ 2) -
          (1 / 4 + ε ^ 2 * TR B'.1 / 2 + ε ^ 4 * dCoeff B'.1 ^ 2) =
          -(ε ^ 2 / 2) * (TR B'.1 - TR B.1) - (ε ^ 4 * dCoeff B'.1 ^ 2 - ε ^ 4 * dCoeff B.1 ^ 2) by ring]
      linarith
  intro heq_b
  have hbu := abs_le.mp (bPt_sub_aPt_normSq hd hε_pos hε_hi hρ u)
  have hbv := abs_le.mp (bPt_sub_aPt_normSq hd hε_pos hε_hi hρ v)
  have hε2_pos : 0 < ε ^ 2 := by positivity
  rcases le_abs.mp ha_gap with h1 | h2 <;> linarith

lemma normSq_le_one_dot_abs {z w : ℂ}
    (hz : Complex.normSq z ≤ 1) (hw : Complex.normSq w ≤ 1) :
    |z.re * w.re + z.im * w.im| ≤ 1 := by
  simp only [Complex.normSq_apply] at hz hw
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im),
    sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

lemma aPt_H_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {u v : Vert d} (huv : u ≠ v) :
    H (aPt d ε u) (aPt d ε v) ≤ -(1 / 54 : ℝ) * ε ^ 2 := by
  obtain ⟨hε_sm, _, _, hε2_M2, _, hε4_M4, _, _⟩ := eps_scale_bounds hd hε_pos hε_hi
  obtain ⟨hcB, hdB⟩ := coeff_abs_bounds hd
  have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_sm]
  have haH : H (aPt d ε u) (aPt d ε v) ≤ -(1 / 54 : ℝ) * ε ^ 2 := by
    rcases u with A | B <;> rcases v with A' | B'
    · have hne : A.1 ≠ A'.1 := fun h ↦ huv (congrArg Sum.inl (Subtype.ext h))
      obtain ⟨hX1, _, h50⟩ := lemma_3_1_real hne
      have hXsq : 1 ≤ (XR A'.1 - XR A.1) ^ 2 := by
        have := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |XR A'.1 - XR A.1| by simpa using hX1)
        linarith
      have hid : H (aPt d ε (.inl A)) (aPt d ε (.inl A')) =
          ε ^ 2 * (-(1 / 2 : ℝ) * (XR A'.1 - XR A.1) ^ 2 - (1 / 4 : ℝ) * (TR A'.1 - TR A.1)) +
            ε ^ 4 * (cCoeff A.1 * (cCoeff A'.1 - cCoeff A.1)) := by
        simp only [H, aPt, cCoeff]; ring
      rw [hid]
      have hTle : -(TR A'.1 - TR A.1) ≤ |TR A'.1 - TR A.1| := neg_le_abs _
      have hlead : -(1 / 2 : ℝ) * (XR A'.1 - XR A.1) ^ 2 - (1 / 4 : ℝ) * (TR A'.1 - TR A.1) ≤
          -(1 / 27 : ℝ) := by linarith
      have hlead_mul : ε ^ 2 *
          (-(1 / 2 : ℝ) * (XR A'.1 - XR A.1) ^ 2 - (1 / 4 : ℝ) * (TR A'.1 - TR A.1)) ≤
          -(1 / 27 : ℝ) * ε ^ 2 := by
        calc
          ε ^ 2 * (-(1 / 2 : ℝ) * (XR A'.1 - XR A.1) ^ 2 - (1 / 4 : ℝ) * (TR A'.1 - TR A.1))
            ≤ ε ^ 2 * (-(1 / 27 : ℝ)) := mul_le_mul_of_nonneg_left hlead (sq_nonneg ε)
          _ = -(1 / 27 : ℝ) * ε ^ 2 := by ring
      have hc1 := abs_le.mp (hcB A)
      have hc2 := abs_le.mp (hcB A')
      have hprod : cCoeff A.1 * (cCoeff A'.1 - cCoeff A.1) ≤ 8 * Mbound d ^ 4 := by
        nlinarith only [hc1, hc2]
      have htail_mul : ε ^ 4 * (cCoeff A.1 * (cCoeff A'.1 - cCoeff A.1)) ≤ (8 / 1000 : ℝ) * ε ^ 2 := by
        calc
          ε ^ 4 * (cCoeff A.1 * (cCoeff A'.1 - cCoeff A.1)) ≤ ε ^ 4 * (8 * Mbound d ^ 4) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 8 * (ε ^ 4 * Mbound d ^ 4) := by ring
          _ ≤ (8 / 1000 : ℝ) * ε ^ 2 := by linarith
      linarith
    · have hxA1 := (xr_tr_mbound (lvert_nonempty_set hd A)).1
      have hxB1 := (xr_tr_mbound (rvert_nonempty_set hd B')).1
      have hc1 := abs_le.mp (hcB A)
      have hd2 := abs_le.mp (hdB B')
      have hid : H (aPt d ε (.inl A)) (aPt d ε (.inr B')) =
          -1 / 2 - ε ^ 2 * XR A.1 * (XR A.1 + XR B'.1) +
            ε ^ 2 * (cCoeff A.1 - (dCoeff B'.1 - cCoeff A.1) / 2) +
            ε ^ 4 * (cCoeff A.1 * (dCoeff B'.1 - cCoeff A.1)) := by
        simp only [H, aPt]; ring
      rw [hid]
      have h1 : 0 ≤ ε ^ 2 * XR A.1 * (XR A.1 + XR B'.1) := by
        have : 0 ≤ XR A.1 := by linarith
        have : 0 ≤ XR B'.1 := by linarith
        positivity
      have h2_b : cCoeff A.1 - (dCoeff B'.1 - cCoeff A.1) / 2 ≤ 4 * Mbound d ^ 2 := by linarith
      have h2 : ε ^ 2 * (cCoeff A.1 - (dCoeff B'.1 - cCoeff A.1) / 2) ≤ 4 / 1000 := by
        calc
          ε ^ 2 * (cCoeff A.1 - (dCoeff B'.1 - cCoeff A.1) / 2) ≤ ε ^ 2 * (4 * Mbound d ^ 2) :=
            mul_le_mul_of_nonneg_left h2_b (sq_nonneg ε)
          _ = 4 * (ε ^ 2 * Mbound d ^ 2) := by ring
          _ ≤ 4 / 1000 := by linarith
      have h3_b : cCoeff A.1 * (dCoeff B'.1 - cCoeff A.1) ≤ 8 * Mbound d ^ 4 := by
        nlinarith only [hc1, hd2]
      have h3 : ε ^ 4 * (cCoeff A.1 * (dCoeff B'.1 - cCoeff A.1)) ≤ (8 / 1000 : ℝ) * ε ^ 2 := by
        calc
          ε ^ 4 * (cCoeff A.1 * (dCoeff B'.1 - cCoeff A.1)) ≤ ε ^ 4 * (8 * Mbound d ^ 4) :=
            mul_le_mul_of_nonneg_left h3_b (by positivity)
          _ = 8 * (ε ^ 4 * Mbound d ^ 4) := by ring
          _ ≤ (8 / 1000 : ℝ) * ε ^ 2 := by linarith
      linarith
    · have hxA1 := (xr_tr_mbound (lvert_nonempty_set hd A')).1
      have hxB1 := (xr_tr_mbound (rvert_nonempty_set hd B)).1
      have hc1 := abs_le.mp (hcB A')
      have hd2 := abs_le.mp (hdB B)
      have hid : H (aPt d ε (.inr B)) (aPt d ε (.inl A')) =
          -1 / 2 - ε ^ 2 * XR B.1 * (XR A'.1 + XR B.1) +
            ε ^ 2 * (-dCoeff B.1 + (cCoeff A'.1 - dCoeff B.1) / 2) +
            ε ^ 4 * (dCoeff B.1 * (cCoeff A'.1 - dCoeff B.1)) := by
        simp only [H, aPt]; ring
      rw [hid]
      have h1 : 0 ≤ ε ^ 2 * XR B.1 * (XR A'.1 + XR B.1) := by
        have : 0 ≤ XR A'.1 := by linarith
        have : 0 ≤ XR B.1 := by linarith
        positivity
      have h2_b : -dCoeff B.1 + (cCoeff A'.1 - dCoeff B.1) / 2 ≤ 4 * Mbound d ^ 2 := by linarith
      have h2 : ε ^ 2 * (-dCoeff B.1 + (cCoeff A'.1 - dCoeff B.1) / 2) ≤ 4 / 1000 := by
        calc
          ε ^ 2 * (-dCoeff B.1 + (cCoeff A'.1 - dCoeff B.1) / 2) ≤ ε ^ 2 * (4 * Mbound d ^ 2) :=
            mul_le_mul_of_nonneg_left h2_b (sq_nonneg ε)
          _ = 4 * (ε ^ 2 * Mbound d ^ 2) := by ring
          _ ≤ 4 / 1000 := by linarith
      have h3_b : dCoeff B.1 * (cCoeff A'.1 - dCoeff B.1) ≤ 8 * Mbound d ^ 4 := by
        nlinarith only [hc1, hd2]
      have h3 : ε ^ 4 * (dCoeff B.1 * (cCoeff A'.1 - dCoeff B.1)) ≤ (8 / 1000 : ℝ) * ε ^ 2 := by
        calc
          ε ^ 4 * (dCoeff B.1 * (cCoeff A'.1 - dCoeff B.1)) ≤ ε ^ 4 * (8 * Mbound d ^ 4) :=
            mul_le_mul_of_nonneg_left h3_b (by positivity)
          _ = 8 * (ε ^ 4 * Mbound d ^ 4) := by ring
          _ ≤ (8 / 1000 : ℝ) * ε ^ 2 := by linarith
      linarith
    · have hne : B.1 ≠ B'.1 := fun h ↦ huv (congrArg Sum.inr (Subtype.ext h))
      obtain ⟨hX1, _, h50⟩ := lemma_3_1_real hne
      have hXsq : 1 ≤ (XR B'.1 - XR B.1) ^ 2 := by
        have := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |XR B'.1 - XR B.1| by simpa using hX1)
        linarith
      have hid : H (aPt d ε (.inr B)) (aPt d ε (.inr B')) =
          ε ^ 2 * (-(1 / 2 : ℝ) * (XR B'.1 - XR B.1) ^ 2 + (1 / 4 : ℝ) * (TR B'.1 - TR B.1)) +
            ε ^ 4 * (dCoeff B.1 * (dCoeff B'.1 - dCoeff B.1)) := by
        simp only [H, aPt, dCoeff]; ring
      rw [hid]
      have hTle : TR B'.1 - TR B.1 ≤ |TR B'.1 - TR B.1| := le_abs_self _
      have hlead : -(1 / 2 : ℝ) * (XR B'.1 - XR B.1) ^ 2 + (1 / 4 : ℝ) * (TR B'.1 - TR B.1) ≤
          -(1 / 27 : ℝ) := by linarith
      have hlead_mul : ε ^ 2 *
          (-(1 / 2 : ℝ) * (XR B'.1 - XR B.1) ^ 2 + (1 / 4 : ℝ) * (TR B'.1 - TR B.1)) ≤
          -(1 / 27 : ℝ) * ε ^ 2 := by
        calc
          ε ^ 2 * (-(1 / 2 : ℝ) * (XR B'.1 - XR B.1) ^ 2 + (1 / 4 : ℝ) * (TR B'.1 - TR B.1))
            ≤ ε ^ 2 * (-(1 / 27 : ℝ)) := mul_le_mul_of_nonneg_left hlead (sq_nonneg ε)
          _ = -(1 / 27 : ℝ) * ε ^ 2 := by ring
      have hd1 := abs_le.mp (hdB B)
      have hd2 := abs_le.mp (hdB B')
      have hprod : dCoeff B.1 * (dCoeff B'.1 - dCoeff B.1) ≤ 8 * Mbound d ^ 4 := by
        nlinarith only [hd1, hd2]
      have htail_mul : ε ^ 4 * (dCoeff B.1 * (dCoeff B'.1 - dCoeff B.1)) ≤ (8 / 1000 : ℝ) * ε ^ 2 := by
        calc
          ε ^ 4 * (dCoeff B.1 * (dCoeff B'.1 - dCoeff B.1)) ≤ ε ^ 4 * (8 * Mbound d ^ 4) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 8 * (ε ^ 4 * Mbound d ^ 4) := by ring
          _ ≤ (8 / 1000 : ℝ) * ε ^ 2 := by linarith
      linarith
  exact haH

lemma bPt_H_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {ρ : Vert d → ℝ} (hρ : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5)
    {u v : Vert d} (huv : u ≠ v) :
    H (bPt d ε ρ u) (bPt d ε ρ v) ≤ -(1 / 108 : ℝ) * ε ^ 2 := by
  obtain ⟨hε_sm, _, _, _, _, _, _, hε5_sm⟩ := eps_scale_bounds hd hε_pos hε_hi
  have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_sm]
  have haH : H (aPt d ε u) (aPt d ε v) ≤ -(1 / 54 : ℝ) * ε ^ 2 :=
    aPt_H_le hd hε_pos hε_hi huv
  have hbH_diff : H (bPt d ε ρ u) (bPt d ε ρ v) - (1 + ρ u) ^ 2 * H (aPt d ε u) (aPt d ε v) =
      (1 + ρ u) * (ρ v - ρ u) *
        ((aPt d ε u).re * (aPt d ε v).re + (aPt d ε u).im * (aPt d ε v).im) := by
    simp only [H, bPt]; ring
  obtain ⟨hρu0, hρu1⟩ := hρ u
  obtain ⟨hρv0, hρv1⟩ := hρ v
  obtain ⟨_, hau2⟩ := aPt_normSq_range hd hε_pos hε_hi u
  obtain ⟨_, hav2⟩ := aPt_normSq_range hd hε_pos hε_hi v
  have hdot_abs : |(aPt d ε u).re * (aPt d ε v).re + (aPt d ε u).im * (aPt d ε v).im| ≤ 1 :=
    normSq_le_one_dot_abs (by linarith) (by linarith)
  have h1_sq : (1 : ℝ) ≤ (1 + ρ u) ^ 2 := by nlinarith only [hρu0]
  have hε5_le1 : ε ^ 5 ≤ 1 := by linarith
  have h1_hi : 1 + ρ u ≤ 2 := by linarith
  have hρ_diff : |ρ v - ρ u| ≤ ε ^ 5 := by rw [abs_le]; constructor <;> linarith
  have hrem : (1 + ρ u) * (ρ v - ρ u) *
      ((aPt d ε u).re * (aPt d ε v).re + (aPt d ε u).im * (aPt d ε v).im) ≤ 2 * ε ^ 5 := by
    have hprod1 : |(1 + ρ u) * (ρ v - ρ u) *
        ((aPt d ε u).re * (aPt d ε v).re + (aPt d ε u).im * (aPt d ε v).im)| ≤ 2 * ε ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith)]
      have h12 : (1 + ρ u) * |ρ v - ρ u| ≤ 2 * ε ^ 5 := by
        have := mul_le_mul h1_hi hρ_diff (abs_nonneg _) (by norm_num)
        linarith
      have h13 := mul_le_mul h12 hdot_abs (abs_nonneg _) (by positivity)
      linarith
    exact le_trans (le_abs_self _) hprod1
  have hmain_neg : (1 + ρ u) ^ 2 * H (aPt d ε u) (aPt d ε v) ≤ -(1 / 54 : ℝ) * ε ^ 2 := by
    have hneg_pos : 0 ≤ -H (aPt d ε u) (aPt d ε v) := by
      have : -(1 / 54 : ℝ) * ε ^ 2 ≤ 0 := by nlinarith [sq_nonneg ε]
      linarith
    have := mul_le_mul_of_nonneg_right h1_sq hneg_pos
    linarith
  linarith

/-! ### Exact Edge Unit Rotation `wEdge` and Angle `θEdge` -/

def rBase (d : ℕ) (ε : ℝ) (v : Vert d) : ℝ :=
  √(Complex.normSq (aPt d ε v))

def rPert (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (v : Vert d) : ℝ :=
  (1 + ρ v) * rBase d ε v

def uDirL (d : ℕ) (ε : ℝ) (A : LVert d) : ℂ :=
  ⟨(aPt d ε (.inl A)).re / rBase d ε (.inl A), (aPt d ε (.inl A)).im / rBase d ε (.inl A)⟩

def uDirR (d : ℕ) (ε : ℝ) (B : RVert d) : ℂ :=
  ⟨-(aPt d ε (.inr B)).re / rBase d ε (.inr B), -(aPt d ε (.inr B)).im / rBase d ε (.inr B)⟩

def cZero (d : ℕ) (ε : ℝ) (e : Edge d) : ℝ :=
  (uDirL d ε e.1.1 * starRingEnd ℂ (uDirR d ε e.1.2)).re

def sZero (d : ℕ) (ε : ℝ) (e : Edge d) : ℝ :=
  (uDirL d ε e.1.1 * starRingEnd ℂ (uDirR d ε e.1.2)).im

def cEdge (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (e : Edge d) : ℝ :=
  let rA := rPert d ε ρ (.inl e.1.1)
  let rB := rPert d ε ρ (.inr e.1.2)
  (1 - rA ^ 2 - rB ^ 2) / (2 * rA * rB)

def θEdge (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (e : Edge d) : ℝ :=
  Real.arccos (cEdge d ε ρ e) - Real.arccos (cZero d ε e)

def wEdge (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (e : Edge d) : ℂ :=
  rot (θEdge d ε ρ e)

lemma aPt_edge_dist_identity {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (e : Edge d) :
    Complex.normSq (aPt d ε (.inl e.1.1) - aPt d ε (.inr e.1.2)) =
      1 + (ε ^ 4 / 4) * (XR e.1.1.1 + XR e.1.2.1) ^ 4 := by
  obtain ⟨j, hj, hB⟩ := edge_exists_insert hd e
  obtain ⟨_, hTsq⟩ := xz_tz_insert e.1.1.1 hj
  rw [← hB] at hTsq
  have hTB : TR e.1.2.1 = TR e.1.1.1 + (XR e.1.2.1 - XR e.1.1.1) ^ 2 := by linarith
  simp only [aPt, cCoeff, dCoeff, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hTB]
  ring

lemma uDir_and_cZero_props {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6)) (e : Edge d) :
    0 < rBase d ε (.inl e.1.1) ∧ rBase d ε (.inl e.1.1) ≤ 1 ∧
      0 < rBase d ε (.inr e.1.2) ∧ rBase d ε (.inr e.1.2) ≤ 1 ∧
      Complex.normSq (uDirL d ε e.1.1) = 1 ∧
      Complex.normSq (uDirR d ε e.1.2) = 1 ∧
      cZero d ε e ^ 2 + sZero d ε e ^ 2 = 1 ∧
      -1 ≤ cZero d ε e ∧ cZero d ε e ≤ 1 ∧
      sZero d ε e ≤ -(ε / 4) := by
  obtain ⟨hε_sm, hε_M4, _, hε2_M2, _, _, _, _⟩ := eps_scale_bounds hd hε_pos hε_hi
  obtain ⟨hcB, hdB⟩ := coeff_abs_bounds hd
  set A := e.1.1
  set B := e.1.2
  obtain ⟨haA_lo, haA_hi⟩ := aPt_normSq_range hd hε_pos hε_hi (.inl A)
  obtain ⟨haB_lo, haB_hi⟩ := aPt_normSq_range hd hε_pos hε_hi (.inr B)
  have hrA_pos : 0 < rBase d ε (.inl A) := Real.sqrt_pos.mpr (by linarith)
  have hrA_le1 : rBase d ε (.inl A) ≤ 1 := by
    unfold rBase; exact Real.sqrt_le_one.mpr (by linarith)
  have hrB_pos : 0 < rBase d ε (.inr B) := Real.sqrt_pos.mpr (by linarith)
  have hrB_le1 : rBase d ε (.inr B) ≤ 1 := by
    unfold rBase; exact Real.sqrt_le_one.mpr (by linarith)
  have hrA_sq : rBase d ε (.inl A) ^ 2 = Complex.normSq (aPt d ε (.inl A)) :=
    Real.sq_sqrt (by linarith)
  have hrB_sq : rBase d ε (.inr B) ^ 2 = Complex.normSq (aPt d ε (.inr B)) :=
    Real.sq_sqrt (by linarith)
  have huL : Complex.normSq (uDirL d ε A) = 1 := by
    unfold uDirL
    simp only [Complex.normSq_apply]
    have hne : rBase d ε (.inl A) ≠ 0 := ne_of_gt hrA_pos
    have hsq : (aPt d ε (.inl A)).re ^ 2 + (aPt d ε (.inl A)).im ^ 2 = rBase d ε (.inl A) ^ 2 := by
      rw [hrA_sq, Complex.normSq_apply]; ring
    field_simp
    linarith
  have huR : Complex.normSq (uDirR d ε B) = 1 := by
    unfold uDirR
    simp only [Complex.normSq_apply]
    have hne : rBase d ε (.inr B) ≠ 0 := ne_of_gt hrB_pos
    have hsq : (aPt d ε (.inr B)).re ^ 2 + (aPt d ε (.inr B)).im ^ 2 = rBase d ε (.inr B) ^ 2 := by
      rw [hrB_sq, Complex.normSq_apply]; ring
    field_simp
    linarith
  have hc0s0 : cZero d ε e ^ 2 + sZero d ε e ^ 2 = 1 := by
    have h1 : Complex.normSq (uDirL d ε A * starRingEnd ℂ (uDirR d ε B)) = 1 := by
      rw [Complex.normSq_mul, Complex.normSq_conj, huL, huR, mul_one]
    rw [Complex.normSq_apply] at h1
    unfold cZero sZero
    change (uDirL d ε A * starRingEnd ℂ (uDirR d ε B)).re ^ 2 +
      (uDirL d ε A * starRingEnd ℂ (uDirR d ε B)).im ^ 2 = 1
    simpa only [sq] using h1
  have hc0_rng : -1 ≤ cZero d ε e ∧ cZero d ε e ≤ 1 := by
    constructor <;>
      nlinarith only [hc0s0, sq_nonneg (cZero d ε e + 1), sq_nonneg (cZero d ε e - 1),
        sq_nonneg (sZero d ε e)]
  obtain ⟨j, hj, hBeq⟩ := edge_exists_insert hd e
  obtain ⟨hXins, _⟩ := xz_tz_insert A.1 hj
  have hXdiff_ge1 : 1 ≤ XR B.1 - XR A.1 := by
    change 1 ≤ XR e.1.2.1 - XR A.1
    rw [hBeq, hXins]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨hxA1, hxAM, _, _⟩ := xr_tr_mbound (lvert_nonempty_set hd A)
  obtain ⟨hxB1, hxBM, _, _⟩ := xr_tr_mbound (rvert_nonempty_set hd B)
  have hxA0 : 0 ≤ XR A.1 := by linarith
  have hxB0 : 0 ≤ XR B.1 := by linarith
  have hc1 := abs_le.mp (hcB A)
  have hd2 := abs_le.mp (hdB B)
  have hs0_neg : sZero d ε e ≤ -(ε / 4) := by
    have hrew : sZero d ε e =
        (-(ε / 2) * (XR B.1 - XR A.1) + ε ^ 3 * (XR B.1 * cCoeff A.1 + XR A.1 * dCoeff B.1)) /
          (rBase d ε (.inl A) * rBase d ε (.inr B)) := by
      unfold sZero uDirL uDirR
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, aPt]
      ring
    rw [hrew]
    have htail : XR B.1 * cCoeff A.1 + XR A.1 * dCoeff B.1 ≤ 4 * Mbound d ^ 3 := by
      have h1 : XR B.1 * cCoeff A.1 ≤ 2 * Mbound d ^ 3 := by
        calc
          XR B.1 * cCoeff A.1 ≤ XR B.1 * (2 * Mbound d ^ 2) :=
            mul_le_mul_of_nonneg_left hc1.2 hxB0
          _ ≤ Mbound d * (2 * Mbound d ^ 2) :=
            mul_le_mul_of_nonneg_right hxBM (by positivity)
          _ = 2 * Mbound d ^ 3 := by ring
      have h2 : XR A.1 * dCoeff B.1 ≤ 2 * Mbound d ^ 3 := by
        calc
          XR A.1 * dCoeff B.1 ≤ XR A.1 * (2 * Mbound d ^ 2) :=
            mul_le_mul_of_nonneg_left hd2.2 hxA0
          _ ≤ Mbound d * (2 * Mbound d ^ 2) :=
            mul_le_mul_of_nonneg_right hxAM (by positivity)
          _ = 2 * Mbound d ^ 3 := by ring
      linarith
    have hM_ge1 : (1 : ℝ) ≤ Mbound d := by linarith [mbound_ge_thousand hd]
    have hε_M3 : ε * Mbound d ^ 3 ≤ 1 / 1000 := by
      calc
        ε * Mbound d ^ 3 = (ε * Mbound d ^ 3) * 1 := (mul_one _).symm
        _ ≤ (ε * Mbound d ^ 3) * Mbound d :=
            mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
        _ = ε * Mbound d ^ 4 := by ring
        _ ≤ 1 / 1000 := hε_M4
    have hε3_M3 : ε ^ 3 * (XR B.1 * cCoeff A.1 + XR A.1 * dCoeff B.1) ≤ (4 / 1000 : ℝ) * ε := by
      have h1 := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ ε ^ 3)
      have h2 : ε ^ 3 * (4 * Mbound d ^ 3) = 4 * ((ε * Mbound d ^ 3) * ε ^ 2) := by ring
      have h3 : (ε * Mbound d ^ 3) * ε ≤ (1 / 1000 : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hε_M3 (le_of_lt hε_pos)
      have h4 : ε ^ 2 ≤ ε := by
        calc
          ε ^ 2 = ε * ε := sq ε
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1) (le_of_lt hε_pos)
          _ = ε := one_mul ε
      have h5 : (ε * Mbound d ^ 3) * ε ^ 2 ≤ (ε * Mbound d ^ 3) * ε :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    have hnum_le : -(ε / 2) * (XR B.1 - XR A.1) +
        ε ^ 3 * (XR B.1 * cCoeff A.1 + XR A.1 * dCoeff B.1) ≤ -(ε / 4) := by
      have := mul_le_mul_of_nonneg_left hXdiff_ge1 (by positivity : 0 ≤ ε / 2)
      linarith
    have hrprod_pos : 0 < rBase d ε (.inl A) * rBase d ε (.inr B) := by positivity
    have hrprod_le1 : rBase d ε (.inl A) * rBase d ε (.inr B) ≤ 1 := by
      calc
        rBase d ε (.inl A) * rBase d ε (.inr B) ≤ 1 * 1 :=
          mul_le_mul hrA_le1 hrB_le1 (le_of_lt hrB_pos) (by norm_num)
        _ = 1 := one_mul 1
    rw [div_le_iff₀ hrprod_pos]
    have hmul_neg : -(ε / 4) ≤ -(ε / 4) * (rBase d ε (.inl A) * rBase d ε (.inr B)) := by
      have := mul_le_mul_of_nonneg_left hrprod_le1 (by positivity : 0 ≤ ε / 4)
      linarith
    linarith
  exact ⟨hrA_pos, hrA_le1, hrB_pos, hrB_le1, huL, huR, hc0s0, hc0_rng.1, hc0_rng.2, hs0_neg⟩

set_option maxHeartbeats 800000 in
lemma edge_rotation_properties {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {ρ : Vert d → ℝ} (hρ : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5) (e : Edge d) :
    Complex.normSq (wEdge d ε ρ e) = 1 ∧
      Complex.normSq (bPt d ε ρ (.inl e.1.1) - bPt d ε ρ (.inr e.1.2) * wEdge d ε ρ e) = 1 ∧
      1 - cEdge d ε ρ e ≤ 40 * Mbound d * ε ^ 2 ∧
      1 - cZero d ε e ≤ 40 * Mbound d * ε ^ 2 ∧
      -1 < cEdge d ε ρ e ∧ cEdge d ε ρ e < 1 ∧
      √(Complex.normSq (wEdge d ε ρ e - 1)) ≤ 300 * Mbound d ^ 4 * ε ^ 3 := by
  obtain ⟨hε_sm, hε_M4, hε2_M4, _, hε2_M1, hε4_M4, hε3_2, hε5_sm⟩ := eps_scale_bounds hd hε_pos hε_hi
  have hM : (1000 : ℝ) ≤ Mbound d := mbound_ge_thousand hd
  have hM1 : (1 : ℝ) ≤ Mbound d := by linarith
  obtain ⟨hcB, hdB⟩ := coeff_abs_bounds hd
  set A := e.1.1
  set B := e.1.2
  obtain ⟨hrA0_pos, hrA0_le1, hrB0_pos, hrB0_le1, huL, huR, hc0s0, hc0_lo, hc0_hi, hs0_neg⟩ :=
    uDir_and_cZero_props hd hε_pos hε_hi e
  obtain ⟨j, hj, hBeq⟩ := edge_exists_insert hd e
  obtain ⟨hXdiff, hTdiff⟩ := xz_tz_insert A.1 hj
  rw [← hBeq] at hXdiff hTdiff
  have hTdiff_ge1 : 1 ≤ TR B.1 - TR A.1 := by
    have hx1 : 1 ≤ XR B.1 - XR A.1 := by rw [hXdiff]; exact one_le_pow₀ (by norm_num)
    rw [hTdiff]; nlinarith only [hx1]
  set rA := rPert d ε ρ (.inl A)
  set rB := rPert d ε ρ (.inr B)
  have hrA0_sq : rBase d ε (.inl A) ^ 2 = Complex.normSq (aPt d ε (.inl A)) :=
    Real.sq_sqrt (Complex.normSq_nonneg _)
  have hrB0_sq : rBase d ε (.inr B) ^ 2 = Complex.normSq (aPt d ε (.inr B)) :=
    Real.sq_sqrt (Complex.normSq_nonneg _)
  have hrA_sq : rA ^ 2 = Complex.normSq (bPt d ε ρ (.inl A)) := by
    simp only [rA, rPert]; rw [mul_pow, hrA0_sq, bPt_normSq]
  have hrB_sq : rB ^ 2 = Complex.normSq (bPt d ε ρ (.inr B)) := by
    simp only [rB, rPert]; rw [mul_pow, hrB0_sq, bPt_normSq]
  have hrA_nn : 0 ≤ rA := mul_nonneg (by linarith [(hρ (.inl A)).1]) (le_of_lt hrA0_pos)
  have hrB_nn : 0 ≤ rB := mul_nonneg (by linarith [(hρ (.inr B)).1]) (le_of_lt hrB0_pos)
  have hrA_rng := bPt_normSq_range hd hε_pos hε_hi hρ (.inl A)
  have hrB_rng := bPt_normSq_range hd hε_pos hε_hi hρ (.inr B)
  have hrA_lo : (1 / 3 : ℝ) ≤ rA := by
    rw [← hrA_sq] at hrA_rng; nlinarith only [hrA_rng, hrA_nn]
  have hrB_lo : (1 / 3 : ℝ) ≤ rB := by
    rw [← hrB_sq] at hrB_rng; nlinarith only [hrB_rng, hrB_nn]
  have h2rArB_lo : (2 / 9 : ℝ) ≤ 2 * rA * rB := by nlinarith only [hrA_lo, hrB_lo]
  -- Show 1 - cEdge^2 > 0
  obtain ⟨hxA1, hxA2, htA1, htA2⟩ := xr_tr_mbound (lvert_nonempty_set hd A)
  obtain ⟨hxB1, hxB2, htB1, htB2⟩ := xr_tr_mbound (rvert_nonempty_set hd B)
  have hxAM : 0 ≤ XR A.1 ∧ XR A.1 ≤ Mbound d := ⟨by linarith, hxA2⟩
  have hxBM : 0 ≤ XR B.1 ∧ XR B.1 ≤ Mbound d := ⟨by linarith, hxB2⟩
  have htAM : 0 ≤ TR A.1 ∧ TR A.1 ≤ Mbound d := ⟨by linarith, htA2⟩
  have htBM : 0 ≤ TR B.1 ∧ TR B.1 ≤ Mbound d := ⟨by linarith, htB2⟩
  have hc2_le : cCoeff A.1 ^ 2 ≤ 4 * Mbound d ^ 4 := by
    have hc1 := abs_le.mp (hcB A); nlinarith only [hc1]
  have hd2_le : dCoeff B.1 ^ 2 ≤ 4 * Mbound d ^ 4 := by
    have hd1 := abs_le.mp (hdB B); nlinarith only [hd1]
  have hc_eps4 : ε ^ 4 * cCoeff A.1 ^ 2 ≤ (4 / 1000 : ℝ) * ε ^ 2 := by
    calc
      ε ^ 4 * cCoeff A.1 ^ 2 ≤ ε ^ 4 * (4 * Mbound d ^ 4) :=
        mul_le_mul_of_nonneg_left hc2_le (by positivity)
      _ = 4 * (ε ^ 4 * Mbound d ^ 4) := by ring
      _ ≤ (4 / 1000 : ℝ) * ε ^ 2 := by linarith
  have hd_eps4 : ε ^ 4 * dCoeff B.1 ^ 2 ≤ (4 / 1000 : ℝ) * ε ^ 2 := by
    calc
      ε ^ 4 * dCoeff B.1 ^ 2 ≤ ε ^ 4 * (4 * Mbound d ^ 4) :=
        mul_le_mul_of_nonneg_left hd2_le (by positivity)
      _ = 4 * (ε ^ 4 * Mbound d ^ 4) := by ring
      _ ≤ (4 / 1000 : ℝ) * ε ^ 2 := by linarith
  have h4rArB : 0 < 4 * rA ^ 2 * rB ^ 2 - (1 - rA ^ 2 - rB ^ 2) ^ 2 := by
    set α0 := Complex.normSq (aPt d ε (.inl A))
    set β0 := Complex.normSq (aPt d ε (.inr B))
    have hα0_rng := aPt_normSq_range hd hε_pos hε_hi (.inl A)
    have hβ0_rng := aPt_normSq_range hd hε_pos hε_hi (.inr B)
    have hbase : (1 / 2 : ℝ) * ε ^ 2 ≤ 4 * α0 * β0 - (1 - α0 - β0) ^ 2 := by
      have hexp : 4 * α0 * β0 - (1 - α0 - β0) ^ 2 =
          ε ^ 2 * (TR B.1 - TR A.1) - ε ^ 4 * (TR B.1 + TR A.1) ^ 2 / 4 +
            2 * ε ^ 4 * cCoeff A.1 ^ 2 * (1 - α0 + β0) +
            2 * ε ^ 4 * dCoeff B.1 ^ 2 * (1 + α0 - β0) +
            (ε ^ 4 * cCoeff A.1 ^ 2 - ε ^ 4 * dCoeff B.1 ^ 2) ^ 2 := by
        simp only [α0, β0, aPt_normSq_L, aPt_normSq_R]; ring
      rw [hexp]
      have hT_le : (TR B.1 + TR A.1) ^ 2 ≤ 4 * Mbound d ^ 4 := by
        have hsum_le : 0 ≤ TR B.1 + TR A.1 ∧ TR B.1 + TR A.1 ≤ 2 * Mbound d :=
          ⟨by linarith only [htAM.1, htBM.1], by linarith only [htAM.2, htBM.2]⟩
        have h1 : (TR B.1 + TR A.1) ^ 2 ≤ 4 * Mbound d ^ 2 := by nlinarith only [hsum_le]
        have h2 : Mbound d ^ 2 ≤ Mbound d ^ 4 := by
          have hpow : Mbound d ^ 4 = Mbound d ^ 2 * Mbound d ^ 2 := by ring
          have hm2 : (1 : ℝ) ≤ Mbound d ^ 2 := one_le_pow₀ hM1
          nlinarith only [hpow, hm2]
        linarith only [h1, h2]
      have hTsum_sq : ε ^ 4 * (TR B.1 + TR A.1) ^ 2 ≤ (4 / 1000 : ℝ) * ε ^ 2 := by
        calc
          ε ^ 4 * (TR B.1 + TR A.1) ^ 2 ≤ ε ^ 4 * (4 * Mbound d ^ 4) :=
            mul_le_mul_of_nonneg_left hT_le (by positivity)
          _ = 4 * (ε ^ 4 * Mbound d ^ 4) := by ring
          _ ≤ (4 / 1000 : ℝ) * ε ^ 2 := by linarith only [hε4_M4]
      have hc_nn : 0 ≤ 2 * ε ^ 4 * cCoeff A.1 ^ 2 * (1 - α0 + β0) := by
        have : 0 ≤ 1 - α0 + β0 := by linarith only [hα0_rng.2, hβ0_rng.1]
        positivity
      have hd_nn : 0 ≤ 2 * ε ^ 4 * dCoeff B.1 ^ 2 * (1 + α0 - β0) := by
        have : 0 ≤ 1 + α0 - β0 := by linarith only [hα0_rng.1, hβ0_rng.2]
        positivity
      have hsq_nn : 0 ≤ (ε ^ 4 * cCoeff A.1 ^ 2 - ε ^ 4 * dCoeff B.1 ^ 2) ^ 2 := sq_nonneg _
      have hT1 : ε ^ 2 ≤ ε ^ 2 * (TR B.1 - TR A.1) := by
        simpa using mul_le_mul_of_nonneg_left hTdiff_ge1 (sq_nonneg ε)
      have hε2_pos : 0 < ε ^ 2 := by positivity
      linarith only [hTsum_sq, hc_nn, hd_nn, hsq_nn, hT1, hε2_pos]
    rw [hrA_sq, hrB_sq]
    set α1 := Complex.normSq (bPt d ε ρ (.inl A))
    set β1 := Complex.normSq (bPt d ε ρ (.inr B))
    have hdiff_poly : (4 * α1 * β1 - (1 - α1 - β1) ^ 2) - (4 * α0 * β0 - (1 - α0 - β0) ^ 2) =
        (α1 - α0) * (2 - α1 - α0 + β1 + β0) + (β1 - β0) * (2 + α1 + α0 - β1 - β0) := by ring
    have hα1_rng : 0 ≤ α1 ∧ α1 ≤ 1 := ⟨by linarith only [hrA_rng.1], by linarith only [hrA_rng.2]⟩
    have hβ1_rng : 0 ≤ β1 ∧ β1 ≤ 1 := ⟨by linarith only [hrB_rng.1], by linarith only [hrB_rng.2]⟩
    have h1_abs : |(α1 - α0) * (2 - α1 - α0 + β1 + β0)| ≤ 12 * ε ^ 5 := by
      rw [abs_mul]
      have ha : |α1 - α0| ≤ 3 * ε ^ 5 := bPt_sub_aPt_normSq hd hε_pos hε_hi hρ (.inl A)
      have hb : |2 - α1 - α0 + β1 + β0| ≤ 4 := by
        rw [abs_le]
        exact ⟨by linarith only [hα1_rng.2, hα0_rng.2, hβ1_rng.1, hβ0_rng.1],
               by linarith only [hα1_rng.1, hα0_rng.1, hβ1_rng.2, hβ0_rng.2]⟩
      have hmul := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      linarith only [hmul]
    have h2_abs : |(β1 - β0) * (2 + α1 + α0 - β1 - β0)| ≤ 12 * ε ^ 5 := by
      rw [abs_mul]
      have ha : |β1 - β0| ≤ 3 * ε ^ 5 := bPt_sub_aPt_normSq hd hε_pos hε_hi hρ (.inr B)
      have hb : |2 + α1 + α0 - β1 - β0| ≤ 4 := by
        rw [abs_le]
        exact ⟨by linarith only [hα1_rng.1, hα0_rng.1, hβ1_rng.2, hβ0_rng.2],
               by linarith only [hα1_rng.2, hα0_rng.2, hβ1_rng.1, hβ0_rng.1]⟩
      have hmul := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      linarith only [hmul]
    have h1_lo := (abs_le.mp h1_abs).1
    have h2_lo := (abs_le.mp h2_abs).1
    have hε2_pos : 0 < ε ^ 2 := by positivity
    linarith only [hbase, hdiff_poly, h1_lo, h2_lo, hε5_sm, hε2_pos]
  have hcEdge_sq_lt1 : cEdge d ε ρ e ^ 2 < 1 := by
    have hce : cEdge d ε ρ e ^ 2 = (1 - rA ^ 2 - rB ^ 2) ^ 2 / (2 * rA * rB) ^ 2 := by
      unfold cEdge; rw [div_pow]
    rw [hce, div_lt_one (by positivity)]
    have h2sq : (2 * rA * rB) ^ 2 = 4 * rA ^ 2 * rB ^ 2 := by ring
    linarith only [h4rArB, h2sq]
  have hcEdge_gt : -1 < cEdge d ε ρ e := by
    nlinarith only [hcEdge_sq_lt1, sq_nonneg (cEdge d ε ρ e + 1)]
  have hcEdge_lt : cEdge d ε ρ e < 1 := by
    nlinarith only [hcEdge_sq_lt1, sq_nonneg (cEdge d ε ρ e - 1)]
  have hce_rw : cEdge d ε ρ e = (1 - rA ^ 2 - rB ^ 2) / (2 * rA * rB) := rfl
  have hce_def : 2 * rA * rB * cEdge d ε ρ e = 1 - rA ^ 2 - rB ^ 2 := by
    rw [hce_rw]
    have hne : 2 * rA * rB ≠ 0 := by positivity
    field_simp
  -- Relate bPt to uDirL and uDirR
  have hbA_u : (bPt d ε ρ (.inl A)).re = rA * (uDirL d ε A).re ∧
      (bPt d ε ρ (.inl A)).im = rA * (uDirL d ε A).im := by
    simp only [bPt, uDirL, rA, rPert]
    have hne : rBase d ε (.inl A) ≠ 0 := ne_of_gt hrA0_pos
    constructor <;> field_simp
  have hbB_u : (bPt d ε ρ (.inr B)).re = -rB * (uDirR d ε B).re ∧
      (bPt d ε ρ (.inr B)).im = -rB * (uDirR d ε B).im := by
    simp only [bPt, uDirR, rB, rPert]
    have hne : rBase d ε (.inr B) ≠ 0 := ne_of_gt hrB0_pos
    constructor <;> field_simp
  have hs0_eq : sZero d ε e = -√(1 - cZero d ε e ^ 2) := by
    have h1 : 1 - cZero d ε e ^ 2 = sZero d ε e ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
    ring
  have hw_alg : wEdge d ε ρ e =
      (uDirL d ε A * starRingEnd ℂ (uDirR d ε B)) *
        ⟨cEdge d ε ρ e, √(1 - cEdge d ε ρ e ^ 2)⟩ := by
    unfold wEdge rot θEdge
    apply Complex.ext
    · rw [Complex.mul_re]
      change Real.cos (Real.arccos (cEdge d ε ρ e) - Real.arccos (cZero d ε e)) =
        cZero d ε e * cEdge d ε ρ e - sZero d ε e * √(1 - cEdge d ε ρ e ^ 2)
      rw [Real.cos_sub,
        Real.cos_arccos (le_of_lt hcEdge_gt) (le_of_lt hcEdge_lt),
        Real.cos_arccos hc0_lo hc0_hi,
        Real.sin_arccos, Real.sin_arccos, hs0_eq]
      ring
    · rw [Complex.mul_im]
      change Real.sin (Real.arccos (cEdge d ε ρ e) - Real.arccos (cZero d ε e)) =
        cZero d ε e * √(1 - cEdge d ε ρ e ^ 2) + sZero d ε e * cEdge d ε ρ e
      rw [Real.sin_sub,
        Real.cos_arccos (le_of_lt hcEdge_gt) (le_of_lt hcEdge_lt),
        Real.cos_arccos hc0_lo hc0_hi,
        Real.sin_arccos, Real.sin_arccos, hs0_eq]
      ring
  have hunit_dist :
      Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B) * wEdge d ε ρ e) = 1 := by
    have hbA_eq : bPt d ε ρ (.inl A) = ⟨rA, 0⟩ * uDirL d ε A := by
      apply Complex.ext <;> simp [hbA_u.1, hbA_u.2]
    have hbB_eq : bPt d ε ρ (.inr B) = ⟨-rB, 0⟩ * uDirR d ε B := by
      apply Complex.ext <;> simp [hbB_u.1, hbB_u.2]
    have huR_unit : (uDirR d ε B).re ^ 2 + (uDirR d ε B).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using huR
    have hmulR : uDirR d ε B * starRingEnd ℂ (uDirR d ε B) = 1 := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
        linarith [huR_unit]
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]; ring
    have hfactor : bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B) * wEdge d ε ρ e =
        uDirL d ε A * (⟨rA, 0⟩ + ⟨rB, 0⟩ * ⟨cEdge d ε ρ e, √(1 - cEdge d ε ρ e ^ 2)⟩) := by
      rw [hbA_eq, hbB_eq, hw_alg]
      have h1 : (⟨-rB, (0 : ℝ)⟩ : ℂ) * uDirR d ε B *
          (uDirL d ε A * (starRingEnd ℂ) (uDirR d ε B) *
            ⟨cEdge d ε ρ e, √(1 - cEdge d ε ρ e ^ 2)⟩) =
          uDirL d ε A * (uDirR d ε B * (starRingEnd ℂ) (uDirR d ε B)) *
            ((⟨-rB, (0 : ℝ)⟩ : ℂ) * ⟨cEdge d ε ρ e, √(1 - cEdge d ε ρ e ^ 2)⟩) := by ring
      rw [h1, hmulR, mul_one]
      have hneg : (⟨-rB, (0 : ℝ)⟩ : ℂ) = -⟨rB, (0 : ℝ)⟩ := by apply Complex.ext <;> simp
      rw [hneg]; ring
    rw [hfactor, Complex.normSq_mul, huL, one_mul]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    have hse_sq : √(1 - cEdge d ε ρ e ^ 2) * √(1 - cEdge d ε ρ e ^ 2) = 1 - cEdge d ε ρ e ^ 2 := by
      simpa [sq] using Real.sq_sqrt (by linarith only [hcEdge_sq_lt1] : 0 ≤ 1 - cEdge d ε ρ e ^ 2)
    calc
      (rA + (rB * cEdge d ε ρ e - 0 * √(1 - cEdge d ε ρ e ^ 2))) *
          (rA + (rB * cEdge d ε ρ e - 0 * √(1 - cEdge d ε ρ e ^ 2))) +
        (0 + (rB * √(1 - cEdge d ε ρ e ^ 2) + 0 * cEdge d ε ρ e)) *
          (0 + (rB * √(1 - cEdge d ε ρ e ^ 2) + 0 * cEdge d ε ρ e))
        = rA ^ 2 + 2 * rA * rB * cEdge d ε ρ e + rB ^ 2 * cEdge d ε ρ e ^ 2 +
            rB ^ 2 * (√(1 - cEdge d ε ρ e ^ 2) * √(1 - cEdge d ε ρ e ^ 2)) := by ring
      _ = rA ^ 2 + (1 - rA ^ 2 - rB ^ 2) + rB ^ 2 * cEdge d ε ρ e ^ 2 +
            rB ^ 2 * (1 - cEdge d ε ρ e ^ 2) := by rw [hce_def, hse_sq]
      _ = 1 := by ring
  -- Bound |cEdge - cZero|
  have huL_unit : (uDirL d ε A).re ^ 2 + (uDirL d ε A).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using huL
  have huR_unit : (uDirR d ε B).re ^ 2 + (uDirR d ε B).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using huR
  have hc0_formula : 2 * rA * rB * cZero d ε e =
      Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B)) - rA ^ 2 - rB ^ 2 := by
    unfold cZero
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, hbA_u.1, hbA_u.2, hbB_u.1, hbB_u.2]
    linear_combination -(rA ^ 2) * huL_unit - (rB ^ 2) * huR_unit
  have hb_dist_near1 :
      |Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B)) - 1| ≤ 8 * Mbound d ^ 4 * ε ^ 4 := by
    have ha_id := aPt_edge_dist_identity hd ε e
    change Complex.normSq (aPt d ε (.inl A) - aPt d ε (.inr B)) =
      1 + ε ^ 4 / 4 * (XR A.1 + XR B.1) ^ 4 at ha_id
    have hXsum : (XR A.1 + XR B.1) ^ 4 ≤ 16 * Mbound d ^ 4 := by
      have hsum_le : 0 ≤ XR A.1 + XR B.1 ∧ XR A.1 + XR B.1 ≤ 2 * Mbound d :=
        ⟨by linarith only [hxAM.1, hxBM.1], by linarith only [hxAM.2, hxBM.2]⟩
      have hsq : 0 ≤ (XR A.1 + XR B.1) ^ 2 ∧ (XR A.1 + XR B.1) ^ 2 ≤ 4 * Mbound d ^ 2 :=
        ⟨sq_nonneg _, by nlinarith only [hsum_le]⟩
      have hp4 : (XR A.1 + XR B.1) ^ 4 = (XR A.1 + XR B.1) ^ 2 * (XR A.1 + XR B.1) ^ 2 := by ring
      have hm4 : 16 * Mbound d ^ 4 = (4 * Mbound d ^ 2) * (4 * Mbound d ^ 2) := by ring
      nlinarith only [hsq, hp4, hm4]
    obtain ⟨hρA0, hρA1⟩ := hρ (.inl A)
    obtain ⟨hρB0, hρB1⟩ := hρ (.inr B)
    have hdiff_ab : Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B)) -
        Complex.normSq (aPt d ε (.inl A) - aPt d ε (.inr B)) =
        (2 * ρ (.inl A) + ρ (.inl A) ^ 2) * Complex.normSq (aPt d ε (.inl A)) +
          (2 * ρ (.inr B) + ρ (.inr B) ^ 2) * Complex.normSq (aPt d ε (.inr B)) -
          2 * (ρ (.inl A) + ρ (.inr B) + ρ (.inl A) * ρ (.inr B)) *
            ((aPt d ε (.inl A)).re * (aPt d ε (.inr B)).re +
              (aPt d ε (.inl A)).im * (aPt d ε (.inr B)).im) := by
      simp only [bPt, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    have haA_sq : Complex.normSq (aPt d ε (.inl A)) ≤ 1 := by
      linarith [(aPt_normSq_range hd hε_pos hε_hi (.inl A)).2]
    have haB_sq : Complex.normSq (aPt d ε (.inr B)) ≤ 1 := by
      linarith [(aPt_normSq_range hd hε_pos hε_hi (.inr B)).2]
    have hdot_ab : |(aPt d ε (.inl A)).re * (aPt d ε (.inr B)).re +
        (aPt d ε (.inl A)).im * (aPt d ε (.inr B)).im| ≤ 1 :=
      normSq_le_one_dot_abs haA_sq haB_sq
    have hε5_4 : ε ^ 5 ≤ ε ^ 4 := by
      have h54 : ε ^ 5 = ε ^ 4 * ε := by ring
      have hp4 : 0 < ε ^ 4 := pow_pos hε_pos 4
      nlinarith only [h54, hp4, hε_sm]
    have hε5_le1 : ε ^ 5 ≤ 1 := by
      have hp2 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_sm]
      linarith only [hε5_sm, hp2]
    have hρA_2 : 0 ≤ 2 * ρ (.inl A) + ρ (.inl A) ^ 2 ∧ 2 * ρ (.inl A) + ρ (.inl A) ^ 2 ≤ 3 * ε ^ 5 :=
      ⟨by positivity, by nlinarith only [hρA0, hρA1, hε5_le1]⟩
    have hρB_2 : 0 ≤ 2 * ρ (.inr B) + ρ (.inr B) ^ 2 ∧ 2 * ρ (.inr B) + ρ (.inr B) ^ 2 ≤ 3 * ε ^ 5 :=
      ⟨by positivity, by nlinarith only [hρB0, hρB1, hε5_le1]⟩
    have hρAB : 0 ≤ ρ (.inl A) + ρ (.inr B) + ρ (.inl A) * ρ (.inr B) ∧
        ρ (.inl A) + ρ (.inr B) + ρ (.inl A) * ρ (.inr B) ≤ 3 * ε ^ 5 :=
      ⟨by positivity, by nlinarith only [hρA0, hρA1, hρB0, hρB1, hε5_le1]⟩
    have hM4_ge1 : (1 : ℝ) ≤ Mbound d ^ 4 := one_le_pow₀ hM1
    have hd1 := abs_le.mp hdot_ab
    have haA_nn := Complex.normSq_nonneg (aPt d ε (.inl A))
    have haB_nn := Complex.normSq_nonneg (aPt d ε (.inr B))
    have hpert12 : |Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B)) -
        Complex.normSq (aPt d ε (.inl A) - aPt d ε (.inr B))| ≤ 12 * ε ^ 5 := by
      rw [hdiff_ab, abs_le]
      constructor <;>
        nlinarith only [hρA_2, hρB_2, hρAB, hd1, haA_nn, haA_sq, haB_nn, haB_sq]
    have hp := abs_le.mp hpert12
    have hε4_pos : 0 ≤ ε ^ 4 := by positivity
    have hX4_nn : 0 ≤ (XR A.1 + XR B.1) ^ 4 := by positivity
    have h12_le : 12 * ε ^ 5 ≤ 4 * Mbound d ^ 4 * ε ^ 4 := by
      calc
        12 * ε ^ 5 = (12 * ε) * ε ^ 4 := by ring
        _ ≤ (4 * 1) * ε ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hε_sm]) hε4_pos
        _ ≤ (4 * Mbound d ^ 4) * ε ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith only [hM4_ge1]) hε4_pos
        _ = 4 * Mbound d ^ 4 * ε ^ 4 := by ring
    have h4_le : ε ^ 4 / 4 * (XR A.1 + XR B.1) ^ 4 ≤ 4 * Mbound d ^ 4 * ε ^ 4 := by
      have := mul_le_mul_of_nonneg_left hXsum (by positivity : 0 ≤ ε ^ 4 / 4)
      linarith only [this]
    have h4_nn : 0 ≤ ε ^ 4 / 4 * (XR A.1 + XR B.1) ^ 4 := by positivity
    have hMe4_nn : 0 ≤ Mbound d ^ 4 * ε ^ 4 := by positivity
    rw [abs_le]
    constructor
    · linarith only [ha_id, hp.1, h12_le, h4_nn, hMe4_nn]
    · linarith only [ha_id, hp.2, h4_le, h12_le]
  have hce_c0_diff : |cEdge d ε ρ e - cZero d ε e| ≤ 36 * Mbound d ^ 4 * ε ^ 4 := by
    have hdiff_eq : cEdge d ε ρ e - cZero d ε e =
        (1 - Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B))) / (2 * rA * rB) := by
      have hne : 2 * rA * rB ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      calc
        2 * rA * rB * (cEdge d ε ρ e - cZero d ε e) =
            2 * rA * rB * cEdge d ε ρ e - 2 * rA * rB * cZero d ε e := by ring
        _ = (1 - rA ^ 2 - rB ^ 2) -
              (Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B)) - rA ^ 2 - rB ^ 2) := by
            rw [hce_def, hc0_formula]
        _ = 2 * rA * rB *
              ((1 - Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B))) / (2 * rA * rB)) := by
            field_simp; ring
    rw [hdiff_eq, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < 2 * rA * rB)]
    rw [div_le_iff₀ (by positivity)]
    have habs_nn : 0 ≤ |Complex.normSq (bPt d ε ρ (.inl A) - bPt d ε ρ (.inr B)) - 1| := abs_nonneg _
    have hM4e4_nn : 0 ≤ 36 * Mbound d ^ 4 * ε ^ 4 := by positivity
    nlinarith only [hb_dist_near1, h2rArB_lo, habs_nn, hM4e4_nn]
  -- Bound 1 - cEdge <= 25 * M * ε^2 and 1 - cZero <= 40 * M * ε^2
  have hce25 : 1 - cEdge d ε ρ e ≤ 25 * Mbound d * ε ^ 2 := by
    have h1 : 1 - cEdge d ε ρ e = ((rA + rB) ^ 2 - 1) / (2 * rA * rB) := by
      rw [hce_rw]
      have hne : 2 * rA * rB ≠ 0 := by positivity
      field_simp; ring
    rw [h1, div_le_iff₀ (by positivity)]
    have hsum_sq : (rA + rB) ^ 2 ≤ 2 * (rA ^ 2 + rB ^ 2) := by
      nlinarith only [sq_nonneg (rA - rB)]
    have hδA := (abs_le.mp (bPt_sub_aPt_normSq hd hε_pos hε_hi hρ (.inl A))).2
    have hδB := (abs_le.mp (bPt_sub_aPt_normSq hd hε_pos hε_hi hρ (.inr B))).2
    have haA_hi : Complex.normSq (aPt d ε (.inl A)) ≤ 1 / 4 + (4 / 1000 : ℝ) * ε ^ 2 := by
      rw [aPt_normSq_L]
      have hT : 0 ≤ ε ^ 2 * TR A.1 := mul_nonneg (sq_nonneg ε) htAM.1
      linarith only [hc_eps4, hT]
    have haB_hi : Complex.normSq (aPt d ε (.inr B)) ≤
        1 / 4 + Mbound d * ε ^ 2 / 2 + (4 / 1000 : ℝ) * ε ^ 2 := by
      rw [aPt_normSq_R]
      have hT : ε ^ 2 * TR B.1 ≤ Mbound d * ε ^ 2 := by
        calc
          ε ^ 2 * TR B.1 ≤ ε ^ 2 * Mbound d := mul_le_mul_of_nonneg_left htBM.2 (sq_nonneg ε)
          _ = Mbound d * ε ^ 2 := mul_comm _ _
      linarith only [hd_eps4, hT]
    have hMe2_nn : 0 ≤ Mbound d * ε ^ 2 := mul_nonneg (by linarith only [hM1]) (sq_nonneg ε)
    have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hr_sum : rA ^ 2 + rB ^ 2 ≤ 1 / 2 + 2 * Mbound d * ε ^ 2 := by
      rw [hrA_sq, hrB_sq]
      have heM : ε ^ 2 ≤ Mbound d * ε ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hM1 (sq_nonneg ε)
      linarith only [hδA, hδB, haA_hi, haB_hi, heM, hε5_sm, hMe2_nn, hε2_nn]
    have h25_nn : 0 ≤ 25 * Mbound d * ε ^ 2 := by linarith only [hMe2_nn]
    have hmul := mul_le_mul_of_nonneg_left h2rArB_lo h25_nn
    linarith only [hsum_sq, hr_sum, hmul, hMe2_nn]
  have hMe2_nn : 0 ≤ Mbound d * ε ^ 2 := mul_nonneg (by linarith only [hM1]) (sq_nonneg ε)
  have h1_sub_ce : 1 - cEdge d ε ρ e ≤ 40 * Mbound d * ε ^ 2 := by
    linarith only [hce25, hMe2_nn]
  have h1_sub_c0 : 1 - cZero d ε e ≤ 40 * Mbound d * ε ^ 2 := by
    have hdiff := abs_le.mp hce_c0_diff
    have h36 : 36 * Mbound d ^ 4 * ε ^ 4 ≤ Mbound d * ε ^ 2 := by
      have h1 : 36 * Mbound d ^ 4 * ε ^ 4 = 36 * (ε ^ 4 * Mbound d ^ 4) := by ring
      have h2 : ε ^ 2 ≤ Mbound d * ε ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hM1 (sq_nonneg ε)
      have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith only [h1, hε4_M4, h2, hε2_nn]
    linarith only [hce25, hdiff.2, h36, hMe2_nn]
  -- Bound |wEdge - 1| <= 300 * M^4 * ε^3
  have hwm1 : √(Complex.normSq (wEdge d ε ρ e - 1)) ≤ 300 * Mbound d ^ 4 * ε ^ 3 := by
    have hpu_normSq : Complex.normSq (uDirL d ε A * starRingEnd ℂ (uDirR d ε B)) = 1 := by
      rw [Complex.normSq_mul, Complex.normSq_conj, huL, huR, mul_one]
    have h1_c0_nn : 0 ≤ 1 - cZero d ε e ^ 2 := by
      have := sq_nonneg (sZero d ε e)
      linarith only [hc0s0, this]
    have hpu_inv : (uDirL d ε A * starRingEnd ℂ (uDirR d ε B)) *
        ⟨cZero d ε e, √(1 - cZero d ε e ^ 2)⟩ = 1 := by
      apply Complex.ext
      · rw [Complex.mul_re, Complex.one_re]
        change cZero d ε e * cZero d ε e - sZero d ε e * √(1 - cZero d ε e ^ 2) = 1
        rw [hs0_eq]
        have hsq := Real.sq_sqrt h1_c0_nn
        nlinarith only [hsq]
      · rw [Complex.mul_im, Complex.one_im]
        change cZero d ε e * √(1 - cZero d ε e ^ 2) + sZero d ε e * cZero d ε e = 0
        rw [hs0_eq]; ring
    have hw_sub : wEdge d ε ρ e - 1 =
        (uDirL d ε A * starRingEnd ℂ (uDirR d ε B)) *
          (⟨cEdge d ε ρ e, √(1 - cEdge d ε ρ e ^ 2)⟩ - ⟨cZero d ε e, √(1 - cZero d ε e ^ 2)⟩) := by
      rw [hw_alg, mul_sub, hpu_inv]
    rw [hw_sub, Complex.normSq_mul, hpu_normSq, one_mul]
    set se := √(1 - cEdge d ε ρ e ^ 2)
    set s0p := √(1 - cZero d ε e ^ 2)
    have hs0p_lo : ε / 4 ≤ s0p := by linarith only [hs0_eq, hs0_neg]
    have hse_nn : 0 ≤ se := Real.sqrt_nonneg _
    have hs_diff : |se - s0p| ≤ 288 * Mbound d ^ 4 * ε ^ 3 := by
      have hrat : (se - s0p) * (se + s0p) =
          (cZero d ε e + cEdge d ε ρ e) * (cZero d ε e - cEdge d ε ρ e) := by
        have h1 : se ^ 2 = 1 - cEdge d ε ρ e ^ 2 :=
          Real.sq_sqrt (by linarith only [hcEdge_sq_lt1])
        have h2 : s0p ^ 2 = 1 - cZero d ε e ^ 2 := Real.sq_sqrt h1_c0_nn
        nlinarith only [h1, h2]
      have hdenom_lo : ε / 4 ≤ se + s0p := by linarith only [hs0p_lo, hse_nn]
      have hsum_c : |cZero d ε e + cEdge d ε ρ e| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith only [hc0_lo, hcEdge_gt], by linarith only [hc0_hi, hcEdge_lt]⟩
      have hprod_abs : |se - s0p| * (ε / 4) ≤ 2 * (36 * Mbound d ^ 4 * ε ^ 4) := by
        calc
          |se - s0p| * (ε / 4) ≤ |se - s0p| * |se + s0p| := by
            rw [abs_of_pos (by linarith only [hdenom_lo, hε_pos] : 0 < se + s0p)]
            exact mul_le_mul_of_nonneg_left hdenom_lo (abs_nonneg _)
          _ = |(se - s0p) * (se + s0p)| := (abs_mul _ _).symm
          _ = |(cZero d ε e + cEdge d ε ρ e) * (cZero d ε e - cEdge d ε ρ e)| := by rw [hrat]
          _ = |cZero d ε e + cEdge d ε ρ e| * |cEdge d ε ρ e - cZero d ε e| := by
            rw [abs_mul, abs_sub_comm]
          _ ≤ 2 * (36 * Mbound d ^ 4 * ε ^ 4) :=
            mul_le_mul hsum_c hce_c0_diff (abs_nonneg _) (by norm_num)
      have hε4_div : 2 * (36 * Mbound d ^ 4 * ε ^ 4) = (288 * Mbound d ^ 4 * ε ^ 3) * (ε / 4) := by
        ring
      rw [hε4_div] at hprod_abs
      exact le_of_mul_le_mul_right hprod_abs (by positivity : 0 < ε / 4)
    have hnorm_le : Complex.normSq
        (⟨cEdge d ε ρ e, se⟩ - (⟨cZero d ε e, s0p⟩ : ℂ)) ≤ (300 * Mbound d ^ 4 * ε ^ 3) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have hc_le : |cEdge d ε ρ e - cZero d ε e| ≤ 36 * Mbound d ^ 4 * ε ^ 3 := by
        have he43 : ε ^ 4 ≤ ε ^ 3 := by
          have h43 : ε ^ 4 = ε ^ 3 * ε := by ring
          have hp3 : 0 < ε ^ 3 := pow_pos hε_pos 3
          nlinarith only [h43, hp3, hε_sm]
        have hm4 : 0 ≤ 36 * Mbound d ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left he43 hm4
        linarith only [hce_c0_diff, this]
      have hc_sq : (cEdge d ε ρ e - cZero d ε e) ^ 2 ≤ (36 * Mbound d ^ 4 * ε ^ 3) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 36 * Mbound d ^ 4 * ε ^ 3)]
        exact hc_le
      have hs_sq : (se - s0p) ^ 2 ≤ (288 * Mbound d ^ 4 * ε ^ 3) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 288 * Mbound d ^ 4 * ε ^ 3)]
        exact hs_diff
      have h300 : (36 * Mbound d ^ 4 * ε ^ 3) ^ 2 + (288 * Mbound d ^ 4 * ε ^ 3) ^ 2 ≤
          (300 * Mbound d ^ 4 * ε ^ 3) ^ 2 := by
        have : (300 * Mbound d ^ 4 * ε ^ 3) ^ 2 -
            ((36 * Mbound d ^ 4 * ε ^ 3) ^ 2 + (288 * Mbound d ^ 4 * ε ^ 3) ^ 2) =
            5760 * (Mbound d ^ 4 * ε ^ 3) ^ 2 := by ring
        have hnn : 0 ≤ (Mbound d ^ 4 * ε ^ 3) ^ 2 := sq_nonneg _
        linarith only [this, hnn]
      have hsq_def1 : (cEdge d ε ρ e - cZero d ε e) * (cEdge d ε ρ e - cZero d ε e) =
          (cEdge d ε ρ e - cZero d ε e) ^ 2 := (sq _).symm
      have hsq_def2 : (se - s0p) * (se - s0p) = (se - s0p) ^ 2 := (sq _).symm
      linarith only [hc_sq, hs_sq, h300, hsq_def1, hsq_def2]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hnorm_le⟩
  exact ⟨rot_normSq _, hunit_dist, h1_sub_ce, h1_sub_c0, hcEdge_gt, hcEdge_lt, hwm1⟩

/-! ## Section 6: 6-Point Algebraic Non-Separability and Nested-Box Distinctness of `W(ρ, a)` -/

private def cFun (x y : ℝ) : ℝ :=
  (1 - x ^ 2 - y ^ 2) / (2 * x * y)

lemma arccos_cFun_not_separable {x₀ x₂ y₀ y₁ : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ < x₂) (hy₀ : 0 < y₀) (hy : y₀ < y₁)
    (hc : ∀ x ∈ ({x₀, (x₀ + x₂) / 2, x₂} : Set ℝ), ∀ y ∈ ({y₀, y₁} : Set ℝ),
      -1 ≤ cFun x y ∧ cFun x y ≤ 1) :
    ¬ (Real.arccos (cFun ((x₀ + x₂) / 2) y₁) - Real.arccos (cFun ((x₀ + x₂) / 2) y₀) =
        Real.arccos (cFun x₀ y₁) - Real.arccos (cFun x₀ y₀) ∧
       Real.arccos (cFun x₂ y₁) - Real.arccos (cFun x₂ y₀) =
        Real.arccos (cFun x₀ y₁) - Real.arccos (cFun x₀ y₀)) := by
  rintro ⟨h1, h2⟩
  have hy₁ : 0 < y₁ := lt_trans hy₀ hy
  set x₁ := (x₀ + x₂) / 2
  set γ := Real.arccos (cFun x₀ y₁) - Real.arccos (cFun x₀ y₀)
  have hpoly : ∀ x ∈ ({x₀, x₁, x₂} : Set ℝ), 0 < x →
      (y₀ ^ 2 + y₁ ^ 2 - 2 * Real.cos γ * y₀ * y₁) * (x ^ 2) ^ 2 +
        (-2 * y₀ ^ 2 * (1 - y₁ ^ 2) - 2 * y₁ ^ 2 * (1 - y₀ ^ 2) +
          2 * Real.cos γ * y₀ * y₁ * (2 - y₀ ^ 2 - y₁ ^ 2) -
          4 * y₀ ^ 2 * y₁ ^ 2 * (1 - Real.cos γ ^ 2)) * (x ^ 2) +
        (y₀ ^ 2 * (1 - y₁ ^ 2) ^ 2 + y₁ ^ 2 * (1 - y₀ ^ 2) ^ 2 -
          2 * Real.cos γ * y₀ * y₁ * (1 - y₁ ^ 2) * (1 - y₀ ^ 2)) = 0 := by
    intro x hx_mem hx_pos
    have hγx : Real.arccos (cFun x y₁) - Real.arccos (cFun x y₀) = γ := by
      rcases hx_mem with rfl | rfl | rfl
      · rfl
      · exact h1
      · exact h2
    obtain ⟨hc1_lo, hc1_hi⟩ := hc x hx_mem y₁ (by simp)
    obtain ⟨hc0_lo, hc0_hi⟩ := hc x hx_mem y₀ (by simp)
    have hcos : Real.cos γ =
        cFun x y₁ * cFun x y₀ + √(1 - cFun x y₁ ^ 2) * √(1 - cFun x y₀ ^ 2) := by
      rw [← hγx, Real.cos_sub,
        Real.cos_arccos hc1_lo hc1_hi, Real.cos_arccos hc0_lo hc0_hi,
        Real.sin_arccos, Real.sin_arccos]
    have hsq : (Real.cos γ - cFun x y₁ * cFun x y₀) ^ 2 =
        (1 - cFun x y₁ ^ 2) * (1 - cFun x y₀ ^ 2) := by
      have hdiff : Real.cos γ - cFun x y₁ * cFun x y₀ =
          √(1 - cFun x y₁ ^ 2) * √(1 - cFun x y₀ ^ 2) := by linarith
      rw [hdiff, mul_pow,
        Real.sq_sqrt (by nlinarith : 0 ≤ 1 - cFun x y₁ ^ 2),
        Real.sq_sqrt (by nlinarith : 0 ≤ 1 - cFun x y₀ ^ 2)]
    have hmul : 4 * x ^ 2 * y₀ ^ 2 * y₁ ^ 2 *
        ((Real.cos γ - cFun x y₁ * cFun x y₀) ^ 2 - (1 - cFun x y₁ ^ 2) * (1 - cFun x y₀ ^ 2)) = 0 := by
      rw [sub_eq_zero.mpr hsq, mul_zero]
    have hident :
        (y₀ ^ 2 + y₁ ^ 2 - 2 * Real.cos γ * y₀ * y₁) * (x ^ 2) ^ 2 +
          (-2 * y₀ ^ 2 * (1 - y₁ ^ 2) - 2 * y₁ ^ 2 * (1 - y₀ ^ 2) +
            2 * Real.cos γ * y₀ * y₁ * (2 - y₀ ^ 2 - y₁ ^ 2) -
            4 * y₀ ^ 2 * y₁ ^ 2 * (1 - Real.cos γ ^ 2)) * (x ^ 2) +
          (y₀ ^ 2 * (1 - y₁ ^ 2) ^ 2 + y₁ ^ 2 * (1 - y₀ ^ 2) ^ 2 -
            2 * Real.cos γ * y₀ * y₁ * (1 - y₁ ^ 2) * (1 - y₀ ^ 2)) =
        4 * x ^ 2 * y₀ ^ 2 * y₁ ^ 2 *
          ((Real.cos γ - cFun x y₁ * cFun x y₀) ^ 2 -
            (1 - cFun x y₁ ^ 2) * (1 - cFun x y₀ ^ 2)) := by
      have hc1_eq : cFun x y₁ = (1 - x ^ 2 - y₁ ^ 2) / (2 * x * y₁) := rfl
      have hc0_eq : cFun x y₀ = (1 - x ^ 2 - y₀ ^ 2) / (2 * x * y₀) := rfl
      rw [hc1_eq, hc0_eq]
      have hxne : x ≠ 0 := ne_of_gt hx_pos
      have hy0ne : y₀ ≠ 0 := ne_of_gt hy₀
      have hy1ne : y₁ ≠ 0 := ne_of_gt hy₁
      field_simp
      ring
    rw [hident, hmul]
  set A₂ := y₀ ^ 2 + y₁ ^ 2 - 2 * Real.cos γ * y₀ * y₁
  set A₁ := -2 * y₀ ^ 2 * (1 - y₁ ^ 2) - 2 * y₁ ^ 2 * (1 - y₀ ^ 2) +
    2 * Real.cos γ * y₀ * y₁ * (2 - y₀ ^ 2 - y₁ ^ 2) -
    4 * y₀ ^ 2 * y₁ ^ 2 * (1 - Real.cos γ ^ 2)
  set A₀ := y₀ ^ 2 * (1 - y₁ ^ 2) ^ 2 + y₁ ^ 2 * (1 - y₀ ^ 2) ^ 2 -
    2 * Real.cos γ * y₀ * y₁ * (1 - y₁ ^ 2) * (1 - y₀ ^ 2)
  have hx₁_pos : 0 < x₁ := by simp only [x₁]; linarith
  have hx₂_pos : 0 < x₂ := lt_trans hx₀ hx
  have hp0 : A₂ * (x₀ ^ 2) ^ 2 + A₁ * (x₀ ^ 2) + A₀ = 0 := hpoly x₀ (by simp) hx₀
  have hp1 : A₂ * (x₁ ^ 2) ^ 2 + A₁ * (x₁ ^ 2) + A₀ = 0 := hpoly x₁ (by simp) hx₁_pos
  have hp2 : A₂ * (x₂ ^ 2) ^ 2 + A₁ * (x₂ ^ 2) + A₀ = 0 := hpoly x₂ (by simp) hx₂_pos
  set u₀ := x₀ ^ 2
  set u₁ := x₁ ^ 2
  set u₂ := x₂ ^ 2
  have hu01 : u₀ < u₁ := by
    have : x₀ < x₁ := by simp only [x₁]; linarith
    nlinarith
  have hu12 : u₁ < u₂ := by
    have : x₁ < x₂ := by simp only [x₁]; linarith
    nlinarith
  have hlagrange : (u₁ - u₀) * (u₂ - u₀) * (u₂ - u₁) * A₂ =
      (u₂ - u₁) * (A₂ * u₀ ^ 2 + A₁ * u₀ + A₀) -
        (u₂ - u₀) * (A₂ * u₁ ^ 2 + A₁ * u₁ + A₀) +
        (u₁ - u₀) * (A₂ * u₂ ^ 2 + A₁ * u₂ + A₀) := by ring
  rw [hp0, hp1, hp2] at hlagrange
  have hA2_zero : A₂ = 0 := by
    have hprod_pos : 0 < (u₁ - u₀) * (u₂ - u₀) * (u₂ - u₁) := by
      have : u₀ < u₂ := lt_trans hu01 hu12
      positivity
    nlinarith
  have hcos_nn : 0 ≤ 1 - Real.cos γ := sub_nonneg.mpr (Real.cos_le_one γ)
  have hy_sq_pos : 0 < (y₁ - y₀) ^ 2 := sq_pos_of_pos (sub_pos.mpr hy)
  have hterm_nn : 0 ≤ 2 * y₀ * y₁ * (1 - Real.cos γ) := by positivity
  have hA2_pos : 0 < A₂ := by
    have : A₂ = (y₁ - y₀) ^ 2 + 2 * y₀ * y₁ * (1 - Real.cos γ) := by simp only [A₂]; ring
    linarith
  linarith

private def setAB {d : ℕ} (base : Vert d → ℝ) (A : LVert d) (B : RVert d) (s t : ℝ) : Vert d → ℝ :=
  Function.update (Function.update base (.inl A) s) (.inr B) t

lemma sum_theta_not_zero_on_box {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {c : Edge d → ℤ} {e₀ : Edge d} (hc₀ : c e₀ ≠ 0)
    {l u : Vert d → ℝ}
    (hbox : ∀ v, 0 ≤ l v ∧ l v < u v ∧ u v ≤ ε ^ 5) :
    ∃ ρ : Vert d → ℝ, (∀ v, l v ≤ ρ v ∧ ρ v ≤ u v) ∧
      ∑ e : Edge d, (c e : ℝ) * θEdge d ε ρ e ≠ 0 := by
  by_contra hall
  have hall' : ∀ ρ : Vert d → ℝ, (∀ v, l v ≤ ρ v ∧ ρ v ≤ u v) →
      ∑ e : Edge d, (c e : ℝ) * θEdge d ε ρ e = 0 := by
    intro ρ hρ_box
    by_contra hnz
    exact hall ⟨ρ, hρ_box, hnz⟩
  set A := e₀.1.1
  set B := e₀.1.2
  let s₀ := l (.inl A)
  let s₁ := (l (.inl A) + u (.inl A)) / 2
  let s₂ := u (.inl A)
  let t₀ := l (.inr B)
  let t₁ := u (.inr B)
  have hin_box : ∀ s ∈ ({s₀, s₁, s₂} : Set ℝ), ∀ t ∈ ({t₀, t₁} : Set ℝ),
      ∀ v, l v ≤ setAB l A B s t v ∧ setAB l A B s t v ≤ u v := by
    intro s hs t ht v
    unfold setAB
    by_cases hvB : v = .inr B
    · rw [hvB, Function.update_self]
      rcases ht with rfl | rfl
      · exact ⟨le_refl _, le_of_lt (hbox _).2.1⟩
      · exact ⟨le_of_lt (hbox _).2.1, le_refl _⟩
    · rw [Function.update_of_ne hvB]
      by_cases hvA : v = .inl A
      · rw [hvA, Function.update_self]
        have hlt := (hbox (.inl A)).2.1
        rcases hs with rfl | rfl | rfl
        · exact ⟨le_refl _, le_of_lt hlt⟩
        · constructor <;> simp only [s₁] <;> linarith
        · exact ⟨le_of_lt hlt, le_refl _⟩
      · rw [Function.update_of_ne hvA]
        exact ⟨le_refl _, le_of_lt (hbox v).2.1⟩
  have h4pt : ∀ s ∈ ({s₀, s₁, s₂} : Set ℝ),
      θEdge d ε (setAB l A B s t₁) e₀ - θEdge d ε (setAB l A B s t₀) e₀ =
        θEdge d ε (setAB l A B s₀ t₁) e₀ - θEdge d ε (setAB l A B s₀ t₀) e₀ := by
    intro s hs
    let ρ11 := setAB l A B s t₁
    let ρ10 := setAB l A B s t₀
    let ρ01 := setAB l A B s₀ t₁
    let ρ00 := setAB l A B s₀ t₀
    have hF11 := hall' ρ11 (hin_box s hs t₁ (by simp))
    have hF10 := hall' ρ10 (hin_box s hs t₀ (by simp))
    have hF01 := hall' ρ01 (hin_box s₀ (by simp) t₁ (by simp))
    have hF00 := hall' ρ00 (hin_box s₀ (by simp) t₀ (by simp))
    have hcomb : ∑ e : Edge d, (c e : ℝ) *
        (θEdge d ε ρ11 e - θEdge d ε ρ10 e - θEdge d ε ρ01 e + θEdge d ε ρ00 e) = 0 := by
      have : ∑ e : Edge d, (c e : ℝ) *
          (θEdge d ε ρ11 e - θEdge d ε ρ10 e - θEdge d ε ρ01 e + θEdge d ε ρ00 e) =
          (∑ e, (c e : ℝ) * θEdge d ε ρ11 e) - (∑ e, (c e : ℝ) * θEdge d ε ρ10 e) -
            (∑ e, (c e : ℝ) * θEdge d ε ρ01 e) + (∑ e, (c e : ℝ) * θEdge d ε ρ00 e) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; congr 1; ext e; ring
      rw [this, hF11, hF10, hF01, hF00]; ring
    have hsingle : ∑ e : Edge d, (c e : ℝ) *
        (θEdge d ε ρ11 e - θEdge d ε ρ10 e - θEdge d ε ρ01 e + θEdge d ε ρ00 e) =
        (c e₀ : ℝ) *
          (θEdge d ε ρ11 e₀ - θEdge d ε ρ10 e₀ - θEdge d ε ρ01 e₀ + θEdge d ε ρ00 e₀) := by
      apply Finset.sum_eq_single e₀
      · intro e _ hne
        have hAorB : e.1.1 ≠ A ∨ e.1.2 ≠ B := by
          by_contra hboth
          have h1 : e.1.1 = A := by
            by_contra h1; exact hboth (Or.inl h1)
          have h2 : e.1.2 = B := by
            by_contra h2; exact hboth (Or.inr h2)
          exact hne (Subtype.ext (Prod.ext h1 h2))
        rcases hAorB with hneA | hneB
        · have hne1 : (.inl e.1.1 : Vert d) ≠ .inr B := by simp
          have hne2 : (.inl e.1.1 : Vert d) ≠ .inl A := fun h ↦ hneA (Sum.inl.inj h)
          have hA1 : ρ11 (.inl e.1.1) = ρ01 (.inl e.1.1) := by
            simp only [ρ11, ρ01, setAB, Function.update_of_ne hne1, Function.update_of_ne hne2]
          have hB1 : ρ11 (.inr e.1.2) = ρ01 (.inr e.1.2) := by
            by_cases hBe : e.1.2 = B
            · simp only [ρ11, ρ01, setAB, hBe, Function.update_self]
            · have hneB' : (.inr e.1.2 : Vert d) ≠ .inr B := fun h ↦ hBe (Sum.inr.inj h)
              have hneBA : (.inr e.1.2 : Vert d) ≠ .inl A := by simp
              simp only [ρ11, ρ01, setAB, Function.update_of_ne hneB', Function.update_of_ne hneBA]
          have hθ1 : θEdge d ε ρ11 e = θEdge d ε ρ01 e := by
            simp only [θEdge, cEdge, rPert, hA1, hB1]
          have hA0 : ρ10 (.inl e.1.1) = ρ00 (.inl e.1.1) := by
            simp only [ρ10, ρ00, setAB, Function.update_of_ne hne1, Function.update_of_ne hne2]
          have hB0 : ρ10 (.inr e.1.2) = ρ00 (.inr e.1.2) := by
            by_cases hBe : e.1.2 = B
            · simp only [ρ10, ρ00, setAB, hBe, Function.update_self]
            · have hneB' : (.inr e.1.2 : Vert d) ≠ .inr B := fun h ↦ hBe (Sum.inr.inj h)
              have hneBA : (.inr e.1.2 : Vert d) ≠ .inl A := by simp
              simp only [ρ10, ρ00, setAB, Function.update_of_ne hneB', Function.update_of_ne hneBA]
          have hθ0 : θEdge d ε ρ10 e = θEdge d ε ρ00 e := by
            simp only [θEdge, cEdge, rPert, hA0, hB0]
          rw [hθ1, hθ0]; ring
        · have hneB' : (.inr e.1.2 : Vert d) ≠ .inr B := fun h ↦ hneB (Sum.inr.inj h)
          have hneBA : (.inr e.1.2 : Vert d) ≠ .inl A := by simp
          have hB1 : ρ11 (.inr e.1.2) = ρ10 (.inr e.1.2) := by
            simp only [ρ11, ρ10, setAB, Function.update_of_ne hneB', Function.update_of_ne hneBA]
          have hA1 : ρ11 (.inl e.1.1) = ρ10 (.inl e.1.1) := by
            have hne1 : (.inl e.1.1 : Vert d) ≠ .inr B := by simp
            dsimp only [ρ11, ρ10, setAB]
            rw [Function.update_of_ne hne1, Function.update_of_ne hne1]
          have hθ1 : θEdge d ε ρ11 e = θEdge d ε ρ10 e := by
            simp only [θEdge, cEdge, rPert, hA1, hB1]
          have hB0 : ρ01 (.inr e.1.2) = ρ00 (.inr e.1.2) := by
            simp only [ρ01, ρ00, setAB, Function.update_of_ne hneB', Function.update_of_ne hneBA]
          have hA0 : ρ01 (.inl e.1.1) = ρ00 (.inl e.1.1) := by
            have hne1 : (.inl e.1.1 : Vert d) ≠ .inr B := by simp
            dsimp only [ρ01, ρ00, setAB]
            rw [Function.update_of_ne hne1, Function.update_of_ne hne1]
          have hθ0 : θEdge d ε ρ01 e = θEdge d ε ρ00 e := by
            simp only [θEdge, cEdge, rPert, hA0, hB0]
          rw [hθ1, hθ0]; ring
      · intro hnot; exact absurd (Finset.mem_univ e₀) hnot
    rw [hsingle] at hcomb
    have hc_ne : (c e₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc₀
    have hzero := (mul_eq_zero.mp hcomb).resolve_left hc_ne
    linarith
  obtain ⟨hrA0_pos, _, hrB0_pos, _, _, _, _, _, _, _⟩ := uDir_and_cZero_props hd hε_pos hε_hi e₀
  let rA0 := rBase d ε (.inl A)
  let rB0 := rBase d ε (.inr B)
  let x₀ := (1 + s₀) * rA0
  let x₂ := (1 + s₂) * rA0
  let y₀ := (1 + t₀) * rB0
  let y₁ := (1 + t₁) * rB0
  have hx₀_pos : 0 < x₀ := mul_pos (by linarith [(hbox (.inl A)).1]) hrA0_pos
  have hx_lt : x₀ < x₂ := mul_lt_mul_of_pos_right (by linarith [(hbox (.inl A)).2.1]) hrA0_pos
  have hy₀_pos : 0 < y₀ := mul_pos (by linarith [(hbox (.inr B)).1]) hrB0_pos
  have hy_lt : y₀ < y₁ := mul_lt_mul_of_pos_right (by linarith [(hbox (.inr B)).2.1]) hrB0_pos
  have hx₁_eq : (x₀ + x₂) / 2 = (1 + s₁) * rA0 := by simp only [x₀, x₂, s₁]; ring
  have hce_eq : ∀ s t : ℝ, cEdge d ε (setAB l A B s t) e₀ =
      cFun ((1 + s) * rA0) ((1 + t) * rB0) := by
    intro s t
    unfold cEdge cFun rPert setAB
    have h1 : Function.update (Function.update l (.inl A) s) (.inr B) t (.inl A) = s := by
      rw [Function.update_of_ne (by simp), Function.update_self]
    have h2 : Function.update (Function.update l (.inl A) s) (.inr B) t (.inr B) = t := by
      rw [Function.update_self]
    change (1 - ((1 + Function.update (Function.update l (.inl A) s) (.inr B) t (.inl A)) * rA0) ^ 2 -
        ((1 + Function.update (Function.update l (.inl A) s) (.inr B) t (.inr B)) * rB0) ^ 2) /
      (2 * ((1 + Function.update (Function.update l (.inl A) s) (.inr B) t (.inl A)) * rA0) *
        ((1 + Function.update (Function.update l (.inl A) s) (.inr B) t (.inr B)) * rB0)) = _
    rw [h1, h2]
  have hc_in : ∀ x ∈ ({x₀, (x₀ + x₂) / 2, x₂} : Set ℝ), ∀ y ∈ ({y₀, y₁} : Set ℝ),
      -1 ≤ cFun x y ∧ cFun x y ≤ 1 := by
    intro x hx_m y hy_m
    have ⟨s, hs_m, hxs⟩ : ∃ s ∈ ({s₀, s₁, s₂} : Set ℝ), x = (1 + s) * rA0 := by
      rcases hx_m with rfl | rfl | rfl
      · exact ⟨s₀, by simp, rfl⟩
      · exact ⟨s₁, by simp, hx₁_eq⟩
      · exact ⟨s₂, by simp, rfl⟩
    have ⟨t, ht_m, hyt⟩ : ∃ t ∈ ({t₀, t₁} : Set ℝ), y = (1 + t) * rB0 := by
      rcases hy_m with rfl | rfl
      · exact ⟨t₀, by simp, rfl⟩
      · exact ⟨t₁, by simp, rfl⟩
    rw [hxs, hyt, ← hce_eq]
    have hρ_valid : ∀ v, 0 ≤ setAB l A B s t v ∧ setAB l A B s t v ≤ ε ^ 5 := by
      intro v
      obtain ⟨h1, h2⟩ := hin_box s hs_m t ht_m v
      exact ⟨le_trans (hbox v).1 h1, le_trans h2 (hbox v).2.2⟩
    obtain ⟨_, _, _, _, hgt, hlt, _⟩ := edge_rotation_properties hd hε_pos hε_hi hρ_valid e₀
    exact ⟨le_of_lt hgt, le_of_lt hlt⟩
  have heq1 := h4pt s₁ (by simp)
  have heq2 := h4pt s₂ (by simp)
  simp only [θEdge, sub_sub_sub_cancel_right, hce_eq] at heq1 heq2
  rw [← hx₁_eq] at heq1
  exact arccos_cFun_not_separable hx₀_pos hx_lt hy₀_pos hy_lt hc_in ⟨heq1, heq2⟩

lemma continuous_thetaEdge {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε_pos : 0 < ε)
    (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6)) (e : Edge d) :
    ContinuousOn (fun ρ : Vert d → ℝ ↦ θEdge d ε ρ e)
      {ρ | ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5} := by
  obtain ⟨hrA0_pos, _, hrB0_pos, _, _, _, _, _, _, _⟩ := uDir_and_cZero_props hd hε_pos hε_hi e
  unfold θEdge cEdge rPert
  apply ContinuousOn.sub
  · apply Real.continuous_arccos.comp_continuousOn
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro ρ hρ
      have h1 : 0 < 1 + ρ (.inl e.1.1) := by linarith [(hρ (.inl e.1.1)).1]
      have h2 : 0 < 1 + ρ (.inr e.1.2) := by linarith [(hρ (.inr e.1.2)).1]
      positivity
  · exact continuousOn_const

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X]
    {S : Set X} (T : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ T, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ T, f i x) S := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      have h1 : ContinuousOn (f a) S := hf a (Finset.mem_insert_self a s)
      have h2 : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact h1.add h2

lemma exists_subbox_avoiding_list {ι : Type*} [Fintype ι] [Nonempty ι]
    {L₀ U₀ : ι → ℝ} (h₀ : ∀ i, L₀ i < U₀ i) :
    ∀ (fs : List ((ι → ℝ) → ℝ)),
      (∀ f ∈ fs, ContinuousOn f {x | ∀ i, L₀ i ≤ x i ∧ x i ≤ U₀ i} ∧
        ∀ l u : ι → ℝ, (∀ i, L₀ i ≤ l i ∧ l i < u i ∧ u i ≤ U₀ i) →
          ∃ x, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ f x ≠ 0) →
      ∃ l u : ι → ℝ, (∀ i, L₀ i ≤ l i ∧ l i < u i ∧ u i ≤ U₀ i) ∧
        ∀ f ∈ fs, ∀ x, (∀ i, l i ≤ x i ∧ x i ≤ u i) → f x ≠ 0
  | [], _ =>
      ⟨L₀, U₀, fun i ↦ ⟨le_refl _, h₀ i, le_refl _⟩, fun _ hf ↦ False.elim (List.not_mem_nil hf)⟩
  | f :: rest, hfs => by
      obtain ⟨l₁, u₁, hbox₁, hrest⟩ :=
        exists_subbox_avoiding_list h₀ rest (fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))
      obtain ⟨hf_cont, hf_nz⟩ := hfs f List.mem_cons_self
      let l₂ : ι → ℝ := fun i ↦ (2 * l₁ i + u₁ i) / 3
      let u₂ : ι → ℝ := fun i ↦ (l₁ i + 2 * u₁ i) / 3
      have hbox₂ : ∀ i, L₀ i ≤ l₂ i ∧ l₂ i < u₂ i ∧ u₂ i ≤ U₀ i := by
        intro i
        obtain ⟨h1, h2, h3⟩ := hbox₁ i
        refine ⟨by simp only [l₂]; linarith, by simp only [l₂, u₂]; linarith,
          by simp only [u₂]; linarith⟩
      obtain ⟨x₀, hx₀_in, hfx₀⟩ := hf_nz l₂ u₂ hbox₂
      have hx₀_big : x₀ ∈ {x : ι → ℝ | ∀ i, L₀ i ≤ x i ∧ x i ≤ U₀ i} :=
        fun i ↦ ⟨le_trans (hbox₂ i).1 (hx₀_in i).1, le_trans (hx₀_in i).2 (hbox₂ i).2.2⟩
      have hfx₀_pos : 0 < |f x₀| / 2 := div_pos (abs_pos.mpr hfx₀) (by norm_num)
      obtain ⟨ε_op, hε_op_pos, hball⟩ :=
        Metric.continuousOn_iff.mp hf_cont x₀ hx₀_big (|f x₀| / 2) hfx₀_pos
      let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (u₁ i - l₁ i) / 3)
      have hδ₁_pos : 0 < δ₁ := by
        rw [Finset.lt_inf'_iff]
        intro i _
        have := (hbox₁ i).2.1
        linarith
      have hδ₁_le : ∀ i, δ₁ ≤ (u₁ i - l₁ i) / 3 :=
        fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
      let r : ℝ := min (δ₁ / 2) (ε_op / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      let l₃ : ι → ℝ := fun i ↦ x₀ i - r
      let u₃ : ι → ℝ := fun i ↦ x₀ i + r
      have hsub₃₁ : ∀ i, l₁ i ≤ l₃ i ∧ u₃ i ≤ u₁ i := by
        intro i
        have hr_δ : r ≤ δ₁ / 2 := min_le_left _ _
        have hδ_i := hδ₁_le i
        obtain ⟨hx_lo, hx_hi⟩ := hx₀_in i
        simp only [l₂, u₂] at hx_lo hx_hi
        simp only [l₃, u₃]
        constructor <;> linarith
      refine ⟨l₃, u₃, ?_, ?_⟩
      · intro i
        refine ⟨le_trans (hbox₁ i).1 (hsub₃₁ i).1, by simp only [l₃, u₃]; linarith,
          le_trans (hsub₃₁ i).2 (hbox₁ i).2.2⟩
      · intro g hg x hx₃
        have hx₁ : ∀ i, l₁ i ≤ x i ∧ x i ≤ u₁ i :=
          fun i ↦ ⟨le_trans (hsub₃₁ i).1 (hx₃ i).1, le_trans (hx₃ i).2 (hsub₃₁ i).2⟩
        rcases List.mem_cons.mp hg with hgf | hg_rest
        · subst hgf
          have hdist : dist x x₀ < ε_op := by
            have hd_le : dist x x₀ ≤ r := by
              rw [dist_pi_le_iff (le_of_lt hr_pos)]
              intro i
              rw [Real.dist_eq, abs_le]
              obtain ⟨h1, h2⟩ := hx₃ i
              simp only [l₃, u₃] at h1 h2
              constructor <;> linarith
            have hr_ε : r < ε_op := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            exact lt_of_le_of_lt hd_le hr_ε
          have hx_big : x ∈ {y : ι → ℝ | ∀ i, L₀ i ≤ y i ∧ y i ≤ U₀ i} :=
            fun i ↦ ⟨le_trans (hbox₁ i).1 (hx₁ i).1, le_trans (hx₁ i).2 (hbox₁ i).2.2⟩
          have hf_close : dist (g x) (g x₀) < |g x₀| / 2 := hball x hx_big hdist
          rw [Real.dist_eq] at hf_close
          intro hfx0
          rw [hfx0, zero_sub, abs_neg] at hf_close
          linarith
        · exact hrest g hg_rest x hx₁

/-! ## Section 7: Rotation Products `Wprod`, Full Cloud `P`, and Main Theorem -/

def Wprod (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (a : Edge d → Bool) : ℂ :=
  ∏ e ∈ Finset.univ.filter (fun e ↦ a e = true), wEdge d ε ρ e

lemma Wprod_eq_rot (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (a : Edge d → Bool) :
    Wprod d ε ρ a = rot (∑ e ∈ Finset.univ.filter (fun e ↦ a e = true), θEdge d ε ρ e) := by
  unfold Wprod wEdge
  exact prod_rot _ _

lemma Wprod_normSq (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ) (a : Edge d → Bool) :
    Complex.normSq (Wprod d ε ρ a) = 1 := by
  rw [Wprod_eq_rot, rot_normSq]

lemma Wprod_update_true (d : ℕ) (ε : ℝ) (ρ : Vert d → ℝ)
    (a : Edge d → Bool) (e : Edge d) :
    Wprod d ε ρ (Function.update a e true) =
      Wprod d ε ρ (Function.update a e false) * wEdge d ε ρ e := by
  unfold Wprod
  have hset : Finset.univ.filter (fun x ↦ Function.update a e true x = true) =
      insert e (Finset.univ.filter (fun x ↦ Function.update a e false x = true)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hxe : x = e
    · subst hxe; simp
    · rw [Function.update_of_ne hxe, Function.update_of_ne hxe]
      simp [hxe]
  have hnotMem : e ∉ Finset.univ.filter (fun x ↦ Function.update a e false x = true) := by
    simp
  rw [hset, Finset.prod_insert hnotMem, mul_comm]

lemma exists_rho_distinct_Wprod {d : ℕ} (hd : 2 ≤ d) :
    ∃ (ε : ℝ) (ρ : Vert d → ℝ),
      0 < ε ∧
      ε ≤ 1 / (1000000 * ((Fintype.card (Edge d) : ℝ) + 1) * Mbound d ^ 6) ∧
      ε ≤ 1 / (1000 * Mbound d ^ 6) ∧
      (∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5) ∧
      Function.Injective (Wprod d ε ρ) := by
  have _ : Nonempty (Vert d) := vert_type_nonempty hd
  let Ecard : ℝ := (Fintype.card (Edge d) : ℝ) + 1
  have hEcard_ge1 : (1 : ℝ) ≤ Ecard := by
    unfold Ecard; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Edge d))]
  let t₀ : ℝ := 1 / (2 * Ecard)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le : t₀ ≤ 1 / 2 := by
    unfold t₀
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpi_gt2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hcos_lt1 : Real.cos t₀ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, by positivity⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt ht₀_pos, by linarith⟩) ht₀_pos
  let η₀ : ℝ := 1 - Real.cos t₀
  have hη₀_pos : 0 < η₀ := sub_pos.mpr hcos_lt1
  let ε : ℝ := min (1 / (1000000 * Ecard * Mbound d ^ 6)) (η₀ / (100 * Mbound d ^ 2))
  have hM : (1000 : ℝ) ≤ Mbound d := mbound_ge_thousand hd
  have hM1 : (1 : ℝ) ≤ Mbound d := by linarith
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_hi1 : ε ≤ 1 / (1000000 * Ecard * Mbound d ^ 6) := min_le_left _ _
  have hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6) := by
    refine le_trans hε_hi1 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hM6 : 0 < Mbound d ^ 6 := by positivity
    nlinarith
  have hε_η : ε ≤ η₀ / (100 * Mbound d ^ 2) := min_le_right _ _
  have hε_le1 : ε ≤ 1 := (eps_scale_bounds hd hε_pos hε_hi).1.trans (by norm_num)
  let pairs : List ((Edge d → Bool) × (Edge d → Bool)) :=
    (Finset.univ.filter fun p : (Edge d → Bool) × (Edge d → Bool) ↦ p.1 ≠ p.2).toList
  let diffCoeff (p : (Edge d → Bool) × (Edge d → Bool)) (e : Edge d) : ℤ :=
    (if p.1 e = true then 1 else 0) - (if p.2 e = true then 1 else 0)
  let pairFun (p : (Edge d → Bool) × (Edge d → Bool)) (ρ : Vert d → ℝ) : ℝ :=
    ∑ e : Edge d, (diffCoeff p e : ℝ) * θEdge d ε ρ e
  let fs : List ((Vert d → ℝ) → ℝ) := pairs.map pairFun
  obtain ⟨l_f, u_f, hbox_f, havoid⟩ :=
    exists_subbox_avoiding_list (L₀ := fun _ : Vert d ↦ (0 : ℝ))
      (U₀ := fun _ : Vert d ↦ ε ^ 5) (fun _ ↦ by positivity) fs (by
        intro f hf
        rcases List.mem_map.mp hf with ⟨p, hp_mem, rfl⟩
        have hp_ne : p.1 ≠ p.2 :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp hp_mem)).2
        have ⟨e₀, he₀⟩ : ∃ e₀ : Edge d, diffCoeff p e₀ ≠ 0 := by
          by_contra hall0
          apply hp_ne
          funext e
          have h0 : diffCoeff p e = 0 := by
            by_contra hne0; exact hall0 ⟨e, hne0⟩
          unfold diffCoeff at h0
          cases h1 : p.1 e <;> cases h2 : p.2 e <;> simp [h1, h2] at h0 ⊢
        refine ⟨?_, ?_⟩
        · apply continuousOn_sum_finset Finset.univ
          intro e _
          exact continuousOn_const.mul (continuous_thetaEdge hd ε hε_pos hε_hi e)
        · intro l u hlu
          exact sum_theta_not_zero_on_box hd hε_pos hε_hi he₀ hlu)
  let ρ : Vert d → ℝ := fun v ↦ (l_f v + u_f v) / 2
  have hρ_in_f : ∀ v, l_f v ≤ ρ v ∧ ρ v ≤ u_f v := by
    intro v
    have := (hbox_f v).2.1
    constructor <;> simp only [ρ] <;> linarith
  have hρ : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5 :=
    fun v ↦ ⟨le_trans (hbox_f v).1 (hρ_in_f v).1, le_trans (hρ_in_f v).2 (hbox_f v).2.2⟩
  have hθ_small : ∀ e : Edge d, |θEdge d ε ρ e| < t₀ := by
    intro e
    obtain ⟨_, _, h1ce, h1c0, hce_gt, hce_lt, _⟩ :=
      edge_rotation_properties hd hε_pos hε_hi hρ e
    obtain ⟨_, _, _, _, _, _, _, _, hc0_le1, _⟩ :=
      uDir_and_cZero_props hd hε_pos hε_hi e
    have h40 : 40 * Mbound d * ε ^ 2 < η₀ := by
      have h1 : ε * (100 * Mbound d ^ 2) ≤ η₀ := (le_div_iff₀ (by positivity)).mp hε_η
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have hM_sq : Mbound d ≤ Mbound d ^ 2 := by nlinarith
      nlinarith
    have hce_cos : Real.cos t₀ < cEdge d ε ρ e := by unfold η₀ at h40; linarith
    have hc0_cos : Real.cos t₀ < cZero d ε e := by unfold η₀ at h40; linarith
    have harc_ce_lo : 0 ≤ Real.arccos (cEdge d ε ρ e) := Real.arccos_nonneg _
    have harc_ce_hi : Real.arccos (cEdge d ε ρ e) < t₀ := by
      rw [← Real.arccos_cos (le_of_lt ht₀_pos) (by linarith)]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos t₀) hce_cos (le_of_lt hce_lt)
    have harc_c0_lo : 0 ≤ Real.arccos (cZero d ε e) := Real.arccos_nonneg _
    have harc_c0_hi : Real.arccos (cZero d ε e) < t₀ := by
      rw [← Real.arccos_cos (le_of_lt ht₀_pos) (by linarith)]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos t₀) hc0_cos hc0_le1
    unfold θEdge
    rw [abs_lt]
    constructor <;> linarith
  have hW_inj : Function.Injective (Wprod d ε ρ) := by
    intro a₁ a₂ hW
    by_contra hne
    have hp_mem : (a₁, a₂) ∈ pairs := by
      simp only [pairs, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne
    have hsum_ne : pairFun (a₁, a₂) ρ ≠ 0 :=
      havoid (pairFun (a₁, a₂)) (List.mem_map_of_mem hp_mem) ρ hρ_in_f
    rw [Wprod_eq_rot, Wprod_eq_rot] at hW
    have hsin_eq : Real.sin (∑ e ∈ Finset.univ.filter (fun e ↦ a₁ e = true), θEdge d ε ρ e) =
        Real.sin (∑ e ∈ Finset.univ.filter (fun e ↦ a₂ e = true), θEdge d ε ρ e) :=
      congrArg Complex.im hW
    have hsum_bound : ∀ a : Edge d → Bool,
        |∑ e ∈ Finset.univ.filter (fun e ↦ a e = true), θEdge d ε ρ e| ≤ Real.pi / 2 := by
      intro a
      calc
        |∑ e ∈ Finset.univ.filter (fun e ↦ a e = true), θEdge d ε ρ e|
          ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ a e = true), |θEdge d ε ρ e| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Edge d, t₀ := by
            refine le_trans (Finset.sum_le_sum fun e _ ↦ le_of_lt (hθ_small e)) ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ le_of_lt ht₀_pos)
        _ = (Fintype.card (Edge d) : ℝ) * t₀ := by simp
        _ ≤ 1 / 2 := by
            unfold t₀ Ecard
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
        _ ≤ Real.pi / 2 := by linarith
    have hb1 := abs_le.mp (hsum_bound a₁)
    have hb2 := abs_le.mp (hsum_bound a₂)
    have hsum_eq : (∑ e ∈ Finset.univ.filter (fun e ↦ a₁ e = true), θEdge d ε ρ e) =
        ∑ e ∈ Finset.univ.filter (fun e ↦ a₂ e = true), θEdge d ε ρ e :=
      Real.strictMonoOn_sin.injOn (Set.mem_Icc.mpr hb1) (Set.mem_Icc.mpr hb2) hsin_eq
    apply hsum_ne
    unfold pairFun diffCoeff
    have hrew : ∀ a : Edge d → Bool,
        ∑ e ∈ Finset.univ.filter (fun e ↦ a e = true), θEdge d ε ρ e =
          ∑ e : Edge d, (if a e = true then (1 : ℝ) else 0) * θEdge d ε ρ e := by
      intro a
      rw [Finset.sum_filter]
      congr 1; ext e; split_ifs <;> ring
    rw [hrew a₁, hrew a₂] at hsum_eq
    have hsub_eq : (∑ e : Edge d, (((if a₁ e = true then (1 : ℤ) else 0) -
        (if a₂ e = true then 1 else 0) : ℤ) : ℝ) * θEdge d ε ρ e) =
        (∑ e : Edge d, (if a₁ e = true then (1 : ℝ) else 0) * θEdge d ε ρ e) -
          ∑ e : Edge d, (if a₂ e = true then (1 : ℝ) else 0) * θEdge d ε ρ e := by
      rw [← Finset.sum_sub_distrib]
      congr 1; ext e
      cases a₁ e <;> cases a₂ e <;> simp
    rw [hsub_eq, hsum_eq, sub_self]
  exact ⟨ε, ρ, hε_pos, hε_hi1, hε_hi, hρ, hW_inj⟩

lemma cloud_H_neg {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε)
    (hε_hi1 : ε ≤ 1 / (1000000 * ((Fintype.card (Edge d) : ℝ) + 1) * Mbound d ^ 6))
    (hε_hi : ε ≤ 1 / (1000 * Mbound d ^ 6))
    {ρ : Vert d → ℝ} (hρ : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ ε ^ 5)
    {p₁ p₂ : Vert d × (Edge d → Bool)}
    (hne_pt : bPt d ε ρ p₁.1 * Wprod d ε ρ p₁.2 ≠ bPt d ε ρ p₂.1 * Wprod d ε ρ p₂.2) :
    H (bPt d ε ρ p₁.1 * Wprod d ε ρ p₁.2) (bPt d ε ρ p₂.1 * Wprod d ε ρ p₂.2) < 0 := by
  have hM : (1000 : ℝ) ≤ Mbound d := mbound_ge_thousand hd
  have hM1 : (1 : ℝ) ≤ Mbound d := by linarith
  let Ecard : ℝ := (Fintype.card (Edge d) : ℝ) + 1
  have hEcard_pos : 0 < Ecard := by
    unfold Ecard; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Edge d))]
  have hW_disp : ∀ a : Edge d → Bool,
      √(Complex.normSq (Wprod d ε ρ a - 1)) ≤ (1 / 1000 : ℝ) * ε ^ 2 := by
    intro a
    unfold Wprod
    refine le_trans
      (normSq_prod_sub_one_le _ _ (fun e _ ↦ (edge_rotation_properties hd hε_pos hε_hi hρ e).1)) ?_
    calc
      ∑ e ∈ Finset.univ.filter (fun e ↦ a e = true), √(Complex.normSq (wEdge d ε ρ e - 1))
        ≤ ∑ _e : Edge d, 300 * Mbound d ^ 4 * ε ^ 3 := by
          refine le_trans
            (Finset.sum_le_sum fun e _ ↦ (edge_rotation_properties hd hε_pos hε_hi hρ e).2.2.2.2.2.2) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
      _ = (Fintype.card (Edge d) : ℝ) * (300 * Mbound d ^ 4 * ε ^ 3) := by simp
      _ ≤ Ecard * (300 * Mbound d ^ 4 * ε ^ 3) := by
          have hle : (Fintype.card (Edge d) : ℝ) ≤ Ecard := by unfold Ecard; linarith
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (1 / 1000 : ℝ) * ε ^ 2 := by
          have h1 : ε * (1000000 * Ecard * Mbound d ^ 6) ≤ 1 :=
            (le_div_iff₀ (by positivity)).mp hε_hi1
          have hM2 : (1 : ℝ) ≤ Mbound d ^ 2 := one_le_pow₀ hM1
          have h2 : Ecard * Mbound d ^ 4 * ε ≤ 1 / 1000000 := by
            have : Mbound d ^ 6 = Mbound d ^ 4 * Mbound d ^ 2 := by ring
            rw [this] at h1
            have : 0 ≤ Ecard * Mbound d ^ 4 * ε := by positivity
            nlinarith
          have : Ecard * (300 * Mbound d ^ 4 * ε ^ 3) = 300 * (Ecard * Mbound d ^ 4 * ε) * ε ^ 2 := by
            ring
          rw [this]
          nlinarith [sq_nonneg ε]
  by_cases hv : p₁.1 = p₂.1
  · rw [hv] at hne_pt ⊢
    have hb_nz : Complex.normSq (bPt d ε ρ p₂.1) ≠ 0 := by
      have := (bPt_normSq_range hd hε_pos hε_hi hρ p₂.1).1; linarith
    have hW_ne : Wprod d ε ρ p₁.2 ≠ Wprod d ε ρ p₂.2 := fun h ↦ hne_pt (by rw [h])
    exact H_same_mul_unit _ _ _ hb_nz (Wprod_normSq _ _ _ _) (Wprod_normSq _ _ _ _) hW_ne
  · let W₁ := Wprod d ε ρ p₁.2
    let W₂ := Wprod d ε ρ p₂.2
    have hW1_inv : W₁ * starRingEnd ℂ W₁ = 1 := by
      have h1 : Complex.normSq W₁ = 1 := Wprod_normSq d ε ρ p₁.2
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
        simpa [Complex.normSq_apply] using h1
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]; ring
    let ξ : ℂ := W₂ * starRingEnd ℂ W₁
    have hrew : bPt d ε ρ p₂.1 * W₂ = (bPt d ε ρ p₂.1 * ξ) * W₁ := by
      simp only [ξ]
      calc
        bPt d ε ρ p₂.1 * W₂ = bPt d ε ρ p₂.1 * W₂ * 1 := (mul_one _).symm
        _ = bPt d ε ρ p₂.1 * W₂ * (W₁ * starRingEnd ℂ W₁) := by rw [hW1_inv]
        _ = (bPt d ε ρ p₂.1 * (W₂ * starRingEnd ℂ W₁)) * W₁ := by ring
    rw [hrew, H_mul_unit _ _ W₁ (Wprod_normSq d ε ρ p₁.2)]
    have hcs := H_perturb_sq (bPt d ε ρ p₁.1) (bPt d ε ρ p₂.1) ξ
    have hξ_sq : Complex.normSq (ξ - 1) ≤ ((2 / 1000 : ℝ) * ε ^ 2) ^ 2 := by
      have hξ_sub : ξ - 1 = ((W₂ - 1) - (W₁ - 1)) * starRingEnd ℂ W₁ := by
        calc
          ξ - 1 = W₂ * starRingEnd ℂ W₁ - W₁ * starRingEnd ℂ W₁ := by simp only [ξ, hW1_inv]
          _ = ((W₂ - 1) - (W₁ - 1)) * starRingEnd ℂ W₁ := by ring
      rw [hξ_sub, Complex.normSq_mul, Complex.normSq_conj, Wprod_normSq, mul_one]
      have h1 := hW_disp p₁.2
      have h2 := hW_disp p₂.2
      have hsq1 : Complex.normSq (W₁ - 1) ≤ ((1 / 1000 : ℝ) * ε ^ 2) ^ 2 := by
        have hsr := Real.sq_sqrt (Complex.normSq_nonneg (W₁ - 1))
        have hnn := Real.sqrt_nonneg (Complex.normSq (W₁ - 1))
        nlinarith
      have hsq2 : Complex.normSq (W₂ - 1) ≤ ((1 / 1000 : ℝ) * ε ^ 2) ^ 2 := by
        have hsr := Real.sq_sqrt (Complex.normSq_nonneg (W₂ - 1))
        have hnn := Real.sqrt_nonneg (Complex.normSq (W₂ - 1))
        nlinarith
      have htri2 : Complex.normSq ((W₂ - 1) - (W₁ - 1)) ≤
          2 * Complex.normSq (W₂ - 1) + 2 * Complex.normSq (W₁ - 1) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        nlinarith [sq_nonneg ((W₂.re - 1) + (W₁.re - 1)), sq_nonneg (W₂.im + W₁.im)]
      linarith
    have hb1 := bPt_normSq_range hd hε_pos hε_hi hρ p₁.1
    have hb2 := bPt_normSq_range hd hε_pos hε_hi hρ p₂.1
    have hprod_le1 : Complex.normSq (bPt d ε ρ p₁.1) * Complex.normSq (bPt d ε ρ p₂.1) ≤ 1 := by
      nlinarith
    have hpert_sq : (H (bPt d ε ρ p₁.1) (bPt d ε ρ p₂.1 * ξ) -
        H (bPt d ε ρ p₁.1) (bPt d ε ρ p₂.1)) ^ 2 ≤ ((2 / 1000 : ℝ) * ε ^ 2) ^ 2 := by
      calc
        (H (bPt d ε ρ p₁.1) (bPt d ε ρ p₂.1 * ξ) - H (bPt d ε ρ p₁.1) (bPt d ε ρ p₂.1)) ^ 2
          ≤ Complex.normSq (bPt d ε ρ p₁.1) * Complex.normSq (bPt d ε ρ p₂.1) *
              Complex.normSq (ξ - 1) := hcs
        _ ≤ 1 * ((2 / 1000 : ℝ) * ε ^ 2) ^ 2 :=
            mul_le_mul hprod_le1 hξ_sq (Complex.normSq_nonneg _) (by norm_num)
        _ = ((2 / 1000 : ℝ) * ε ^ 2) ^ 2 := one_mul _
    have hpert_le : H (bPt d ε ρ p₁.1) (bPt d ε ρ p₂.1 * ξ) -
        H (bPt d ε ρ p₁.1) (bPt d ε ρ p₂.1) ≤ (2 / 1000 : ℝ) * ε ^ 2 :=
      le_of_sq_le_sq_nonneg hpert_sq (by positivity)
    have hbase := bPt_H_le hd hε_pos hε_hi hρ hv
    nlinarith

public theorem exists_convex_unit_distance (k : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧
      (∀ a ∈ (A : Set (EuclideanSpace ℝ (Fin 2))),
        a ∉ convexHull ℝ ((A : Set (EuclideanSpace ℝ (Fin 2))) \ {a})) ∧
      ∀ p ∈ A, (A.filter fun q ↦ dist p q = 1).card ≥ k := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨{toR2 0}, Finset.singleton_nonempty _, ?_, fun _ _ ↦ Nat.zero_le _⟩
    intro a ha
    have ha_eq : a = toR2 0 := by simpa using ha
    subst ha_eq
    simp [convexHull_empty]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  let d : ℕ := 4 * k
  have hd : 2 ≤ d := by omega
  have _ : Nonempty (Vert d) := vert_type_nonempty hd
  obtain ⟨ε, ρ, hε_pos, hε_hi1, hε_hi, hρ, hW_inj⟩ := exists_rho_distinct_Wprod hd
  let pt : Vert d × (Edge d → Bool) → ℂ := fun p ↦ bPt d ε ρ p.1 * Wprod d ε ρ p.2
  have hpt_inj : Function.Injective pt := by
    intro p₁ p₂ hpt
    have hnorm : Complex.normSq (bPt d ε ρ p₁.1) = Complex.normSq (bPt d ε ρ p₂.1) := by
      have h1 := congrArg Complex.normSq hpt
      simp only [pt, Complex.normSq_mul, Wprod_normSq, mul_one] at h1
      exact h1
    have hv : p₁.1 = p₂.1 := by
      by_contra hne
      exact bPt_normSq_injective hd hε_pos hε_hi hρ hne hnorm
    have hb_ne0 : bPt d ε ρ p₁.1 ≠ 0 := by
      intro hz
      have := (bPt_normSq_range hd hε_pos hε_hi hρ p₁.1).1
      rw [hz, Complex.normSq_zero] at this
      norm_num at this
    have ha : p₁.2 = p₂.2 := by
      have hpt' : bPt d ε ρ p₁.1 * Wprod d ε ρ p₁.2 = bPt d ε ρ p₁.1 * Wprod d ε ρ p₂.2 := by
        simpa only [pt, ← hv] using hpt
      exact hW_inj (mul_left_cancel₀ hb_ne0 hpt')
    exact Prod.ext hv ha
  let P : Finset ℂ := Finset.univ.image pt
  have hP_card : P.card = Fintype.card (Vert d) * 2 ^ Fintype.card (Edge d) := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  have hP_H : ∀ z ∈ P, ∀ w ∈ P, z ≠ w → H z w < 0 := by
    intro z hz w hw hzw
    rcases Finset.mem_image.mp hz with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨p₂, _, rfl⟩
    exact cloud_H_neg hd hε_pos hε_hi1 hε_hi hρ hzw
  let edgePair : Edge d × (Edge d → Bool) → ℂ × ℂ := fun ⟨e, a⟩ ↦
    let a0 := Function.update a e false
    let a1 := Function.update a e true
    if a e = false then (pt (.inl e.1.1, a0), pt (.inr e.1.2, a1))
    else (pt (.inr e.1.2, a1), pt (.inl e.1.1, a0))
  have hedgePair_mem : ∀ ea : Edge d × (Edge d → Bool),
      edgePair ea ∈ (P ×ˢ P).filter (fun pq : ℂ × ℂ ↦ Complex.normSq (pq.1 - pq.2) = 1) := by
    rintro ⟨e, a⟩
    let a0 := Function.update a e false
    let a1 := Function.update a e true
    have hp0 : pt (.inl e.1.1, a0) ∈ P := Finset.mem_image_of_mem pt (Finset.mem_univ _)
    have hp1 : pt (.inr e.1.2, a1) ∈ P := Finset.mem_image_of_mem pt (Finset.mem_univ _)
    have hdist01 : Complex.normSq (pt (.inl e.1.1, a0) - pt (.inr e.1.2, a1)) = 1 := by
      simp only [pt, a1, a0, Wprod_update_true]
      rw [show bPt d ε ρ (.inl e.1.1) * Wprod d ε ρ (Function.update a e false) -
          bPt d ε ρ (.inr e.1.2) * (Wprod d ε ρ (Function.update a e false) * wEdge d ε ρ e) =
          Wprod d ε ρ (Function.update a e false) *
            (bPt d ε ρ (.inl e.1.1) - bPt d ε ρ (.inr e.1.2) * wEdge d ε ρ e) by ring]
      rw [Complex.normSq_mul, Wprod_normSq, one_mul]
      exact (edge_rotation_properties hd hε_pos hε_hi hρ e).2.1
    unfold edgePair
    dsimp only
    split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hp1⟩, hdist01⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp0⟩, ?_⟩
      rw [normSq_sub_comm]; exact hdist01
  have hedgePair_inj : Function.Injective edgePair := by
    rintro ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ heq
    unfold edgePair at heq
    dsimp only at heq
    cases h1 : a₁ e₁ <;> cases h2 : a₂ e₂
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      have hp1 := hpt_inj heq.1
      have hp2 := hpt_inj heq.2
      have hA : e₁.1.1 = e₂.1.1 := Sum.inl.inj (congrArg Prod.fst hp1)
      have hB : e₁.1.2 = e₂.1.2 := Sum.inr.inj (congrArg Prod.fst hp2)
      have he12 : e₁ = e₂ := Subtype.ext (Prod.ext hA hB)
      subst he12
      have ha_eq : Function.update a₁ e₁ false = Function.update a₂ e₁ false :=
        congrArg Prod.snd hp1
      rw [Function.update_eq_self_iff.mpr h1.symm, Function.update_eq_self_iff.mpr h2.symm] at ha_eq
      exact Prod.ext rfl ha_eq
    · simp only [h1, h2, ↓reduceIte, Bool.true_eq_false, Prod.mk.injEq] at heq
      have hp1 := congrArg Prod.fst (hpt_inj heq.1)
      nomatch hp1
    · simp only [h1, h2, ↓reduceIte, Bool.true_eq_false, Prod.mk.injEq] at heq
      have hp1 := congrArg Prod.fst (hpt_inj heq.1)
      nomatch hp1
    · simp only [h1, h2, ↓reduceIte, Bool.true_eq_false, Prod.mk.injEq] at heq
      have hp1 := hpt_inj heq.1
      have hp2 := hpt_inj heq.2
      have hB : e₁.1.2 = e₂.1.2 := Sum.inr.inj (congrArg Prod.fst hp1)
      have hA : e₁.1.1 = e₂.1.1 := Sum.inl.inj (congrArg Prod.fst hp2)
      have he12 : e₁ = e₂ := Subtype.ext (Prod.ext hA hB)
      subst he12
      have ha_eq : Function.update a₁ e₁ true = Function.update a₂ e₁ true :=
        congrArg Prod.snd hp1
      rw [Function.update_eq_self_iff.mpr h1.symm, Function.update_eq_self_iff.mpr h2.symm] at ha_eq
      exact Prod.ext rfl ha_eq
  have hsum_udeg_eq :
      ∑ p ∈ P, udeg P p =
        ((P ×ˢ P).filter (fun pq : ℂ × ℂ ↦ Complex.normSq (pq.1 - pq.2) = 1)).card := by
    unfold udeg
    rw [Finset.card_filter, Finset.sum_product]
    congr 1; ext p
    rw [Finset.card_filter]
  have hsum_ge : Fintype.card (Edge d) * 2 ^ Fintype.card (Edge d) ≤ ∑ p ∈ P, udeg P p := by
    rw [hsum_udeg_eq]
    have hsub_img : Finset.univ.image edgePair ⊆
        (P ×ˢ P).filter (fun pq : ℂ × ℂ ↦ Complex.normSq (pq.1 - pq.2) = 1) := by
      intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨ea, _, rfl⟩
      exact hedgePair_mem ea
    calc
      Fintype.card (Edge d) * 2 ^ Fintype.card (Edge d)
        = (Finset.univ : Finset (Edge d × (Edge d → Bool))).card := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
      _ = (Finset.univ.image edgePair).card :=
            (Finset.card_image_of_injective _ hedgePair_inj).symm
      _ ≤ ((P ×ˢ P).filter (fun pq : ℂ × ℂ ↦ Complex.normSq (pq.1 - pq.2) = 1)).card :=
            Finset.card_le_card hsub_img
  have hsum_gt : 2 * (k - 1) * P.card < ∑ p ∈ P, udeg P p := by
    have h2E := two_mul_card_edge_eq hd
    have hE_eq : Fintype.card (Edge d) = 2 * k * Fintype.card (Vert d) := by
      have h2mul : 2 * Fintype.card (Edge d) = 2 * (2 * k * Fintype.card (Vert d)) := by
        rw [h2E]
        change (4 * k) * Fintype.card (Vert d) = 2 * (2 * k * Fintype.card (Vert d))
        ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2mul
    have hV_pos : 0 < Fintype.card (Vert d) := Fintype.card_pos
    have h2pow_pos : 0 < 2 ^ Fintype.card (Edge d) := Nat.two_pow_pos _
    have hP_pos : 0 < P.card := by rw [hP_card]; exact Nat.mul_pos hV_pos h2pow_pos
    have h2kP : 2 * k * P.card = Fintype.card (Edge d) * 2 ^ Fintype.card (Edge d) := by
      rw [hP_card, hE_eq]; ring
    have hlt_2k : 2 * (k - 1) * P.card < 2 * k * P.card := by
      apply Nat.mul_lt_mul_of_pos_right _ hP_pos
      omega
    omega
  obtain ⟨AC, hAC_sub, hAC_ne, hAC_deg⟩ := exists_unit_core P.card P rfl hk1 hsum_gt
  refine ⟨AC.image toR2, hAC_ne.image toR2, ?_, ?_⟩
  · apply convexIndep_image_toR2
    intro z hz w hw hzw
    exact hP_H z (hAC_sub hz) w (hAC_sub hw) hzw
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hzAC, rfl⟩
    have himg_eq : (AC.image toR2).filter (fun q ↦ dist (toR2 z) q = 1) =
        (AC.filter (fun w ↦ Complex.normSq (z - w) = 1)).image toR2 := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨w, hwAC, rfl⟩, hdist⟩
        exact ⟨w, ⟨hwAC, (dist_toR2_eq_one_iff z w).mp hdist⟩, rfl⟩
      · rintro ⟨w, ⟨hwAC, hnsq⟩, rfl⟩
        exact ⟨⟨w, hwAC, rfl⟩, (dist_toR2_eq_one_iff z w).mpr hnsq⟩
    rw [himg_eq, Finset.card_image_of_injective _ toR2_injective]
    exact hAC_deg z hzAC

end

end Erdos97Proofs
