/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
import Mathlib.Analysis.Asymptotics.Lemmas
import Erdos97Proofs

/-!
# Erdős Problem 96: Superlinear Unit Distances in Strictly Convex Polygons (`Erdos96Proofs.lean`)

Derives the negative resolution of Erdős Problem #96 (`Erdos96.erdos_96_disproved`) from
`Erdos97Proofs.exists_convex_unit_distance` (formalizing the September 2026 construction of
Liam Kruer, Jensen Kohlmeyer, and Liam Price) by double-counting ordered versus unordered
unit-distance pairs in `Sym2 (EuclideanSpace ℝ (Fin 2))`.
-/

namespace Erdos96Proofs

open Filter Asymptotics
open scoped BigOperators Finset

noncomputable section

/-- If every point of a finite planar set `A` has at least `k` points of `A` at distance `1`,
then `A.card * k` is at most twice the number of unordered unit-distance pairs in `A.sym2`. -/
lemma card_mul_le_two_mul_unitDistSym2
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hdeg : ∀ p ∈ A, (A.filter fun q ↦ dist p q = 1).card ≥ k) :
    A.card * k ≤ 2 * ({u ∈ A.sym2 | dist u.out.1 u.out.2 = 1}).card := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    A.biUnion fun p ↦ (A.filter fun q ↦ dist p q = 1).image fun q ↦ (p, q)
  let U : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
    {u ∈ A.sym2 | dist u.out.1 u.out.2 = 1}
  have hF_disj :
      (A : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
        (fun p ↦ (A.filter fun q ↦ dist p q = 1).image fun q ↦ (p, q)) := by
    intro p₁ _ p₂ _ hpne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    rcases Finset.mem_image.mp hpq₁ with ⟨q₁, _, h₁⟩
    rcases Finset.mem_image.mp hpq₂ with ⟨q₂, _, h₂⟩
    exact hpne ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm)
  have hF_lower : A.card * k ≤ F.card := by
    have hcard : F.card = ∑ p ∈ A, (A.filter fun q ↦ dist p q = 1).card := by
      dsimp [F]
      rw [Finset.card_biUnion hF_disj]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact Finset.card_image_of_injective _ fun q₁ q₂ hq ↦ congrArg Prod.snd hq
    rw [hcard]
    calc
      A.card * k = ∑ _p ∈ A, k := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ A, (A.filter fun q ↦ dist p q = 1).card :=
        Finset.sum_le_sum fun p hp ↦ hdeg p hp
  have hF_sub : F ⊆ U.biUnion (fun u ↦ ({u.out, u.out.swap} : Finset _)) := by
    intro pq hpq
    rcases pq with ⟨p, q⟩
    rcases Finset.mem_biUnion.mp hpq with ⟨p', hp', hpq_img⟩
    rcases Finset.mem_image.mp hpq_img with ⟨q', hq'_filt, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hq' : q' ∈ A := (Finset.mem_filter.mp hq'_filt).1
    have hdist : dist p' q' = 1 := (Finset.mem_filter.mp hq'_filt).2
    let u : Sym2 (EuclideanSpace ℝ (Fin 2)) := s(p', q')
    have hu_sym2 : u ∈ A.sym2 := Finset.mk_mem_sym2_iff.mpr ⟨hp', hq'⟩
    have hout : s(u.out.1, u.out.2) = s(p', q') := Quot.out_eq u
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have huU : u ∈ U := by
        refine Finset.mem_filter.mpr ⟨hu_sym2, ?_⟩
        rw [h1, h2]
        exact hdist
      refine Finset.mem_biUnion.mpr ⟨u, huU, ?_⟩
      have heq : (p', q') = u.out := Prod.ext h1.symm h2.symm
      simp [heq]
    · have huU : u ∈ U := by
        refine Finset.mem_filter.mpr ⟨hu_sym2, ?_⟩
        rw [h1, h2, dist_comm]
        exact hdist
      refine Finset.mem_biUnion.mpr ⟨u, huU, ?_⟩
      have heq : (p', q') = u.out.swap := by
        ext <;> simp [h1, h2]
      simp [heq]
  have hF_upper : F.card ≤ 2 * U.card := by
    calc
      F.card ≤ (U.biUnion (fun u ↦ ({u.out, u.out.swap} : Finset _))).card :=
        Finset.card_le_card hF_sub
      _ ≤ ∑ u ∈ U, ({u.out, u.out.swap} : Finset _).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U, 2 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        exact le_trans (Finset.card_insert_le _ _) (by simp)
      _ = 2 * U.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact le_trans hF_lower hF_upper

/-- Core refutation of `maxU = O(n)` for any function `maxU : ℕ → ℕ` upper-bounding the unordered
unit-distance count on convex-independent finite subsets of `ℝ²`. -/
public theorem erdos_96_disproved_core
    (maxU : ℕ → ℕ)
    (hle_maxU : ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ a ∈ (A : Set (EuclideanSpace ℝ (Fin 2))),
        a ∉ convexHull ℝ ((A : Set (EuclideanSpace ℝ (Fin 2))) \ {a})) →
      ({p ∈ A.sym2 | dist p.out.1 p.out.2 = 1}).card ≤ maxU A.card) :
    ¬ ((fun n => (maxU n : ℝ)) =O[atTop] fun n => (n : ℝ)) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC
  let Cpos : ℝ := max C 0
  let k : ℕ := max (max N₀ 1) (Nat.ceil (2 * Cpos) + 1)
  have hk_N₀ : N₀ ≤ k := le_trans (le_max_left N₀ 1) (le_max_left _ _)
  have hk_pos : 1 ≤ k := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hk_gt : 2 * C < (k : ℝ) := by
    have h1 : C ≤ Cpos := le_max_left C 0
    have h2 : 2 * Cpos ≤ (Nat.ceil (2 * Cpos) : ℝ) := Nat.le_ceil (2 * Cpos)
    have h3 : ((Nat.ceil (2 * Cpos) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_max_right (max N₀ 1) (Nat.ceil (2 * Cpos) + 1)
    push_cast at h3
    linarith
  obtain ⟨A, hAne, hAconv, hAdeg⟩ := Erdos97Proofs.exists_convex_unit_distance k
  obtain ⟨p₀, hp₀⟩ := hAne
  have hk_le_card : k ≤ A.card := by
    calc
      k ≤ (A.filter fun q ↦ dist p₀ q = 1).card := hAdeg p₀ hp₀
      _ ≤ A.card := Finset.card_filter_le A _
  have hN₀_le_card : N₀ ≤ A.card := le_trans hk_N₀ hk_le_card
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by
    have : 1 ≤ A.card := le_trans hk_pos hk_le_card
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hbound_nat : A.card * k ≤ 2 * maxU A.card := by
    calc
      A.card * k ≤ 2 * ({p ∈ A.sym2 | dist p.out.1 p.out.2 = 1}).card :=
        card_mul_le_two_mul_unitDistSym2 A k hAdeg
      _ ≤ 2 * maxU A.card := Nat.mul_le_mul_left 2 (hle_maxU A hAconv)
  have hbound_real : (A.card : ℝ) * (k : ℝ) ≤ 2 * (maxU A.card : ℝ) := by
    exact_mod_cast hbound_nat
  have hO_at : ‖(maxU A.card : ℝ)‖ ≤ C * ‖(A.card : ℝ)‖ := hN₀ A.card hN₀_le_card
  rw [Real.norm_natCast, Real.norm_natCast] at hO_at
  nlinarith

end

end Erdos96Proofs
