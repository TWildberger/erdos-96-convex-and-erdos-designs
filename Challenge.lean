/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Erdős Problems #96 (Disproof), #903, and #603 (`Challenge.lean`)

*References:*
- [erdosproblems.com/96](https://www.erdosproblems.com/96) & L. Kruer, J. Kohlmeyer, and L. Price,
  *Unit distances in convex polygons* (September 2026)
- [erdosproblems.com/903](https://www.erdosproblems.com/903) & P. Erdős, J. C. Fowler, V. T. Sós,
  and R. M. Wilson, *On 2-designs*, J. Combin. Theory Ser. A 38 (1985), 131–142
- [erdosproblems.com/603](https://www.erdosproblems.com/603) (posed by P. Komjáth; resolved by
  P. Chojecki and GPT-5.4 Pro, April 2026)

Inlines the exact upstream definitions `unitDistNum`, `unitDistNum_le_choose_two`, `ℝ²`,
`EuclideanGeometry.ConvexIndep`, and `Finset.IsPairwiseBalancedDesign` from
`FormalConjecturesForMathlib/` together with `Erdos96.convexUnitDistanceCounts`,
`Erdos96.convexUnitDistanceCounts_bddAbove`, and `Erdos96.maxConvexUnitDistances` verbatim from
`google-deepmind/formal-conjectures` commit `e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88`, states
`Erdos96.erdos_96_disproved` as the logical negation (disproof) of the pinned upstream conjecture
`Erdos96.erdos_96`, and states `Erdos903.erdos_903` and `Erdos603.erdos_603` character-for-character
with their pinned upstream theorem signatures over stock Mathlib `v4.36.0`.
-/

@[expose] public section

section MetricDefs

open scoped Finset

variable {X : Type*} [MetricSpace X]

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum (s : Finset X) : ℕ := #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

open Classical in
/-- The number of unit-distance pairs of a finite set of `n` points is at most $\binom{n}{2}$,
the total number of unordered pairs of distinct points. -/
theorem unitDistNum_le_choose_two (s : Finset X) : unitDistNum s ≤ (#s).choose 2 := by
  rw [unitDistNum, ← Sym2.card_image_offDiag]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
  rw [← Finset.image_diag_union_image_offDiag (s := s), Finset.mem_union] at hps
  rcases hps with h | h
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨-, rfl⟩ : _ ∧ x = y := Finset.mem_diag.mp hxy
    simp at hpd
  · exact h

end MetricDefs

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

end EuclideanGeometry

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A pairwise balanced design, permitting a block equal to the ground set. -/
def IsPairwiseBalancedDesign (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
    ∀ S : Finset V, S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e

end Finset

section Erdos96Section

open Filter Asymptotics
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos96
open Finset

/--
The set of all possible numbers of unit distances determined by the vertices of a convex
$n$-gon.
-/
noncomputable def convexUnitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset ℝ²) (_ : points.card = n) (_ : ConvexIndep points)}

/--
This lemma confirms that the set of possible unit-distance counts is bounded above, which
ensures that taking the supremum (`sSup`) is a well-defined operation. The trivial upper bound is
the total number of pairs of points, $\binom{n}{2}$.
-/
theorem convexUnitDistanceCounts_bddAbove (n : ℕ) : BddAbove <| convexUnitDistanceCounts n := by
  use n.choose 2
  rintro _ ⟨points, rfl, _, rfl⟩
  exact unitDistNum_le_choose_two points

/--
The **maximum number of unit distances** determined by the vertices of a convex $n$-gon.
This function is often denoted as $U_c(n)$ in combinatorics.
-/
noncomputable def maxConvexUnitDistances (n : ℕ) : ℕ :=
  sSup (convexUnitDistanceCounts n)

/--
Disproof of Erdős Problem #96 (Erdős–Moser): the maximum number of unit-distance pairs determined
by the vertices of a convex $n$-gon is *not* $O(n)$ as $n \to \infty$, refuting the open `=O[atTop]`
conjecture stated in `FormalConjectures/ErdosProblems/96.lean` via the September 2026 convex
polygon construction of Kruer, Kohlmeyer, and Price.
-/
theorem erdos_96_disproved :
    ¬ ((fun n => (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ)) := by
  sorry

end Erdos96

end Erdos96Section

namespace Erdos903

open Filter Asymptotics

/--
Let $n=p^2+p+1$ for some prime power $p$, and let $A_1,\ldots,A_t\subseteq \{1,\ldots,n\}$ be a
block design (so that every pair $x,y\in \{1,\ldots,n\}$ is contained in exactly one $A_i$). Is it
true that if $t>n$ then $t\geq n+p$?

This is true, and was proved by Erdős, Fowler, Sós, and Wilson [EFSW85].
-/
theorem erdos_903 :
    ∀ p : ℕ, IsPrimePow p →
    ∀ H : Finset (Finset (Fin (p ^ 2 + p + 1))),
      H.IsPairwiseBalancedDesign → p ^ 2 + p + 1 < H.card →
        p ^ 2 + p + 1 + p ≤ H.card := by
  sorry

end Erdos903

namespace Erdos603

open Cardinal Filter Asymptotics

/--
Let $(A_i)$ be a family of countably infinite sets such that $\lvert A_i\cap A_j\rvert \neq 2$ for
all $i\neq j$. Find the smallest cardinal $C$ such that $\cup A_i$ can always be coloured with at
most $C$ colours so that no $A_i$ is monochromatic.

There is no uniform bound on such $C$: for every cardinal $C$ there is a family of countably
infinite sets $(A_i)$ covering a type $V$ such that $\lvert A_i\cap A_j\rvert \neq 2$ for all
$i\neq j$, and in any colouring of $V$ with $C$ colours some $A_i$ is monochromatic.
-/
theorem erdos_603 :
    ∀ C : Cardinal.{0}, ∃ (V : Type) (F : Set (Set V)),
    (∀ A ∈ F, Cardinal.mk A = ℵ₀) ∧
    F.Pairwise (fun (A B : Set V) ↦ Cardinal.mk ↥(A ∩ B) ≠ 2) ∧
    ⋃₀ F = Set.univ ∧
    ∀ c : V → C.out, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, c x = c y := by
  sorry

end Erdos603
