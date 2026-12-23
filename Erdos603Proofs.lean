/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic

/-!
# Erdős Problem 603: Unbounded Chromatic Cardinality of `|A ∩ B| ≠ 2` Countably Infinite Families

Proves `Erdos603.erdos_603` (solving Péter Komjáth's question recorded at `erdosproblems.com/603`,
resolved by Przemek Chojecki and GPT-5.4 Pro in April 2026): for every cardinal `C : Cardinal.{0}`,
there exists a ground type `V : Type` and a covering family `F : Set (Set V)` of countably infinite
sets (`#A = ℵ₀`) with `|A ∩ B| ≠ 2` for all distinct `A, B ∈ F`, such that every coloring
`c : V → C.out` admits a monochromatic set `A ∈ F`.

## Proof Architecture
1. **2-Uniform Clique Hypergraph (`V = {e : Finset X // e.card = 2}`):**
   For a sufficiently large base type `X` (`#X = (2 ^ max C ℵ₀)⁺`), define `F` to be the family of
   2-element clique edge sets `A_S = {e : V | (e.1 : Set X) ⊆ S}` as `S` ranges over all countably
   infinite subsets `S ⊆ X` (`#S = ℵ₀`).
2. **Intersection Avoidance (`|A_{S₁} ∩ A_{S₂}| ≠ 2`):**
   `A_{S₁} ∩ A_{S₂} = A_{S₁ ∩ S₂}`. Whenever two distinct 2-element subsets `e₁ ≠ e₂` lie inside
   `T = S₁ ∩ S₂`, their union `e₁ ∪ e₂ ⊆ T` contains at least `3` distinct vertices `a, b, d`,
   yielding three distinct 2-element subsets `{a, b}, {a, d}, {b, d}` in `A_T`; hence `#A_T` can
   never equal `2`.
3. **Zero-Ordinal Erdős–Rado Tree (`(2 ^ κ)⁺ → (ℵ₀)_C^2`):**
   Using `WellFounded.min` on `@WellOrderingRel`, we extract a well-ordered index type `Idx` of
   cardinality `κ⁺` whose strict initial segments all have cardinality `≤ κ = max C ℵ₀`, and define
   for each `y : X` its greedy color-agreement branch `node y : Idx → X`. If every branch terminated
   at `y`, the stopping-depth color-profile map `Ψ` into `Idx × Set (κ.out × κ.out)` (cardinality
   `≤ 2 ^ κ < #X`) would be injective, contradiction. A non-terminating branch yields `κ⁺`
   pre-homogeneous vertices whose pair colors depend only on the earlier index, and cardinal
   pigeonhole extracts a monochromatic `ℵ₀`-subset.
-/

namespace Erdos603Proofs

open Cardinal Set

noncomputable section

/-- The 2-element subsets of `X`, i.e., edges of the complete graph on `X`. -/
abbrev Edge (X : Type) : Type := {e : Finset X // e.card = 2}

/-- The set of all 2-element subsets contained in `S : Set X`. -/
def cliqueEdges {X : Type} (S : Set X) : Set (Edge X) :=
  {e : Edge X | (e.1 : Set X) ⊆ S}

/-- Any family of 2-element subsets of a set `T` that contains at least two distinct elements
automatically contains at least three distinct elements; hence its cardinality is never `2`. -/
lemma card_cliqueEdges_ne_two {X : Type} (T : Set X) :
    #(↥(cliqueEdges T)) ≠ 2 := by
  classical
  intro hcard
  have hfin_two : #(Fin 2) = (2 : Cardinal.{0}) := by simp
  obtain ⟨equivFin2⟩ := Cardinal.eq.mp (hcard.trans hfin_two.symm)
  let e0 : ↥(cliqueEdges T) := equivFin2.symm 0
  let e1 : ↥(cliqueEdges T) := equivFin2.symm 1
  have he01 : e0 ≠ e1 := by
    intro h
    have : (0 : Fin 2) = 1 := equivFin2.symm.injective h
    omega
  obtain ⟨a, b, hab, he0_eq⟩ := Finset.card_eq_two.mp e0.1.2
  obtain ⟨u, v, huv, he1_eq⟩ := Finset.card_eq_two.mp e1.1.2
  have haT : a ∈ T := e0.2 (by rw [he0_eq]; simp)
  have hbT : b ∈ T := e0.2 (by rw [he0_eq]; simp)
  have huT : u ∈ T := e1.2 (by rw [he1_eq]; simp)
  have hvT : v ∈ T := e1.2 (by rw [he1_eq]; simp)
  have hnot_sub : ¬ (e1.1.1 ⊆ e0.1.1) := by
    intro hsub
    have heq : e1.1.1 = e0.1.1 := Finset.eq_of_subset_of_card_le hsub (by rw [e0.1.2, e1.1.2])
    exact he01 (Subtype.ext (Subtype.ext heq.symm))
  have hex_third : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
    by_cases hu_mem : u ∈ e0.1.1
    · have hv_not : v ∉ e0.1.1 := by
        intro hv_mem
        apply hnot_sub
        rw [he1_eq]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · exact hu_mem
        · rw [Finset.mem_singleton.mp hzv]
          exact hv_mem
      refine ⟨v, hvT, ?_, ?_⟩
      · intro hva; apply hv_not; rw [he0_eq, hva]; simp
      · intro hvb; apply hv_not; rw [he0_eq, hvb]; simp
    · refine ⟨u, huT, ?_, ?_⟩
      · intro hua; apply hu_mem; rw [he0_eq, hua]; simp
      · intro hub; apply hu_mem; rw [he0_eq, hub]; simp
  obtain ⟨c, hcT, hca, hcb⟩ := hex_third
  let f0 : ↥(cliqueEdges T) := ⟨⟨{a, b}, Finset.card_pair hab⟩, by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzb
    · exact haT
    · rw [Finset.mem_singleton.mp hzb]; exact hbT⟩
  let f1 : ↥(cliqueEdges T) := ⟨⟨{a, c}, Finset.card_pair hca.symm⟩, by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzc
    · exact haT
    · rw [Finset.mem_singleton.mp hzc]; exact hcT⟩
  let f2 : ↥(cliqueEdges T) := ⟨⟨{b, c}, Finset.card_pair hcb.symm⟩, by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzc
    · exact hbT
    · rw [Finset.mem_singleton.mp hzc]; exact hcT⟩
  have hf01 : f0 ≠ f1 := by
    intro h
    have hc_in : c ∈ ({a, b} : Finset X) := by
      have hset : ({a, b} : Finset X) = {a, c} := congrArg (fun x ↦ x.1.1) h
      rw [hset]; simp
    rcases Finset.mem_insert.mp hc_in with rfl | hcb'
    · exact hca rfl
    · exact hcb (Finset.mem_singleton.mp hcb')
  have hf02 : f0 ≠ f2 := by
    intro h
    have hc_in : c ∈ ({a, b} : Finset X) := by
      have hset : ({a, b} : Finset X) = {b, c} := congrArg (fun x ↦ x.1.1) h
      rw [hset]; simp
    rcases Finset.mem_insert.mp hc_in with rfl | hcb'
    · exact hca rfl
    · exact hcb (Finset.mem_singleton.mp hcb')
  have hf12 : f1 ≠ f2 := by
    intro h
    have ha_in : a ∈ ({b, c} : Finset X) := by
      have hset : ({a, c} : Finset X) = {b, c} := congrArg (fun x ↦ x.1.1) h
      rw [← hset]; simp
    rcases Finset.mem_insert.mp ha_in with rfl | hac'
    · exact hab rfl
    · exact hca (Finset.mem_singleton.mp hac').symm
  let g : Fin 3 → Fin 2 := fun i ↦
    match i with
    | 0 => equivFin2 f0
    | 1 => equivFin2 f1
    | 2 => equivFin2 f2
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hf01 (equivFin2.injective hij)).elim
    · exact (hf02 (equivFin2.injective hij)).elim
    · exact (hf01 (equivFin2.injective hij.symm)).elim
    · rfl
    · exact (hf12 (equivFin2.injective hij)).elim
    · exact (hf02 (equivFin2.injective hij.symm)).elim
    · exact (hf12 (equivFin2.injective hij.symm)).elim
    · rfl
  have hle := Fintype.card_le_of_injective g hg_inj
  simp at hle

/-- If `#S = ℵ₀`, then `#(cliqueEdges S) = ℵ₀`. -/
lemma card_cliqueEdges_eq_aleph0 {X : Type} {S : Set X} (hS : #S = ℵ₀) :
    #(↥(cliqueEdges S)) = ℵ₀ := by
  classical
  have hnat : #ℕ = ℵ₀ := Cardinal.mk_nat
  obtain ⟨eNat⟩ := Cardinal.eq.mp (hnat.trans hS.symm)
  have hlo : ℵ₀ ≤ #(↥(cliqueEdges S)) := by
    let emb : ℕ → ↥(cliqueEdges S) := fun n ↦
      have hne : (eNat 0).1 ≠ (eNat (n + 1)).1 := by
        intro h
        have : (0 : ℕ) = n + 1 := eNat.injective (Subtype.ext h)
        omega
      ⟨⟨{(eNat 0).1, (eNat (n + 1)).1}, Finset.card_pair hne⟩, by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzn
        · exact (eNat 0).2
        · rw [Finset.mem_singleton.mp hzn]; exact (eNat (n + 1)).2⟩
    have hemb_inj : Function.Injective emb := by
      intro m n hmn
      have hset : ({(eNat 0).1, (eNat (m + 1)).1} : Finset X) =
          {(eNat 0).1, (eNat (n + 1)).1} := congrArg (fun x ↦ x.1.1) hmn
      have hmem : (eNat (m + 1)).1 ∈ ({(eNat 0).1, (eNat (n + 1)).1} : Finset X) := by
        rw [← hset]; simp
      rcases Finset.mem_insert.mp hmem with h0 | hn
      · have : m + 1 = 0 := eNat.injective (Subtype.ext h0)
        omega
      · have : m + 1 = n + 1 := eNat.injective (Subtype.ext (Finset.mem_singleton.mp hn))
        omega
    rw [← hnat]
    exact Cardinal.mk_le_of_injective hemb_inj
  have hhi : #(↥(cliqueEdges S)) ≤ ℵ₀ := by
    let toPair : ↥(cliqueEdges S) → ℕ × ℕ := fun e ↦
      let idxSet : Finset ℕ := e.1.1.attach.image (fun z ↦ eNat.symm ⟨z.1, e.2 z.2⟩)
      have hne : idxSet.Nonempty := by
        obtain ⟨a, b, _, heq⟩ := Finset.card_eq_two.mp e.1.2
        refine ⟨eNat.symm ⟨a, e.2 (by rw [heq]; simp)⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨⟨a, by rw [heq]; simp⟩, Finset.mem_attach _ _, rfl⟩
      (idxSet.min' hne, idxSet.max' hne)
    have htoPair_inj : Function.Injective toPair := by
      intro e₁ e₂ heq
      obtain ⟨a, b, hab, he1⟩ := Finset.card_eq_two.mp e₁.1.2
      let ia : ℕ := eNat.symm ⟨a, e₁.2 (by rw [he1]; simp)⟩
      let ib : ℕ := eNat.symm ⟨b, e₁.2 (by rw [he1]; simp)⟩
      have hiab : ia ≠ ib := by
        intro h
        have := congrArg (fun u ↦ (eNat u).1) h
        simp only [ia, ib, Equiv.apply_symm_apply] at this
        exact hab this
      have hidx_eq : ∀ e : ↥(cliqueEdges S), ∀ u v : X, u ≠ v → (heuv : e.1.1 = {u, v}) →
          e.1.1.attach.image (fun z ↦ eNat.symm ⟨z.1, e.2 z.2⟩) =
            {eNat.symm ⟨u, e.2 (by simp [heuv])⟩,
             eNat.symm ⟨v, e.2 (by simp [heuv])⟩} := by
        intro e u v _ heuv
        ext k
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' : w = u ∨ w = v := by simpa [heuv] using hw
          rcases hw' with rfl | rfl
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨u, by simp [heuv], rfl⟩
          · exact ⟨v, by simp [heuv], rfl⟩
      obtain ⟨c, d, hcd, he2⟩ := Finset.card_eq_two.mp e₂.1.2
      have hset1 := hidx_eq e₁ a b hab he1
      have hset2 := hidx_eq e₂ c d hcd he2
      let S₁ : Finset ℕ := e₁.1.1.attach.image (fun z ↦ eNat.symm ⟨z.1, e₁.2 z.2⟩)
      let S₂ : Finset ℕ := e₂.1.1.attach.image (fun z ↦ eNat.symm ⟨z.1, e₂.2 z.2⟩)
      have hpair_eq : ∀ (F : Finset ℕ) (x y : ℕ) (hne : F.Nonempty),
          F = {x, y} → F = {F.min' hne, F.max' hne} := by
        intro F x y hne hF
        ext k
        have hmin_mem : F.min' hne ∈ F := Finset.min'_mem F hne
        have hmax_mem : F.max' hne ∈ F := Finset.max'_mem F hne
        have hxy : x ≤ y ∨ y ≤ x := le_total x y
        constructor
        · intro hk
          have hk' : k = x ∨ k = y := by simpa [hF] using hk
          have hx_mem : x ∈ F := by simp [hF]
          have hy_mem : y ∈ F := by simp [hF]
          have hmin_le_x := Finset.min'_le F x hx_mem
          have hmin_le_y := Finset.min'_le F y hy_mem
          have hx_le_max := Finset.le_max' F x hx_mem
          have hy_le_max := Finset.le_max' F y hy_mem
          have hmin_cases : F.min' hne = x ∨ F.min' hne = y := by simpa [hF] using hmin_mem
          have hmax_cases : F.max' hne = x ∨ F.max' hne = y := by simpa [hF] using hmax_mem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · intro hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hmin_mem
          · rw [Finset.mem_singleton.mp hk']; exact hmax_mem
      have hne1 : S₁.Nonempty := ⟨ia, by simp [S₁, hset1, ia]⟩
      have hne2 : S₂.Nonempty := ⟨eNat.symm ⟨c, e₂.2 (by rw [he2]; simp)⟩, by simp [S₂, hset2]⟩
      have hS1_minmax : S₁ = {(toPair e₁).1, (toPair e₁).2} :=
        hpair_eq S₁ ia ib hne1 hset1
      have hS2_minmax : S₂ = {(toPair e₂).1, (toPair e₂).2} :=
        hpair_eq S₂ _ _ hne2 hset2
      have hS12 : S₁ = S₂ := by rw [hS1_minmax, hS2_minmax, heq]
      apply Subtype.ext; apply Subtype.ext
      ext z
      constructor
      · intro hz1
        have hk_mem : eNat.symm ⟨z, e₁.2 hz1⟩ ∈ S₂ := by
          rw [← hS12]
          exact Finset.mem_image.mpr ⟨⟨z, hz1⟩, Finset.mem_attach _ _, rfl⟩
        rcases Finset.mem_image.mp hk_mem with ⟨⟨w, hw2⟩, _, hw_eq⟩
        have hzw : w = z := by
          have h1 := congrArg (fun u ↦ (eNat u).1) hw_eq
          simpa only [Equiv.apply_symm_apply] using h1
        rwa [← hzw]
      · intro hz2
        have hk_mem : eNat.symm ⟨z, e₂.2 hz2⟩ ∈ S₁ := by
          rw [hS12]
          exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_attach _ _, rfl⟩
        rcases Finset.mem_image.mp hk_mem with ⟨⟨w, hw1⟩, _, hw_eq⟩
        have hzw : w = z := by
          have h1 := congrArg (fun u ↦ (eNat u).1) hw_eq
          simpa only [Equiv.apply_symm_apply] using h1
        rwa [← hzw]
    calc
      #(↥(cliqueEdges S)) ≤ #(ℕ × ℕ) := Cardinal.mk_le_of_injective htoPair_inj
      _ = ℵ₀ * ℵ₀ := by simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_nat]
      _ = ℵ₀ := Cardinal.mul_eq_self le_rfl
  exact le_antisymm hhi hlo

/-- Existence of a well-ordered index type `Idx : Type` of cardinality `Order.succ κ` whose strict
initial segments all have cardinality at most `κ` (constructed without ordinals via `WellFounded.min`). -/
lemma exists_initial_bounded_wellOrder (κ : Cardinal.{0}) :
    ∃ (Idx : Type) (lt : Idx → Idx → Prop),
      WellFounded lt ∧
      (∀ a b c : Idx, lt a b → lt b c → lt a c) ∧
      (∀ a b : Idx, lt a b ∨ a = b ∨ lt b a) ∧
      #Idx = Order.succ κ ∧
      ∀ a : Idx, #({b : Idx // lt b a}) ≤ κ := by
  classical
  let μ : Cardinal.{0} := Order.succ κ
  let J : Type := μ.out
  let rJ : J → J → Prop := @WellOrderingRel J
  have hwoJ : IsWellOrder J rJ := inferInstance
  have htransJ : ∀ a b c : J, rJ a b → rJ b c → rJ a c :=
    fun a b c hab hbc ↦ @IsTrans.trans J rJ inferInstance a b c hab hbc
  have htrichJ : ∀ a b : J, rJ a b ∨ a = b ∨ rJ b a :=
    fun a b ↦ @trichotomous J rJ inferInstance a b
  have hmkJ : #J = μ := Cardinal.mk_out μ
  let Big : Set J := {a : J | μ ≤ #({b : J // rJ b a})}
  by_cases hBig : Big.Nonempty
  · let a₀ : J := hwoJ.wf.min Big hBig
    have ha₀_mem : a₀ ∈ Big := hwoJ.wf.min_mem Big hBig
    let Idx : Type := {b : J // rJ b a₀}
    let lt : Idx → Idx → Prop := fun u v ↦ rJ u.1 v.1
    have hwfIdx : WellFounded lt := InvImage.wf Subtype.val hwoJ.wf
    have htransIdx : ∀ u v w : Idx, lt u v → lt v w → lt u w :=
      fun u v w huv hvw ↦ htransJ u.1 v.1 w.1 huv hvw
    have htrichIdx : ∀ u v : Idx, lt u v ∨ u = v ∨ lt v u := fun u v ↦ by
      rcases htrichJ u.1 v.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
    have hIdx_ge : μ ≤ #Idx := ha₀_mem
    have hIdx_le : #Idx ≤ μ := by
      rw [← hmkJ]
      exact Cardinal.mk_le_of_injective Subtype.val_injective
    refine ⟨Idx, lt, hwfIdx, htransIdx, htrichIdx, le_antisymm hIdx_le hIdx_ge, fun a ↦ ?_⟩
    have ha_not_Big : a.1 ∉ Big := fun ha_in ↦ hwoJ.wf.not_lt_min Big ha_in a.2
    have hlt_μ : #({b : J // rJ b a.1}) < μ := not_le.mp ha_not_Big
    have hle_κ : #({b : J // rJ b a.1}) ≤ κ := Order.lt_succ_iff.mp hlt_μ
    have hinj : Function.Injective (fun (u : {b : Idx // lt b a}) ↦ (⟨u.1.1, u.2⟩ : {b : J // rJ b a.1})) := by
      intro u₁ u₂ h
      have hval : u₁.1.1 = u₂.1.1 := congrArg (fun x : {b : J // rJ b a.1} ↦ x.1) h
      exact Subtype.ext (Subtype.ext hval)
    exact le_trans (Cardinal.mk_le_of_injective hinj) hle_κ
  · have hBig_empty : ∀ a : J, ¬ (μ ≤ #({b : J // rJ b a})) := fun a ha ↦ hBig ⟨a, ha⟩
    refine ⟨J, rJ, hwoJ.wf, htransJ, htrichJ, hmkJ, fun a ↦ ?_⟩
    exact Order.lt_succ_iff.mp (not_le.mp (hBig_empty a))

/-- Main solution to Erdős Problem #603. -/
public theorem erdos_603_proof :
    ∀ C : Cardinal.{0}, ∃ (V : Type) (F : Set (Set V)),
    (∀ A ∈ F, Cardinal.mk A = ℵ₀) ∧
    F.Pairwise (fun (A B : Set V) ↦ Cardinal.mk ↥(A ∩ B) ≠ 2) ∧
    ⋃₀ F = Set.univ ∧
    ∀ c : V → C.out, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, c x = c y := by
  classical
  intro C
  let κ : Cardinal.{0} := max C ℵ₀
  have hC_le_κ : C ≤ κ := le_max_left C ℵ₀
  have haleph_le_κ : ℵ₀ ≤ κ := le_max_right C ℵ₀
  let lam : Cardinal.{0} := Order.succ ((2 : Cardinal.{0}) ^ κ)
  let X : Type := lam.out
  have hmkX : #X = lam := Cardinal.mk_out lam
  have h2κ_lt_X : (2 : Cardinal.{0}) ^ κ < #X := by
    rw [hmkX]; exact Order.lt_succ _
  have hκ_lt_2κ : κ < (2 : Cardinal.{0}) ^ κ := Cardinal.cantor κ
  have haleph_le_X : ℵ₀ ≤ #X := le_trans haleph_le_κ (le_trans hκ_lt_2κ.le h2κ_lt_X.le)
  let V : Type := Edge X
  let F : Set (Set V) := {A : Set V | ∃ S : Set X, #S = ℵ₀ ∧ A = cliqueEdges S}
  refine ⟨V, F, ?_, ?_, ?_, ?_⟩
  · -- (1) Every A ∈ F has #A = ℵ₀
    rintro A ⟨S, hS, rfl⟩
    exact card_cliqueEdges_eq_aleph0 hS
  · -- (2) Pairwise intersection cardinality ≠ 2
    rintro A ⟨S₁, _, rfl⟩ B ⟨S₂, _, rfl⟩ _
    have hinter : cliqueEdges S₁ ∩ cliqueEdges S₂ = cliqueEdges (S₁ ∩ S₂) := by
      ext e
      simp only [Set.mem_inter_iff, cliqueEdges, Set.subset_inter_iff]
      rfl
    rw [hinter]
    exact card_cliqueEdges_ne_two (S₁ ∩ S₂)
  · -- (3) ⋃₀ F = Set.univ
    ext e
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hnat_le : #ℕ ≤ #X := by rwa [Cardinal.mk_nat]
    obtain ⟨embNat⟩ : Nonempty (ℕ ↪ X) := hnat_le
    let S₀ : Set X := (e.1 : Set X) ∪ Set.range embNat
    have hrange_aleph : #(↥(Set.range embNat)) = ℵ₀ :=
      (Cardinal.mk_congr (Equiv.ofInjective embNat embNat.injective)).symm.trans Cardinal.mk_nat
    have hS₀_ge : ℵ₀ ≤ #S₀ := by
      rw [← hrange_aleph]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_right
    have hfin_e : #(↥(e.1 : Set X)) = (e.1.card : Cardinal.{0}) := by
      rw [Cardinal.mk_fintype]
      simp
    have hS₀_le : #S₀ ≤ ℵ₀ := by
      calc
        #S₀ ≤ #(↥(e.1 : Set X)) + #(↥(Set.range embNat)) := Cardinal.mk_union_le _ _
        _ = (e.1.card : Cardinal.{0}) + ℵ₀ := by rw [hfin_e, hrange_aleph]
        _ = ((2 : ℕ) : Cardinal.{0}) + ℵ₀ := by rw [e.2]
        _ = ℵ₀ := Cardinal.nat_add_aleph0 2
    refine ⟨cliqueEdges S₀, ⟨S₀, le_antisymm hS₀_le hS₀_ge, rfl⟩, ?_⟩
    exact Set.subset_union_left
  · -- (4) Every C.out-coloring has a monochromatic A ∈ F
    intro c
    -- First handle empty C.out vacuously (since V is nonempty)
    obtain ⟨embNatX⟩ : Nonempty (ℕ ↪ X) := (by rwa [Cardinal.mk_nat] : #ℕ ≤ #X)
    have h01_ne : embNatX 0 ≠ embNatX 1 := fun h ↦ by
      have : (0 : ℕ) = 1 := embNatX.injective h
      omega
    let v₀ : V := ⟨{embNatX 0, embNatX 1}, Finset.card_pair h01_ne⟩
    let c₀ : C.out := c v₀
    let col : X → X → C.out := fun x y ↦
      if h : x ≠ y then c ⟨{x, y}, Finset.card_pair h⟩ else c₀
    have hcol_symm : ∀ x y : X, col x y = col y x := by
      intro x y
      by_cases h : x ≠ y
      · have hyx : y ≠ x := h.symm
        dsimp only [col]
        rw [dif_pos h, dif_pos hyx]
        congr 1; apply Subtype.ext; exact Finset.pair_comm x y
      · push_neg at h; subst h; rfl
    obtain ⟨Idx, lt, hwfIdx, htransIdx, htrichIdx, hmkIdx, hinit_le⟩ :=
      exists_initial_bounded_wellOrder κ
    let rX : X → X → Prop := @WellOrderingRel X
    have hwoX : IsWellOrder X rX := inferInstance
    -- Define greedy branch `node y : Idx → X` by well-founded recursion on `lt`
    let stepFn (y : X) (a : Idx) (rec : ∀ b : Idx, lt b a → X) : X :=
      let Cand : Set X :=
        {x : X | ∀ (b : Idx) (hb : lt b a),
          rec b hb ≠ y → x ≠ rec b hb ∧ col (rec b hb) x = col (rec b hb) y}
      have hCand_ne : Cand.Nonempty := ⟨y, fun _ _ hne ↦ ⟨hne.symm, rfl⟩⟩
      hwoX.wf.min Cand hCand_ne
    let node (y : X) : Idx → X := hwfIdx.fix (stepFn y)
    have node_eq (y : X) (a : Idx) :
        node y a = stepFn y a (fun b _ ↦ node y b) :=
      hwfIdx.fix_eq (stepFn y) a
    have node_mem_cand (y : X) (a : Idx) :
        ∀ b : Idx, lt b a → node y b ≠ y →
          node y a ≠ node y b ∧ col (node y b) (node y a) = col (node y b) y := by
      rw [node_eq y a]
      let Cand : Set X :=
        {x : X | ∀ (b : Idx) (hb : lt b a),
          node y b ≠ y → x ≠ node y b ∧ col (node y b) x = col (node y b) y}
      have hCand_ne : Cand.Nonempty := ⟨y, fun _ _ hne ↦ ⟨hne.symm, rfl⟩⟩
      exact hwoX.wf.min_mem Cand hCand_ne
    -- Show that some `y : X` never hits `node y a = y`
    have hex_nonstop : ∃ y : X, ∀ a : Idx, node y a ≠ y := by
      by_contra h_all_stop
      push_neg at h_all_stop
      let stop (y : X) : Idx :=
        hwfIdx.min {a : Idx | node y a = y} (h_all_stop y)
      have hstop_eq (y : X) : node y (stop y) = y :=
        hwfIdx.min_mem {a : Idx | node y a = y} (h_all_stop y)
      have hbefore_stop (y : X) {b : Idx} (hb : lt b (stop y)) : node y b ≠ y :=
        fun hby ↦ hwfIdx.not_lt_min {a : Idx | node y a = y} hby hb
      -- Embed C.out ↪ κ.out and each initial segment {b // lt b a} ↪ κ.out
      have hC_out_le : #(C.out) ≤ #(κ.out) := by
        rw [Cardinal.mk_out, Cardinal.mk_out]; exact hC_le_κ
      obtain ⟨embC⟩ : Nonempty (C.out ↪ κ.out) := hC_out_le
      have hinit_emb : ∀ a : Idx, Nonempty ({b : Idx // lt b a} ↪ κ.out) := fun a ↦ by
        have hle_out : #({b : Idx // lt b a}) ≤ #(κ.out) := by
          rw [Cardinal.mk_out]; exact hinit_le a
        exact hle_out
      let embInit (a : Idx) : {b : Idx // lt b a} ↪ κ.out := Classical.choice (hinit_emb a)
      let Psi : X → Idx × Set (κ.out × κ.out) := fun y ↦
        (stop y,
         {p : κ.out × κ.out |
           ∃ b : {b : Idx // lt b (stop y)},
             p = (embInit (stop y) b, embC (col (node y b.1) y))})
      have hPsi_inj : Function.Injective Psi := by
        intro y₁ y₂ hEq
        have hst : stop y₁ = stop y₂ := congrArg Prod.fst hEq
        have hcol_eq : ∀ b : Idx, lt b (stop y₁) →
            col (node y₁ b) y₁ = col (node y₂ b) y₂ := by
          have haux_init :
              ∀ (a₁ a₂ : Idx) (_ : a₁ = a₂)
                (u₁ : {u : Idx // lt u a₁}) (u₂ : {u : Idx // lt u a₂}),
                embInit a₁ u₁ = embInit a₂ u₂ → u₁.1 = u₂.1 := by
            rintro a _ rfl u₁ u₂ heq
            exact congrArg Subtype.val ((embInit a).injective heq)
          intro b hb
          have hmem₁ : (embInit (stop y₁) ⟨b, hb⟩, embC (col (node y₁ b) y₁)) ∈ (Psi y₁).2 :=
            ⟨⟨b, hb⟩, rfl⟩
          rw [hEq] at hmem₁
          rcases hmem₁ with ⟨b', hb'_eq⟩
          have hfst : embInit (stop y₁) ⟨b, hb⟩ = embInit (stop y₂) b' :=
            congrArg Prod.fst hb'_eq
          have hsnd : embC (col (node y₁ b) y₁) = embC (col (node y₂ b'.1) y₂) :=
            congrArg Prod.snd hb'_eq
          have hb_val : b = b'.1 := haux_init (stop y₁) (stop y₂) hst ⟨b, hb⟩ b' hfst
          rw [hb_val] at hsnd ⊢
          exact embC.injective hsnd
        -- Strong induction on d : Idx showing lt d (stop y₁) ∨ d = stop y₁ → node y₁ d = node y₂ d
        have hnode_agree : ∀ d : Idx, (lt d (stop y₁) ∨ d = stop y₁) → node y₁ d = node y₂ d := by
          intro d
          refine @WellFounded.induction Idx lt hwfIdx
            (fun d ↦ (lt d (stop y₁) ∨ d = stop y₁) → node y₁ d = node y₂ d) d
            fun d ih hd ↦ ?_
          have hlt_trans : ∀ b : Idx, lt b d → lt b (stop y₁) := by
            intro b hbd
            rcases hd with hd_lt | rfl
            · exact htransIdx b d (stop y₁) hbd hd_lt
            · exact hbd
          have hCand_same :
              {x : X | ∀ (b : Idx) (_ : lt b d),
                node y₁ b ≠ y₁ → x ≠ node y₁ b ∧ col (node y₁ b) x = col (node y₁ b) y₁} =
              {x : X | ∀ (b : Idx) (_ : lt b d),
                node y₂ b ≠ y₂ → x ≠ node y₂ b ∧ col (node y₂ b) x = col (node y₂ b) y₂} := by
            ext x
            constructor
            · intro hx b hbd _
              have hb1 : lt b (stop y₁) := hlt_trans b hbd
              have hny1 : node y₁ b ≠ y₁ := hbefore_stop y₁ hb1
              have heq_b : node y₁ b = node y₂ b := ih b hbd (Or.inl hb1)
              obtain ⟨hx_ne, hx_col⟩ := hx b hbd hny1
              refine ⟨by rwa [← heq_b], ?_⟩
              calc
                col (node y₂ b) x = col (node y₁ b) x := by rw [heq_b]
                _ = col (node y₁ b) y₁ := hx_col
                _ = col (node y₂ b) y₂ := hcol_eq b hb1
            · intro hx b hbd _
              have hb1 : lt b (stop y₁) := hlt_trans b hbd
              have hb2 : lt b (stop y₂) := hst ▸ hb1
              have hny2 : node y₂ b ≠ y₂ := hbefore_stop y₂ hb2
              have heq_b : node y₁ b = node y₂ b := ih b hbd (Or.inl hb1)
              obtain ⟨hx_ne, hx_col⟩ := hx b hbd hny2
              refine ⟨by rwa [heq_b], ?_⟩
              calc
                col (node y₁ b) x = col (node y₂ b) x := by rw [heq_b]
                _ = col (node y₂ b) y₂ := hx_col
                _ = col (node y₁ b) y₁ := (hcol_eq b hb1).symm
          rw [node_eq y₁ d, node_eq y₂ d]
          dsimp only [stepFn]
          congr 1
        have h_at_stop := hnode_agree (stop y₁) (Or.inr rfl)
        rw [hstop_eq y₁, hst, hstop_eq y₂] at h_at_stop
        exact h_at_stop
      -- Cardinal upper bound on `Idx × Set (κ.out × κ.out)`
      have hpair_card : #(κ.out × κ.out) = κ := by
        simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_out]
        exact Cardinal.mul_eq_self haleph_le_κ
      have hset_card : #(Set (κ.out × κ.out)) = (2 : Cardinal.{0}) ^ κ := by
        rw [Cardinal.mk_set, hpair_card]
      have hIdx_le_2κ : #Idx ≤ (2 : Cardinal.{0}) ^ κ := by
        rw [hmkIdx]
        exact Order.succ_le_iff.mpr hκ_lt_2κ
      have haleph_le_2κ : ℵ₀ ≤ (2 : Cardinal.{0}) ^ κ :=
        le_trans haleph_le_κ hκ_lt_2κ.le
      have hcod_le : #(Idx × Set (κ.out × κ.out)) ≤ (2 : Cardinal.{0}) ^ κ := by
        simp only [Cardinal.mk_prod, Cardinal.lift_id, hset_card]
        calc
          #Idx * (2 : Cardinal.{0}) ^ κ ≤ (2 : Cardinal.{0}) ^ κ * (2 : Cardinal.{0}) ^ κ :=
            mul_le_mul' hIdx_le_2κ le_rfl
          _ = (2 : Cardinal.{0}) ^ κ := Cardinal.mul_eq_self haleph_le_2κ
      have hX_le : #X ≤ (2 : Cardinal.{0}) ^ κ :=
        le_trans (Cardinal.mk_le_of_injective hPsi_inj) hcod_le
      exact not_lt_of_ge hX_le h2κ_lt_X
    obtain ⟨y, hy_nonstop⟩ := hex_nonstop
    have hnode_inj : Function.Injective (node y) := by
      intro a₁ a₂ heq
      rcases htrichIdx a₁ a₂ with hlt | rfl | hgt
      · exact ((node_mem_cand y a₂ a₁ hlt (hy_nonstop a₁)).1 heq.symm).elim
      · rfl
      · exact ((node_mem_cand y a₁ a₂ hgt (hy_nonstop a₂)).1 heq).elim
    let g : Idx → C.out := fun b ↦ col (node y b) y
    -- Show some color fiber `g ⁻¹' {k₀}` is infinite
    have hex_inf_fiber : ∃ k₀ : C.out, (g ⁻¹' {k₀}).Infinite := by
      by_contra h_all_fin
      push_neg at h_all_fin
      have hfin_emb : ∀ k : C.out, ∃ f : ↥(g ⁻¹' {k}) → ℕ, Function.Injective f := by
        intro k
        have : Finite ↥(g ⁻¹' {k}) := (h_all_fin k).to_subtype
        cases nonempty_fintype ↥(g ⁻¹' {k})
        exact ⟨fun u ↦ (Fintype.equivFin _ u).1,
          fun u₁ u₂ h ↦ (Fintype.equivFin _).injective (Fin.ext h)⟩
      choose fibEmb hfibEmb_inj using hfin_emb
      let phi : Idx → C.out × ℕ := fun a ↦ (g a, fibEmb (g a) ⟨a, rfl⟩)
      have hphi_inj : Function.Injective phi := by
        have haux_fib :
            ∀ (k₁ k₂ : C.out) (_ : k₁ = k₂)
              (u₁ : ↥(g ⁻¹' {k₁})) (u₂ : ↥(g ⁻¹' {k₂})),
              fibEmb k₁ u₁ = fibEmb k₂ u₂ → u₁.1 = u₂.1 := by
          rintro k _ rfl u₁ u₂ heq
          exact congrArg Subtype.val (hfibEmb_inj k heq)
        intro a₁ a₂ hEq
        have hg12 : g a₁ = g a₂ := congrArg Prod.fst hEq
        have hsnd : fibEmb (g a₁) ⟨a₁, rfl⟩ = fibEmb (g a₂) ⟨a₂, rfl⟩ := congrArg Prod.snd hEq
        exact haux_fib (g a₁) (g a₂) hg12 ⟨a₁, rfl⟩ ⟨a₂, rfl⟩ hsnd
      have hIdx_le_κ : #Idx ≤ κ := by
        calc
          #Idx ≤ #(C.out × ℕ) := Cardinal.mk_le_of_injective hphi_inj
          _ = C * ℵ₀ := by
            simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_out, Cardinal.mk_nat]
          _ ≤ κ * κ := mul_le_mul' hC_le_κ haleph_le_κ
          _ = κ := Cardinal.mul_eq_self haleph_le_κ
      rw [hmkIdx] at hIdx_le_κ
      exact not_lt_of_ge hIdx_le_κ (Order.lt_succ κ)
    obtain ⟨k₀, hk₀_inf⟩ := hex_inf_fiber
    let natInFib : ℕ ↪ ↥(g ⁻¹' {k₀}) := hk₀_inf.natEmbedding
    let S : Set X := Set.range (fun n : ℕ ↦ node y (natInFib n).1)
    have hS_inj : Function.Injective (fun n : ℕ ↦ node y (natInFib n).1) :=
      fun m n h ↦ natInFib.injective (Subtype.ext (hnode_inj h))
    have hS_card : #S = ℵ₀ :=
      (Cardinal.mk_congr (Equiv.ofInjective _ hS_inj)).symm.trans Cardinal.mk_nat
    refine ⟨cliqueEdges S, ⟨S, hS_card, rfl⟩, ?_⟩
    -- Prove every edge in `cliqueEdges S` has color `k₀`
    suffices hmono : ∀ e ∈ cliqueEdges S, c e = k₀ by
      intro e₁ he₁ e₂ he₂
      rw [hmono e₁ he₁, hmono e₂ he₂]
    intro e he
    obtain ⟨u, v, huv, he_uv⟩ := Finset.card_eq_two.mp e.2
    have huS : u ∈ S := he (by rw [he_uv]; simp)
    have hvS : v ∈ S := he (by rw [he_uv]; simp)
    rcases huS with ⟨m, hm⟩
    rcases hvS with ⟨n, hn⟩
    have hmn : m ≠ n := by
      intro h; subst h; exact huv (hm.symm.trans hn)
    let a₁ : Idx := (natInFib m).1
    let a₂ : Idx := (natInFib n).1
    have ha₁_col : col (node y a₁) y = k₀ := (natInFib m).2
    have ha₂_col : col (node y a₂) y = k₀ := (natInFib n).2
    have ha12_ne : a₁ ≠ a₂ := fun h ↦ hmn (natInFib.injective (Subtype.ext h))
    have hce_eq_col : c e = col u v := by
      dsimp only [col]
      rw [dif_pos huv]
      congr 1; apply Subtype.ext; exact he_uv
    rw [hce_eq_col, ← hm, ← hn]
    rcases htrichIdx a₁ a₂ with hlt | heq | hgt
    · rw [(node_mem_cand y a₂ a₁ hlt (hy_nonstop a₁)).2]
      exact ha₁_col
    · exact (ha12_ne heq).elim
    · rw [hcol_symm, (node_mem_cand y a₁ a₂ hgt (hy_nonstop a₂)).2]
      exact ha₂_col

end

end Erdos603Proofs
