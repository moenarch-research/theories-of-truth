/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TheoriesOfTruth
import Mathlib.Tactic.IntervalCases

/-! Two checks case by case.

Patterns of reference on small sets, by Lean's kernel. A pattern `R` tells which sentences a
sentence talks about, and each sentence says that all these are not true.

The three evaluation schemes on sentences without quantifiers about two names. They are compared
with the usual tables for three values. -/

namespace TheoriesOfTruthTest.Exhaustive

open TheoriesOfTruth

/-- The number of ways to give the sentences fitting truth values. -/
def solutions {n : ℕ} (R : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun v : Fin n → Bool =>
    ∀ x, v x = true ↔ ∀ y, R x y = true → ¬ v y = true).card

/-- The count is about `Solves`. -/
theorem solutions_ne_zero_iff {n : ℕ} (R : Fin n → Fin n → Bool) :
    solutions R ≠ 0 ↔ ∃ v : Fin n → Bool, Solves (fun x y => R x y = true) fun x => v x = true := by
  simp [solutions, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Solves, FitsAt]

/-- The 16 patterns on two sentences. There is no solution iff one sentence talks about itself and
is not silenced by the other: the other does not appear in what it says, or talks about itself
too. -/
example : ∀ a b c d : Bool, solutions ![![a, b], ![c, d]] = 0 ↔
    (a ∧ (¬ b ∨ d)) ∨ (d ∧ (¬ c ∨ a)) := by decide +kernel

/-- The circle of `n + 1` sentences, each of which talks about the next one only. -/
def next (n : ℕ) (x y : Fin (n + 1)) : Bool := y = x + 1

/-- Circles of 1, …, 6 sentences, each of which says that the next is not true: two solutions if the
length is even, and none if it is odd. -/
example : solutions (next 0) = 0 ∧ solutions (next 1) = 2 ∧ solutions (next 2) = 0 ∧
    solutions (next 3) = 2 ∧ solutions (next 4) = 0 ∧ solutions (next 5) = 2 := by
  decide +kernel

/-- All 512 patterns on three sentences: if there is no loop and no circle of length three, there is
a solution. -/
example : ∀ R : Fin 3 → Fin 3 → Bool, (∀ x, R x x = false) →
    ¬ (R 0 1 ∧ R 1 2 ∧ R 2 0) → ¬ (R 0 2 ∧ R 2 1 ∧ R 1 0) → solutions R ≠ 0 := by decide +kernel

/-- If a sentence talks only about later ones, there is exactly one solution, as
`existsUnique_solves` says. -/
example : ∀ R : Fin 3 → Fin 3 → Bool, (∀ x y, R x y → x < y) → solutions R = 1 := by decide +kernel

/-! ### The evaluation schemes -/

section Schemes

/-- Combinations of `T a` and `T b` by negation and conjunction. -/
inductive Comb
  /-- What the name denotes is true. -/
  | tr (i : Bool)
  /-- Negation. -/
  | neg (p : Comb)
  /-- Conjunction. -/
  | and (p q : Comb)

/-- A signature with two names. -/
abbrev sig : Signature := ⟨Bool, Empty, Empty.elim⟩

/-- The combination as a sentence. -/
def Comb.sentence : Comb → Sentence sig
  | tr i => .tr (.name i)
  | neg p => .neg p.sentence
  | and p q => .and p.sentence q.sentence

/-- The table of the strong Kleene scheme. The numbers 0, 1 and 2 stand for "false", "no value" and
"true", and the conjunction is the minimum. -/
def Comb.strong (v : Bool → ℕ) : Comb → ℕ
  | tr i => v i
  | neg p => 2 - p.strong v
  | and p q => min (p.strong v) (q.strong v)

/-- The table of the weak Kleene scheme: no value for a part means no value for the whole. -/
def Comb.weak (v : Bool → ℕ) : Comb → ℕ
  | tr i => v i
  | neg p => 2 - p.weak v
  | and p q => if p.weak v = 1 ∨ q.weak v = 1 then 1 else p.weak v * q.weak v / 2

/-- The number for a truth value. -/
def num (b : Bool) : ℕ := if b then 2 else 0

/-- `w` fills the gaps of `v`. -/
abbrev Fills (v : Bool → ℕ) (w : Bool → Bool) : Prop := ∀ i, v i = 1 ∨ v i = num (w i)

/-- Supervaluation: compute with 0 and 2 for all ways to fill the gaps. If the results agree, this
is the value, otherwise there is none. -/
def Comb.super (v : Bool → ℕ) (p : Comb) : ℕ :=
  if ∀ w, Fills v w → p.strong (fun i => num (w i)) = 0 then 0
  else if ∀ w, Fills v w → p.strong (fun i => num (w i)) = 2 then 2 else 1

variable {M : GroundModel sig}

/-- The partial extension that gives the two named things the values `v` and says nothing about
others. -/
def ext (M : GroundModel sig) (v : Bool → ℕ) : Partial M.Dom :=
  ({d | ∃ i, M.name i = d ∧ v i = 2}, {d | ∃ i, M.name i = d ∧ v i = 0})

theorem mem_side (hM : Function.Injective M.name) {v : Bool → ℕ} {i b : Bool} :
    M.name i ∈ side (ext M v) b ↔ v i = num b := by
  have h (k : ℕ) : (∃ j, M.name j = M.name i ∧ v j = k) ↔ v i = k :=
    ⟨fun ⟨j, hj, h⟩ => hM hj ▸ h, fun h => ⟨i, rfl, h⟩⟩
  cases b with
  | true => exact h 2
  | false => exact h 0

theorem strong_le (v : Bool → ℕ) (hv : ∀ i, v i ≤ 2) (p : Comb) : p.strong v ≤ 2 := by
  induction p with
  | tr i => exact hv i
  | neg p => exact Nat.sub_le _ _
  | and p q ih _ => exact (min_le_left _ _).trans ih

theorem weak_le (v : Bool → ℕ) (hv : ∀ i, v i ≤ 2) (p : Comb) : p.weak v ≤ 2 := by
  induction p with
  | tr i => exact hv i
  | neg p => exact Nat.sub_le _ _
  | and p q ih₁ ih₂ =>
    simp only [Comb.weak]
    split_ifs
    · simp
    · exact Nat.div_le_of_le_mul (Nat.mul_le_mul ih₁ ih₂)

/-- The strong Kleene scheme of the library follows the first table. -/
theorem strong_iff (hM : Function.Injective M.name) (v : Bool → ℕ) (hv : ∀ i, v i ≤ 2) (p : Comb)
    (b : Bool) : (strongKleene M).val (ext M v) p.sentence b ↔ p.strong v = num b := by
  change p.sentence.Strong M (ext M v) ![] b ↔ _
  induction p generalizing b with
  | tr i => exact mem_side hM
  | neg p ih =>
    have := strong_le v hv p
    cases b <;> simp only [Comb.sentence, Formula.Strong, ih, Comb.strong, num] <;> grind
  | and p q ih₁ ih₂ =>
    have := strong_le v hv p
    have := strong_le v hv q
    cases b <;> simp only [Comb.sentence, Formula.Strong, ih₁, ih₂, Comb.strong, num] <;> grind

/-- The weak Kleene scheme of the library follows the second table. -/
theorem weak_iff (hM : Function.Injective M.name) (v : Bool → ℕ) (hv : ∀ i, v i ≤ 2) (p : Comb)
    (b : Bool) : (weakKleene M).val (ext M v) p.sentence b ↔ p.weak v = num b := by
  change p.sentence.Weak M (ext M v) ![] b ↔ _
  induction p generalizing b with
  | tr i => exact mem_side hM
  | neg p ih =>
    have := weak_le v hv p
    cases b <;> simp only [Comb.sentence, Formula.Weak, ih, Comb.weak, num] <;> grind
  | and p q ih₁ ih₂ =>
    have h₁ := weak_le v hv p
    have h₂ := weak_le v hv q
    cases b <;> simp only [Comb.sentence, Formula.Weak, ih₁, ih₂, Comb.weak, num,
      Bool.exists_bool] <;>
      generalize p.weak v = x at * <;> generalize q.weak v = y at * <;>
      interval_cases x <;> interval_cases y <;> simp

/-- Classical truth of a combination, computed with the numbers 0 and 2. -/
theorem true_iff (h : Set M.Dom) (w : Bool → Bool) (hw : ∀ i, M.name i ∈ h ↔ w i = true)
    (p : Comb) (b : Bool) :
    (M.True h p.sentence ↔ b = true) ↔ p.strong (fun i => num (w i)) = num b := by
  classical
  have key : p.strong (fun i => num (w i)) = num (decide (M.True h p.sentence)) := by
    induction p with
    | tr i => simp [Comb.strong, Comb.sentence, GroundModel.den, Term.eval, hw]
    | neg p ih =>
      simp only [Comb.strong, ih, Comb.sentence, GroundModel.true_neg]
      by_cases h : M.True h p.sentence <;> simp [h, num]
    | and p q ih₁ ih₂ =>
      have : M.True h (Comb.and p q).sentence ↔ M.True h p.sentence ∧ M.True h q.sentence := .rfl
      simp only [Comb.strong, ih₁, ih₂, this]
      by_cases h₁ : M.True h p.sentence <;> by_cases h₂ : M.True h q.sentence <;> simp [h₁, h₂, num]
  rw [key]
  cases b <;> by_cases hp : M.True h p.sentence <;> simp [hp, num]

/-- The supervaluation scheme of the library follows the third table. -/
theorem super_iff (hM : Function.Injective M.name) (v : Bool → ℕ) (hv : ∀ i, v i ≤ 2) (p : Comb)
    (b : Bool) : (supervaluation M).val (ext M v) p.sentence b ↔ p.super v = num b := by
  classical
  have h₁ : (supervaluation M).val (ext M v) p.sentence b ↔
      ∀ w, Fills v w → p.strong (fun i => num (w i)) = num b := by
    constructor
    · intro h w hw
      refine (true_iff {d | ∃ i, M.name i = d ∧ w i = true} w
        (fun i => ⟨fun ⟨j, hj, h⟩ => hM hj ▸ h, fun h => ⟨i, rfl, h⟩⟩) p b).mp (h _ ?_ ?_)
      · rintro _ ⟨i, rfl, hi⟩
        have := hw i
        exact ⟨i, rfl, by grind [num]⟩
      · refine Set.disjoint_left.mpr ?_
        rintro _ ⟨i, rfl, hi⟩ ⟨j, hj, hj'⟩
        have := hw i
        obtain rfl := hM hj
        grind [num]
    · intro h g hg hg'
      refine (true_iff g (fun i => decide (M.name i ∈ g)) (by simp) p b).mpr (h _ fun i => ?_)
      have h₂ := hv i
      have h₃ : v i = 2 → M.name i ∈ g := fun h => hg ⟨i, rfl, h⟩
      have h₄ : v i = 0 → M.name i ∉ g := fun h h' => Set.disjoint_left.mp hg' h' ⟨i, rfl, h⟩
      grind [num]
  have h₂ : ∃ w, Fills v w := ⟨fun i => v i = 2, fun i => by have := hv i; grind [num]⟩
  obtain ⟨w, hw⟩ := h₂
  rw [h₁, Comb.super]
  split_ifs with h₃ h₄
  · cases b with
    | false => exact iff_of_true h₃ rfl
    | true =>
      refine iff_of_false (fun h => ?_) (by decide)
      exact absurd ((h₃ w hw).symm.trans (h w hw)) (by decide)
  · cases b with
    | false => exact iff_of_false h₃ (by decide)
    | true => exact iff_of_true h₄ rfl
  · cases b with
    | false => exact iff_of_false h₃ (by decide)
    | true => exact iff_of_false h₄ (by decide)

/-- The combinations in which negation and conjunction are nested at most `n` times. -/
def combs : ℕ → List Comb
  | 0 => [.tr false, .tr true]
  | n + 1 => combs n ++ (combs n).map .neg ++ (combs n).flatMap fun p => (combs n).map p.and

/-- The nine ways to give the values 0, 1 and 2 to two names. -/
def values : List (Bool → ℕ) :=
  (List.range 9).map fun k i => if i then k / 3 else k % 3

/-- `x` is no value or the same as `y`. -/
def le (x y : ℕ) : Bool := x = 1 || x = y

-- The weak scheme says less than the strong one, and this one less than supervaluation. Without
-- gaps the three agree.
#guard (combs 0).length = 2 && (combs 1).length = 8 && (combs 2).length = 80
#guard values.all fun v => (combs 2).all fun p =>
  le (p.weak v) (p.strong v) && le (p.strong v) (p.super v) &&
    (v false = 1 || v true = 1 || (p.weak v = p.strong v && p.strong v = p.super v))

-- They differ from each other: on "`T a` and `T b`" with `T a` false and no value for `T b`, and on
-- "`T a` and not `T a`" without a value for `T a`.
#guard (Comb.and (.tr false) (.tr true)).weak (fun i => if i then 1 else 0) = 1 &&
  (Comb.and (.tr false) (.tr true)).strong (fun i => if i then 1 else 0) = 0
#guard (Comb.and (.tr false) (.neg (.tr false))).strong (fun _ => 1) = 1 &&
  (Comb.and (.tr false) (.neg (.tr false))).super (fun _ => 1) = 0

end Schemes

end TheoriesOfTruthTest.Exhaustive
