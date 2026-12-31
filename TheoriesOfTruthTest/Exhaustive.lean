/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TheoriesOfTruth

/-! Patterns of reference on small sets, checked one by one by Lean's kernel. A pattern `R` tells
which sentences a sentence talks about, and each sentence says that all these are not true. -/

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

end TheoriesOfTruthTest.Exhaustive
