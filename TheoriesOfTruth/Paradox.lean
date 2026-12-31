/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Basic

/-!
# The paradoxes of truth in abstract theories

A theory is given by its sentences, an implication, and the set of its theorems. Of the logic we
only assume modus ponens and the two axiom schemes `A → (B → A)` and
`(A → (B → C)) → ((A → B) → (A → C))`. So the results hold for classical, intuitionistic and minimal
logic. Truth is an operation `T` on sentences: `T A` stands for the sentence that applies the truth
predicate to a name of `A`. Self-reference is assumed only in the form that is used: one sentence
that is equivalent to a given context of its own truth.

## Main statements

* `Theory.curry`: **Curry's paradox**. A theory with the T-schema for the sentence
  `C ↔ (T C → A)` proves `A`.
* `Theory.liar`: **the Liar**. A theory with the T-schema for the sentence `L ↔ ¬ T L` proves `⊥`.
* `Theory.not_tSchema`: a theory with the diagonal property that does not prove everything does not
  prove all instances of the T-schema.
* `Theory.montague`: **Montague's theorem**. Half of the T-schema, `T A → A`, is already
  inconsistent together with the rule that infers `T A` from `A`.

## References

* A. Tarski, *Der Wahrheitsbegriff in den formalisierten Sprachen*, Studia Philosophica 1, 1935
* H. B. Curry, *The inconsistency of certain formal logics*, Journal of Symbolic Logic 7, 1942
* R. Montague, *Syntactical treatments of modality, with corollaries on reflexion principles and
  finite axiomatizability*, Acta Philosophica Fennica 16, 1963
* J. Beall, M. Glanzberg and E. Ripley, *Liar Paradox*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace TheoriesOfTruth

/-- A theory in a language with an implication `imp` and a truth operation `T`: the set of its
theorems is closed under modus ponens and contains the axioms of positive implicational logic. -/
structure Theory (F : Type*) where
  /-- The implication. -/
  imp : F → F → F
  /-- The sentence that says that the given sentence is true. -/
  T : F → F
  /-- The theorems. -/
  Pr : F → Prop
  /-- Modus ponens. -/
  mp {A B : F} : Pr (imp A B) → Pr A → Pr B
  /-- The axiom scheme `A → (B → A)`. -/
  ax₁ (A B : F) : Pr (imp A (imp B A))
  /-- The axiom scheme `(A → (B → C)) → ((A → B) → (A → C))`. -/
  ax₂ (A B C : F) : Pr (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))

namespace Theory

variable {F : Type*} (Θ : Theory F) {A B C : F}

/-- The theory proves that `A` and `B` are equivalent. -/
def Equiv (A B : F) : Prop := Θ.Pr (Θ.imp A B) ∧ Θ.Pr (Θ.imp B A)

/-- The theory proves the T-biconditional for `A`. -/
def TSentence (A : F) : Prop := Θ.Equiv (Θ.T A) A

/-- **The diagonal property** for contexts of truth: for each sentence `A` there is a sentence `C`
that is equivalent to `T C → A`. In arithmetic this follows from the diagonal lemma. -/
def Diagonal : Prop := ∀ A, ∃ C, Θ.Equiv C (Θ.imp (Θ.T C) A)

variable {Θ}

/-- Provable implications are transitive. -/
theorem Pr.imp_trans (h : Θ.Pr (Θ.imp A B)) (h' : Θ.Pr (Θ.imp B C)) : Θ.Pr (Θ.imp A C) :=
  Θ.mp (Θ.mp (Θ.ax₂ A B C) (Θ.mp (Θ.ax₁ _ A) h')) h

/-- Contraction: a premise that is used twice is assumed once. -/
theorem Pr.contract (h : Θ.Pr (Θ.imp A (Θ.imp A B))) : Θ.Pr (Θ.imp A B) :=
  Θ.mp (Θ.mp (Θ.ax₂ A A B) h) (Θ.mp (Θ.mp (Θ.ax₂ A (Θ.imp A A) A) (Θ.ax₁ A _)) (Θ.ax₁ A A))

/-- **Curry's paradox.** If `C` says "if `C` is true, then `A`", and the theory proves the
T-biconditional for `C`, then it proves `A`. -/
theorem curry (hC : Θ.Equiv C (Θ.imp (Θ.T C) A)) (hT : Θ.TSentence C) : Θ.Pr A := by
  have h : Θ.Pr (Θ.imp (Θ.T C) A) := (hT.1.imp_trans hC.1).contract
  exact Θ.mp h (Θ.mp hT.2 (Θ.mp hC.2 h))

/-- **The Liar.** Let `bot` be any sentence and read `A → bot` as the negation of `A`. If `L` says
"`L` is not true", and the theory proves the T-biconditional for `L`, then it proves `bot`. This is
the case of Curry's paradox in which the consequent is absurd. -/
theorem liar {bot L : F} (hL : Θ.Equiv L (Θ.imp (Θ.T L) bot)) (hT : Θ.TSentence L) : Θ.Pr bot :=
  curry hL hT

/-- **No consistent theory with self-reference contains its own T-schema.** If a theory has the
diagonal property and there is a sentence that it does not prove, then there is a sentence whose
T-biconditional it does not prove. -/
theorem not_tSchema (h : Θ.Diagonal) (hA : ¬ Θ.Pr A) : ∃ C, ¬ Θ.TSentence C := by
  obtain ⟨C, hC⟩ := h A
  exact ⟨C, fun hT => hA (curry hC hT)⟩

/-- **Montague's theorem.** A theory proves `T L → L` for a sentence `L` that says that it is not
true, and it proves that its theorems are true. Then it proves `bot`. -/
theorem montague {bot L : F} (hL : Θ.Equiv L (Θ.imp (Θ.T L) bot))
    (out : Θ.Pr (Θ.imp (Θ.T L) L)) (nec : ∀ A, Θ.Pr A → Θ.Pr (Θ.T A)) : Θ.Pr bot := by
  have h : Θ.Pr (Θ.imp (Θ.T L) bot) := (out.imp_trans hL.1).contract
  exact Θ.mp h (nec L (Θ.mp hL.2 h))

/-- A sentence that says of itself that it is true, a truth-teller, does no harm to the T-schema:
its T-biconditional is what it says. -/
theorem tSentence_of_truthTeller (h : Θ.Equiv A (Θ.T A)) : Θ.TSentence A := ⟨h.2, h.1⟩

end Theory

end TheoriesOfTruth
