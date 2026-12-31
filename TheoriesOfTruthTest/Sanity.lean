/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TheoriesOfTruth

/-! Sanity checks: positive and negative instances of the definitions, models that meet the
hypotheses of the main theorems, and examples that show that hypotheses are needed. -/

namespace TheoriesOfTruthTest.Sanity

open TheoriesOfTruth

/-! ### Abstract theories -/

/-- Classical truth tables with `T A := A`: this theory is consistent and proves the whole T-schema.
So it cannot have the diagonal property. -/
def plain : Theory Bool where
  imp a b := !a || b
  T a := a
  Pr a := a = true
  mp {a b} := by revert a b; decide
  ax₁ := by decide
  ax₂ := by decide

theorem plain_tSchema (A : Bool) : plain.TSentence A := by
  unfold Theory.TSentence Theory.Equiv
  revert A
  simp only [plain]
  decide

example : ¬ plain.Pr false ∧ ¬ plain.Diagonal := by
  refine ⟨Bool.false_ne_true, fun h => ?_⟩
  obtain ⟨C, hC⟩ := Theory.not_tSchema h (A := false) Bool.false_ne_true
  exact hC (plain_tSchema C)

/-- The same truth tables with a predicate that applies to every sentence: this theory is consistent
and has the diagonal property, so the hypotheses of `not_tSchema` can be met. The T-biconditional
fails for the false sentence. The rule from `A` to `T A` holds too. -/
def allTrue : Theory Bool := { plain with T := fun _ => true }

example : allTrue.Diagonal ∧ ¬ allTrue.Pr false ∧ ¬ allTrue.TSentence false ∧
    ∀ A, allTrue.Pr A → allTrue.Pr (allTrue.T A) := by
  refine ⟨fun A => ⟨A, ?_⟩, Bool.false_ne_true, ?_, fun _ _ => rfl⟩
  · unfold Theory.Equiv
    revert A
    simp only [allTrue, plain]
    decide
  · unfold Theory.TSentence Theory.Equiv
    simp only [allTrue, plain]
    decide

/-- **Contraction is needed.** In Łukasiewicz's logic with the three values 0, 1/2 and 1 (here 0, 1
and 2) let `T A := A`. Modus ponens, the first axiom and transitivity of the implication hold, the
T-schema holds, and the value 1/2 is a Liar: it is equivalent to its own negation. Still 0 is not a
theorem. Only the second axiom scheme fails. -/
def luk (a b : Fin 3) : Fin 3 := if a ≤ b then 2 else 2 - a + b

example : (∀ a b, luk a b = 2 → a = 2 → b = 2) ∧ (∀ a b, luk a (luk b a) = 2) ∧
    (∀ a b c, luk (luk a b) (luk (luk b c) (luk a c)) = 2) ∧
    (luk 1 (luk 1 0) = 2 ∧ luk (luk 1 0) 1 = 2) ∧
    ¬ ∀ a b c, luk (luk a (luk b c)) (luk (luk a b) (luk a c)) = 2 := by decide

/-! ### Substitution and quotation -/

abbrev sig : Signature := ⟨ℕ, Empty, Empty.elim⟩

/-- Substitution puts a name for the variable, also under a quantifier, but does not touch
quotations. -/
example : (Formula.all (.eq (.var 1) (.var 0)) : Formula sig 1).inst (.name 5) =
    .all (.eq (.name 5) (.var 0)) := rfl

example (A : Sentence sig) : (Formula.tr (.quote A) : Formula sig 1).inst (.name 5) =
    .tr (.quote A) := rfl

/-! ### Models -/

instance : Infinite sig.Name := inferInstanceAs (Infinite ℕ)
instance : Countable sig.Name := inferInstanceAs (Countable ℕ)
instance : IsEmpty sig.Rel := inferInstanceAs (IsEmpty Empty)

/-- A model in which every name denotes the same harmless sentence is not self-referential. -/
def dull : GroundModel sig :=
  ⟨Sentence sig, id, Function.injective_id, fun _ => .eq (.name 0) (.name 0), fun r => r.elim⟩

example : ¬ dull.SelfReferential := fun h => by
  obtain ⟨c, hc⟩ := h (.tr (.var 0))
  have hc : (.eq (.name 0) (.name 0) : Sentence sig) = .tr (.name c) := hc
  cases hc

/-- Self-referential models exist, and they contain a Liar and a truth-teller. So the hypotheses of
the theorems about them can be met. -/
example : ∃ M : GroundModel sig, M.SelfReferential ∧ (∃ c, M.IsLiar c) ∧
    ∃ c, M.IsTruthTeller c := by
  obtain ⟨name, h⟩ := exists_selfReferential sig fun r => r.elim
  exact ⟨_, h, h.exists_isLiar, h.exists_isTruthTeller⟩

/-- A formula can define truth for some sentences: `x = x` does it for the true ones. -/
example (M : GroundModel sig) (h : Set M.Dom) :
    M.Defines h (.eq (.var 0) (.var 0)) {A | M.True h A} := fun _ hA => iff_of_true rfl hA

/-! ### The T-schema without self-reference -/

abbrev quoteSig : Signature := ⟨Empty, Empty, Empty.elim⟩

instance : IsEmpty quoteSig.Name := inferInstanceAs (IsEmpty Empty)
instance : IsEmpty quoteSig.Rel := inferInstanceAs (IsEmpty Empty)

def quoteModel : GroundModel quoteSig :=
  ⟨Sentence quoteSig, id, Function.injective_id, fun c => c.elim, fun r => r.elim⟩

/-- A model in which all T-biconditionals are true, a constant revision sequence, and a fixed point
of Kripke's jump that is defined everywhere. So `isRevision_const` and `isFixed_total_iff` are not
empty. -/
example : ∃ h, quoteModel.Tarskian h ∧ IsRevision quoteModel (fun _ => h) ∧
    (strongKleene quoteModel).IsFixed (h, hᶜ) := by
  obtain ⟨h, h₁, h₂⟩ := exists_tarskian quoteModel
  exact ⟨h, h₁, isRevision_const h₁ h₂, Scheme.isFixed_total_iff.mpr ⟨h₁, h₂⟩⟩

/-- "Something is true" is true at such an extension, and "everything is true" is false. -/
example (h : Set quoteModel.Dom) (hT : quoteModel.Tarskian h) :
    quoteModel.True h (.ex (.tr (.var 0))) ∧ ¬ quoteModel.True h (.all (.tr (.var 0))) := by
  let t : Sentence quoteSig := .all (.eq (.var 0) (.var 0))
  have h₁ : quoteModel.code t ∈ h := (GroundModel.tarskian_iff.mp hT t).mpr fun _ => rfl
  have h₂ : quoteModel.code t.neg ∉ h := fun h' =>
    (GroundModel.tarskian_iff.mp hT t.neg).mp h' fun _ => rfl
  exact ⟨holds_ex.mpr ⟨quoteModel.code t, h₁⟩, fun h' => h₂ (h' (quoteModel.code t.neg))⟩

/-! ### Kripke -/

/-- The jump is not trivial: the empty extension is not a fixed point, because "`x = x` for all `x`"
is true. -/
example : ¬ (strongKleene quoteModel).IsFixed ⊥ := fun h => by
  let t : Sentence quoteSig := .all (.eq (.var 0) (.var 0))
  have h₁ : quoteModel.code t ∈ side ((strongKleene quoteModel).jump ⊥) true :=
    Scheme.code_mem_jump.mpr fun _ => iff_of_true rfl rfl
  rw [h.2] at h₁
  exact h₁

/-- `T ‘t’` for a true sentence `t` without `T` is grounded and true. -/
example : (strongKleene quoteModel).val (strongKleene quoteModel).least
    (.tr (.quote (.all (.eq (.var 0) (.var 0))))) true :=
  Scheme.isFixed_least.val_tr_quote.mpr
    (val_of_tFree (M := quoteModel) (A := .all (.eq (.var 0) (.var 0)))
      (by simp [Formula.TFree]) _ ∅ true (iff_of_true (fun _ => rfl) rfl)).2.1

/-- Consistency matters: at the inconsistent extension that contains everything twice, a sentence is
both true and false. -/
example : let A : Sentence quoteSig := .all (.tr (.var 0))
    (strongKleene quoteModel).val (Set.univ, Set.univ) (.tr (.quote A)) true ∧
    (strongKleene quoteModel).val (Set.univ, Set.univ) (.tr (.quote A)) false :=
  ⟨trivial, trivial⟩

/-! ### Stability -/

/-- A sequence that changes at each limit only: its value is nearly stable, but not stable. -/
example : NearlySettles (fun ζ => {_u : Unit | ¬ Order.IsSuccLimit ζ}) () true ∧
    ¬ Settles (fun ζ => {_u : Unit | ¬ Order.IsSuccLimit ζ}) () true := by
  constructor
  · refine ⟨0, fun ζ _ => ⟨1, fun m hm => iff_of_true ?_ rfl⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    change ¬ Order.IsSuccLimit _
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact Order.not_isSuccLimit_succ _
  · rintro ⟨θ, h⟩
    exact (h (θ + Ordinal.omega0) le_self_add).mpr rfl
      (Ordinal.isSuccLimit_add θ Ordinal.isSuccLimit_omega0)

/-! ### Yablo -/

/-- Transitivity is needed in Yablo's paradox: if each number talks about the next one only, the
even numbers are a solution. -/
example : Solves (fun n k : ℕ => k = n + 1) (fun n => n % 2 = 0) := by
  intro n
  simp only [FitsAt, forall_eq]
  lia

/-- Sentences without end points are needed: on `{0, …, n}` with the usual order the last sentence
is the only true one. -/
example (n : ℕ) : Solves (fun x y : Fin (n + 1) => x < y) (fun x => x = Fin.last n) := by
  intro x
  constructor
  · rintro rfl y hy
    exact absurd (Fin.le_last y) hy.not_ge
  · intro h
    by_contra hx
    exact h _ (Fin.lt_last_iff_ne_last.mpr hx) rfl

/-- The sentences of Yablo's sequence are different from each other. -/
example : Function.Injective yabloSentence := fun m n h => by
  cases h
  rfl

end TheoriesOfTruthTest.Sanity
