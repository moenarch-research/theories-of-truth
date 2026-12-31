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

/-- The predicate `G₁` is true of `Y₂`, but not of `Y₁` and not of other sentences. -/
example : yabloModel.rel (1 : ℕ) (fun _ => yabloSentence 2) ∧
    ¬ yabloModel.rel (1 : ℕ) (fun _ => yabloSentence 1) ∧
    ¬ yabloModel.rel (1 : ℕ) fun _ => (yabloSentence 2).neg := by
  refine ⟨⟨2, Nat.one_lt_two, rfl⟩, ?_, ?_⟩
  · rintro ⟨k, hk, h⟩
    cases h
    exact lt_irrefl 1 hk
  · rintro ⟨k, -, h⟩
    cases h

/-- If only `Y₁` counts as true, then `Y₁` and `Y₂` are true, because they talk about later
sentences only, and `Y₀` is false. -/
example : yabloModel.True {yabloSentence 1} (yabloSentence 1) ∧
    yabloModel.True {yabloSentence 1} (yabloSentence 2) ∧
    ¬ yabloModel.True {yabloSentence 1} (yabloSentence 0) := by
  simp only [true_yabloSentence]
  refine ⟨fun k hk h => ?_, fun k hk h => ?_, fun h => h 1 one_pos rfl⟩ <;> cases h <;> lia

/-! ### Quotations -/

/-- The sentence `∀ x, x = x`. -/
abbrev same : Sentence quoteSig := .all (.eq (.var 0) (.var 0))

/-- The sentence `T ‘A’`. -/
abbrev T (A : Sentence quoteSig) : Sentence quoteSig := .tr (.quote A)

/-- In `T ‘T ‘∀ x, x = x’’ ∧ T ‘∀ x, x = x’` two sentences are quoted. A quotation inside a
quotation counts for the depth only. -/
example : (Formula.and (T (T same)) (T same)).quotes = {T same, same} ∧
    (T (T same)).quotes = {T same} ∧
    (Formula.and (T (T same)) (T same)).depth = 2 ∧ same.depth = 0 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [Formula.depth, Term.depth]

/-- The truth values that are defined by recursion on quotation satisfy the T-schema and the clause
for the negation. -/
theorem quoteTruth_tr (A : Sentence quoteSig) :
    quoteTruth quoteModel (T A) ↔ quoteTruth quoteModel A := by
  nth_rw 1 [quoteTruth]
  constructor
  · rintro ⟨B, hB, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact (show B = A from hB) ▸ h
    · exact (h hB).elim
  · exact fun h => ⟨A, rfl, .inl ⟨rfl, h⟩⟩

theorem quoteTruth_neg (A : Sentence quoteSig) :
    quoteTruth quoteModel A.neg ↔ ¬ quoteTruth quoteModel A := by
  rw [quoteTruth, quoteTruth.eq_def quoteModel A]
  exact Iff.rfl

theorem quoteTruth_same : quoteTruth quoteModel same := by
  rw [quoteTruth]
  exact fun _ => rfl

example : quoteTruth quoteModel (T (T same)) ∧ ¬ quoteTruth quoteModel (T (T same.neg)) ∧
    quoteTruth quoteModel (T (T same.neg).neg) := by
  simp [quoteTruth_tr, quoteTruth_neg, quoteTruth_same]

/-! ### The Liar, the truth-teller, and a sentence that cannot be false -/

abbrev threeSig : Signature := ⟨Fin 3, Empty, Empty.elim⟩

/-- The Liar `¬ T c`, where `c` is the name 0. -/
abbrev liar : Sentence threeSig := .neg (.tr (.name 0))

/-- The truth-teller `T c`, where `c` is the name 1. -/
abbrev teller : Sentence threeSig := .tr (.name 1)

/-- Kripke's example `T c ∨ ¬ T c`, where `c` is the name 2. -/
abbrev either : Sentence threeSig :=
  let c : Fin 3 := 2
  (Formula.tr (.name c)).or (.neg (.tr (.name c)))

/-- The names 0, 1 and 2 denote these three sentences. -/
def three : GroundModel threeSig :=
  ⟨Sentence threeSig, id, Function.injective_id, ![liar, teller, either], fun r => r.elim⟩

abbrev SK : Scheme three := strongKleene three

/-- A fixed point in which the truth-teller is true is not intrinsic, because the truth-teller is
false in another one. -/
example : ∃ X, SK.IsFixed X ∧ ¬ SK.Intrinsic X := by
  obtain ⟨X, hX, h⟩ := Scheme.truthTeller (V := SK) (c := 1) rfl true
  exact ⟨X, hX, fun h' => h'.not_val_truthTeller (c := 1) rfl true h⟩

/-- `either` is not false in any fixed point. -/
theorem not_val_either {X : Partial three.Dom} (hX : SK.IsFixed X) : ¬ SK.val X either false := by
  intro h
  have h₁ : SK.val X (.neg (.tr (.name 2))) true := h.1
  have h₂ : SK.val X (.neg (.tr (.name 2))) false := h.2
  exact SK.consistent hX.1 h₁ h₂

/-- An intrinsic fixed point that says more than the least one: `either` is true there, without
being grounded. -/
example : (∃ X, SK.Intrinsic X ∧ SK.val X either true) ∧ ¬ SK.Grounded either := by
  let X₀ : Partial three.Dom := ({either}, ∅)
  have hval {X : Partial three.Dom} (h : X₀ ≤ X) : SK.val X either true := .inl (h.1 rfl)
  have above {X : Partial three.Dom} (hc : Consistent X) (h₀ : X₀ ≤ X) (h : X ≤ SK.jump X) :=
    Scheme.exists_isFixed_above (V := SK) hc h
  have h₀ : X₀ ≤ SK.jump X₀ := by
    refine ⟨?_, Set.empty_subset _⟩
    rintro _ rfl
    exact ⟨either, rfl, hval le_rfl⟩
  constructor
  · obtain ⟨α, hX, hle, hleast⟩ := above (X := X₀) (Set.disjoint_empty _) le_rfl h₀
    refine ⟨_, ⟨hX, fun Z hZ => ?_⟩, hval hle⟩
    -- `X₀` and `Z` do not conflict, so they have a common extension that is a fixed point
    have hc : Consistent (X₀ ⊔ Z) := by
      refine Set.disjoint_left.mpr ?_
      rintro d (rfl | hd) (hd' | hd')
      · exact hd'
      · exact not_val_either hZ (Scheme.code_mem_jump (b := false).mp (hZ.2.symm ▸ hd'))
      · exact hd'
      · exact Set.disjoint_left.mp hZ.1 hd hd'
    have hj : X₀ ⊔ Z ≤ SK.jump (X₀ ⊔ Z) := sup_le (h₀.trans (SK.jump.monotone le_sup_left))
      (hZ.2.ge.trans (SK.jump.monotone le_sup_right))
    obtain ⟨β, hW, hle', -⟩ := above hc le_sup_left hj
    exact hW.1.mono (sup_le (hleast _ hW.2 (le_sup_left.trans hle')) (le_sup_right.trans hle'))
  · -- the pair in which only `either` has no value is closed under the jump
    let Y : Partial three.Dom := ({either}ᶜ, {either}ᶜ)
    have hY (b : Bool) : ¬ SK.val Y either b := by
      have h (b : Bool) : ¬ SK.val Y (.tr (.name 2)) b := by cases b <;> exact fun h => h rfl
      cases b with
      | true => exact fun h' => h'.elim (h true) (h false)
      | false => exact fun h' => h false h'.1
    have hle : SK.least ≤ Y := by
      refine SK.jump.lfp_le ⟨?_, ?_⟩
      · rintro _ ⟨A, rfl, h⟩ rfl
        exact hY true h
      · rintro _ h rfl
        exact hY false (h either rfl)
    rintro ⟨b, h⟩
    exact hY b (SK.mono hle h)

/-! ### Revision sequences -/

/-- The start and the first two steps: the Liar changes its value, the truth-teller keeps it. -/
example (x : Set three.Dom) : let s := revisionSequence three {teller} x
    (liar ∉ s 0 ∧ liar ∈ s (0 + 1) ∧ liar ∉ s (0 + 1 + 1)) ∧
      teller ∈ s 0 ∧ teller ∈ s (0 + 1) ∧ teller ∈ s (0 + 1 + 1) := by
  intro s
  have hs := isRevision_revisionSequence (M := three) {teller} x
  have hl (ζ) : liar ∈ s (ζ + 1) ↔ liar ∉ s ζ := hs.liar_succ (c := 0) rfl ζ
  have ht (ζ) : teller ∈ s (ζ + 1) ↔ teller ∈ s ζ := hs.code_mem_succ ζ
  have h₀ : s 0 = {teller} := revisionSequence_zero ..
  have h₁ : liar ∉ ({teller} : Set three.Dom) := fun h => by cases h
  simp only [hl, ht, h₀, h₁, not_true, not_false_iff, true_and, and_self]
  rfl

/-- At the stage `ω` the Liar has not settled, so it gets the value from `x`. -/
example (x : Set three.Dom) :
    liar ∈ revisionSequence three ∅ x Ordinal.omega0 ↔ liar ∈ x := by
  set s := revisionSequence three ∅ x with hs
  have h (b : Bool) : ¬ SettledBelow s Ordinal.omega0 liar b := by
    rintro ⟨θ, hθ, h⟩
    have h₁ := h θ le_rfl hθ
    have h₂ := h (θ + 1) le_self_add (Ordinal.isSuccLimit_omega0.add_one_lt hθ)
    exact iff_not_self (h₁.trans (h₂.symm.trans
      ((isRevision_revisionSequence ∅ x).liar_succ (c := 0) rfl θ)))
  refine (mem_revisionSequence_limit ∅ x Ordinal.isSuccLimit_omega0 liar).trans ?_
  simp only [← hs, h, false_or, not_false_iff, and_true]
  rfl

/-- What has settled does not look at `x`: at `ω` a plain truth is in the set for `x = ∅`, and its
negation is not in the set even if `x` contains everything. -/
example : let t : Sentence threeSig := .eq (.name 0) (.name 0)
    t ∈ revisionSequence three ∅ ∅ Ordinal.omega0 ∧
      t.neg ∉ revisionSequence three ∅ Set.univ Ordinal.omega0 := by
  intro t
  have h (A : Sentence threeSig) (b : Bool) (hA : ∀ h, three.True h A ↔ b = true)
      (x : Set three.Dom) : A ∈ revisionSequence three ∅ x Ordinal.omega0 ↔ b = true := by
    have hs := isRevision_revisionSequence (M := three) ∅ x
    refine hs.limit Ordinal.isSuccLimit_omega0 ⟨1, Ordinal.one_lt_omega0, fun ζ h₁ h₂ => ?_⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp h₂
    cases n with
    | zero => simp at h₁
    | succ n =>
      rw [Nat.cast_succ]
      exact (hs.code_mem_succ _).trans (hA _)
  exact ⟨(h t true (fun _ => iff_of_true rfl rfl) ∅).mpr rfl, fun h' =>
    Bool.false_ne_true ((h t.neg false
      (fun _ => iff_of_false (fun h => h rfl) Bool.false_ne_true) Set.univ).mp h')⟩

/-- `T ‘¬A’ ↔ ¬ T ‘A’` is true if exactly one of `A` and `¬A` counts as true, and false if none or
both do. -/
example (A : Sentence quoteSig) (h : A.neg ≠ A) :
    quoteModel.True {A} (negSchema A) ∧ quoteModel.True {A.neg} (negSchema A) ∧
      ¬ quoteModel.True ∅ (negSchema A) ∧ ¬ quoteModel.True {A, A.neg} (negSchema A) := by
  simp only [true_negSchema]
  let S (s : Set (Sentence quoteSig)) : Prop := A.neg ∈ s ↔ A ∉ s
  change S {A} ∧ S {A.neg} ∧ ¬ S ∅ ∧ ¬ S {A, A.neg}
  simp [S, h, h.symm]

end TheoriesOfTruthTest.Sanity
