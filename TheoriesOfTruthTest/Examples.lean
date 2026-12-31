/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TheoriesOfTruth
import Mathlib.Tactic.FinCases

/-! Worked examples from the literature, as concrete ground models. The numbered examples are from
P. Kremer and E. Rivello, *The Revision Theory of Truth*, Stanford Encyclopedia of Philosophy. -/

namespace TheoriesOfTruthTest.Examples

open TheoriesOfTruth

/-! ### Example 3.1

The language has four names and no relation symbols:

* `α` denotes `A`, the sentence `T β ∨ T γ`,
* `β` denotes `B`, the sentence `T α`,
* `γ` denotes `C`, the sentence `¬ T α`,
* `δ` (`λ` in the source) denotes the Liar `¬ T δ`. -/

inductive Names | α | β | γ | δ

abbrev sig : Signature := ⟨Names, Empty, Empty.elim⟩

/-- The sentence "what `c` denotes is true". -/
def trName (c : Names) : Sentence sig := .tr (.name c)

def A : Sentence sig := (trName .β).or (trName .γ)
def B : Sentence sig := trName .α
def C : Sentence sig := (trName .α).neg
def L : Sentence sig := (trName .δ).neg

def model : GroundModel sig where
  Dom := Sentence sig
  code := id
  code_injective := Function.injective_id
  name
    | .α => A
    | .β => B
    | .γ => C
    | .δ => L
  rel r := r.elim

section

variable (h : Set model.Dom)

theorem true_A : model.True h A ↔ B ∈ h ∨ C ∈ h := holds_or
theorem true_B : model.True h B ↔ A ∈ h := Iff.rfl
theorem true_C : model.True h C ↔ A ∉ h := Iff.rfl
theorem true_L : model.True h L ↔ L ∉ h := Iff.rfl

end

theorem isLiar : model.IsLiar .δ := rfl

/-- The table of the source: start with the hypothesis that only `B` is true, and revise it three
times. -/
example : let h₀ : Set model.Dom := {B}
    let h₁ := model.revise h₀
    let h₂ := model.revise h₁
    let h₃ := model.revise h₂
    (A ∉ h₀ ∧ A ∈ h₁ ∧ A ∈ h₂ ∧ A ∈ h₃) ∧ (B ∈ h₀ ∧ B ∉ h₁ ∧ B ∈ h₂ ∧ B ∈ h₃) ∧
    (C ∉ h₀ ∧ C ∈ h₁ ∧ C ∉ h₂ ∧ C ∉ h₃) ∧ (L ∉ h₀ ∧ L ∈ h₁ ∧ L ∉ h₂ ∧ L ∈ h₃) := by
  intro h₀ h₁ h₂ h₃
  have hA (h) : A ∈ model.revise h ↔ B ∈ h ∨ C ∈ h := GroundModel.code_mem_revise.trans (true_A h)
  have hB (h) : B ∈ model.revise h ↔ A ∈ h := GroundModel.code_mem_revise.trans (true_B h)
  have hC (h) : C ∈ model.revise h ↔ A ∉ h := GroundModel.code_mem_revise.trans (true_C h)
  have hL (h) : L ∈ model.revise h ↔ L ∉ h := GroundModel.code_mem_revise.trans (true_L h)
  have a₀ : A ∉ h₀ := fun h => by cases h
  have b₀ : B ∈ h₀ := rfl
  have c₀ : C ∉ h₀ := fun h => by cases h
  have l₀ : L ∉ h₀ := fun h => by cases h
  simp only [h₁, h₂, h₃, hA, hB, hC, hL, a₀, b₀, c₀, l₀]
  simp

/-- `A` and `B` are categorically true and `C` is categorically false: from the stage 3 on they have
these values, whatever the initial hypothesis is. -/
theorem categorical : Categorical model A true ∧ Categorical model B true ∧
    Categorical model C false := by
  have key (s) (hs : IsRevision model s) (ζ) (hζ : 0 + 1 + 1 + 1 ≤ ζ) :
      (({A, B}, {C}) : Partial model.Dom) ≤ (s ζ, (s ζ)ᶜ) := by
    refine hs.le_of_preserved (θ := 0 + 1 + 1 + 1) (fun h hh => ?_) ?_ ζ hζ
    · have hA : A ∈ h := hh.1 (.inl rfl)
      have hB : B ∈ h := hh.1 (.inr rfl)
      refine ⟨?_, ?_⟩
      · rintro _ (rfl | rfl)
        · exact GroundModel.code_mem_revise.mpr ((true_A h).mpr (.inl hB))
        · exact GroundModel.code_mem_revise.mpr hA
      · rintro _ rfl hC
        exact GroundModel.code_mem_revise.mp hC hA
    · have hA (ζ) : A ∈ s (ζ + 1) ↔ B ∈ s ζ ∨ C ∈ s ζ := (hs.code_mem_succ ζ).trans (true_A _)
      have hB (ζ) : B ∈ s (ζ + 1) ↔ A ∈ s ζ := (hs.code_mem_succ ζ).trans (true_B _)
      have hC (ζ) : C ∈ s (ζ + 1) ↔ A ∉ s ζ := (hs.code_mem_succ ζ).trans (true_C _)
      have hA₂ : A ∈ s (0 + 1 + 1) := by rw [hA, hB, hC]; exact em _
      refine ⟨?_, ?_⟩
      · rintro _ (rfl | rfl)
        · exact (hA _).mpr (by rw [hB, hC]; exact em _)
        · exact (hB _).mpr hA₂
      · rintro _ rfl h
        exact (hC _).mp h hA₂
  exact ⟨fun s hs => ⟨_, fun ζ hζ => iff_of_true ((key s hs ζ hζ).1 (.inl rfl)) rfl⟩,
    fun s hs => ⟨_, fun ζ hζ => iff_of_true ((key s hs ζ hζ).1 (.inr rfl)) rfl⟩,
    fun s hs => ⟨_, fun ζ hζ => iff_of_false ((key s hs ζ hζ).2 rfl) Bool.false_ne_true⟩⟩

/-- But in Kripke's theory with the strong Kleene scheme `A` is not grounded. So the converse of
`categorical_of_grounded` fails. -/
example : ¬ (strongKleene model).Grounded A := by
  let V := strongKleene model
  -- the partial extension in which exactly `A`, `B` and `C` have no value is closed under the jump
  let X : Partial model.Dom := ({A, B, C}ᶜ, {A, B, C}ᶜ)
  have hno (b : Bool) : ¬ V.val X A b ∧ ¬ V.val X B b ∧ ¬ V.val X C b := by
    have hα (b : Bool) : ¬ V.val X (trName .α) b := by cases b <;> exact fun h => h (.inl rfl)
    have hβ (b : Bool) : ¬ V.val X (trName .β) b := by
      cases b <;> exact fun h => h (.inr (.inl rfl))
    have hγ (b : Bool) : ¬ V.val X (trName .γ) b := by
      cases b <;> exact fun h => h (.inr (.inr rfl))
    refine ⟨?_, hα b, hα _⟩
    cases b with
    | true => exact fun h => h.elim (hβ _) (hγ _)
    | false => exact fun h => hβ _ h.1
  have hX : V.least ≤ X := by
    refine V.jump.lfp_le ⟨?_, ?_⟩
    · rintro _ ⟨A', rfl, h⟩ (rfl | rfl | rfl)
      · exact (hno _).1 h
      · exact (hno _).2.1 h
      · exact (hno _).2.2 h
    · intro d h
      have h : V.val X d false := h d rfl
      rintro (rfl | rfl | rfl)
      · exact (hno _).1 h
      · exact (hno _).2.1 h
      · exact (hno _).2.2 h
  rintro ⟨b, h⟩
  exact (hno b).1 (V.mono hX h)

/-- The Liar is paradoxical, unstable, and makes the T-schema unsatisfiable. -/
example (V : Scheme model) (s) (hs : IsRevision model s) (h : Set model.Dom) (b : Bool) :
    V.Paradoxical L ∧ ¬ NearlySettles s L b ∧ ¬ model.Tarskian h :=
  ⟨Scheme.paradoxical_liar isLiar, liar_unstable hs isLiar b,
    GroundModel.not_tarskian_of_liar isLiar h⟩

/-! ### The three schemes differ -/

/-- `‘L’ = ‘L’`, a true sentence without the truth predicate. -/
def truth : Sentence sig := .eq (.quote L) (.quote L)

/-- "`truth` or the Liar" is true in the strong Kleene scheme, but has no value in the weak one. -/
example : (strongKleene model).val (strongKleene model).least (truth.or L) true ∧
    ∀ b, ¬ (weakKleene model).val (weakKleene model).least (truth.or L) b := by
  constructor
  · exact .inl (iff_of_true rfl rfl)
  · have hL (b) : ¬ (weakKleene model).val (weakKleene model).least L b :=
      Scheme.paradoxical_liar isLiar _ Scheme.isFixed_least b
    rintro (_ | _) h
    · exact hL _ h.2
    · rcases h with ⟨-, b, h⟩ | ⟨h, -⟩
      · exact hL (!b) ((weakKleene model).val_neg.mp h)
      · exact hL true h

/-- "The Liar or not the Liar" is true by supervaluation, but has no value in the strong Kleene
scheme. -/
example : (supervaluation model).val (supervaluation model).least (L.or L.neg) true ∧
    ∀ b, ¬ (strongKleene model).val (strongKleene model).least (L.or L.neg) b := by
  constructor
  · exact fun h _ _ => iff_of_true (holds_or.mpr (em _)) rfl
  · have hL (b) : ¬ (strongKleene model).val (strongKleene model).least L b :=
      Scheme.paradoxical_liar isLiar _ Scheme.isFixed_least b
    rintro (_ | _) h
    · exact hL false h.1
    · exact h.elim (hL true) (hL false)

/-! ### Example 3.4: a sentence that needs infinitely many steps

The name `n` denotes `Aₙ`. The sentence `A₀` is a plain truth, and `Aₙ₊₁` says that `Aₙ` is true.
The predicate `G` is true of the sentences `Aₙ`. The sentence `all` says that all things with `G`
are true. -/

namespace Chain

abbrev sig : Signature := ⟨ℕ, Unit, fun _ => 1⟩

/-- The sentences of the chain. (The source takes `T α₀ ∨ ¬ T α₀` for `A₀`. In the strong Kleene
scheme this one is not grounded, so we take an equation.) -/
def link : ℕ → Sentence sig
  | 0 => .eq (.name 0) (.name 0)
  | n + 1 => .tr (.name n)

def allTrue : Sentence sig := .all (.imp (.rel () fun _ => .var 0) (.tr (.var 0)))

def model : GroundModel sig where
  Dom := Sentence sig
  code := id
  code_injective := Function.injective_id
  name := link
  rel _ d := ∃ n, d (0 : Fin 1) = link n

theorem link_injective : Function.Injective link := by
  rintro (_ | m) (_ | n) h
  · rfl
  · cases h
  · cases h
  · cases h; rfl

abbrev V := strongKleene model

theorem link_mem_stage (n k : ℕ) : link n ∈ (V.stage k).1 ↔ n < k := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, Scheme.stage, Scheme.stageFrom_zero]
    exact iff_of_false id n.not_lt_zero
  | succ k ih =>
    rw [Nat.cast_succ, Scheme.stage, Scheme.stageFrom_succ bot_le]
    refine (Scheme.code_mem_jump (V := V) (A := link n) (b := true)).trans ?_
    cases n with
    | zero => exact iff_of_true (iff_of_true rfl rfl) k.succ_pos
    | succ n => exact (ih n).trans Nat.succ_lt_succ_iff.symm

/-- `allTrue` is true under `X` iff the extension contains all links. -/
theorem val_allTrue (X : Partial model.Dom) : V.val X allTrue true ↔ ∀ n, link n ∈ X.1 := by
  constructor
  · intro h n
    rcases h (link n) with h | h
    · exact absurd (h.mp ⟨n, rfl⟩) Bool.false_ne_true
    · exact h
  · intro h d
    by_cases hd : ∃ n, d = link n
    · obtain ⟨n, rfl⟩ := hd
      exact .inr (h n)
    · exact .inl (iff_of_false hd Bool.false_ne_true)

/-- `allTrue` is true at the stage `ω`, but at no finite stage. -/
example : V.val (V.stage Ordinal.omega0) allTrue true ∧
    ∀ k : ℕ, ¬ V.val (V.stage k) allTrue true := by
  constructor
  · refine (val_allTrue _).mpr fun n => ?_
    have h := (link_mem_stage n (n + 1)).mpr n.lt_succ_self
    exact (Scheme.stageFrom_mono (Ordinal.natCast_lt_omega0 (n + 1)).le).1 h
  · intro k h
    exact lt_irrefl k ((link_mem_stage k k).mp ((val_allTrue _).mp h k))

/-- So it is grounded, and true in every revision sequence from some stage on. -/
example : V.Grounded allTrue ∧ Categorical model allTrue true := by
  have h : V.val V.least allTrue true := (val_allTrue _).mpr fun n =>
    (Scheme.stage_le_least _).1 ((link_mem_stage n (n + 1)).mpr n.lt_succ_self)
  exact ⟨⟨true, h⟩, categorical_of_grounded V h⟩

end Chain

/-! ### The truth-teller -/

namespace Teller

abbrev sig : Signature := ⟨Unit, Empty, Empty.elim⟩

def teller : Sentence sig := .tr (.name ())

def model : GroundModel sig :=
  ⟨Sentence sig, id, Function.injective_id, fun _ => teller, fun r => r.elim⟩

theorem isTruthTeller : model.IsTruthTeller () := rfl

/-- The truth-teller is neither grounded nor paradoxical. It keeps its value in each revision
sequence, but it is not categorical. -/
example (V : Scheme model) (b : Bool) : ¬ V.Grounded teller ∧ ¬ V.Paradoxical teller ∧
    (∀ s, IsRevision model s → ∃ b, Settles s teller b) ∧ ¬ NearlyCategorical model teller b :=
  ⟨Scheme.not_grounded_truthTeller isTruthTeller, Scheme.not_paradoxical_truthTeller isTruthTeller,
    fun _ hs => truthTeller_settles hs isTruthTeller,
    truthTeller_not_nearlyCategorical isTruthTeller b⟩

end Teller

/-! ### Liar cycles -/

/-- Two sentences, each of which says that the other is not true: one is true and the other is
not. -/
example : Solves (fun x y : Bool => x ≠ y) (fun x => x = true) := by
  unfold Solves FitsAt
  decide

/-- Three sentences in a circle, each of which says that the next is not true: a paradox. -/
example (v : Fin 3 → Bool) : ¬ Solves (fun x y : Fin 3 => y = x + 1) (fun x => v x = true) := by
  unfold Solves FitsAt
  revert v
  decide

/-! ### Curry -/

/-- From "if this sentence is true, then `A`" and its T-biconditional every theory proves `A`. -/
example {F : Type} (Θ : Theory F) (A C : F) (hC : Θ.Equiv C (Θ.imp (Θ.T C) A))
    (hT : Θ.TSentence C) : Θ.Pr A := Theory.curry hC hT

/-! ### Tarski's hierarchy -/

/-- In a language with self-reference and typed truth predicates, the sentence `¬ T₀ c`, which `c`
denotes, is true, and `T₁ c` is true. -/
example : ∃ (B : GroundModel (Signature.typed ⟨ℕ, Empty, Empty.elim⟩)) (c : ℕ),
    B.name c = B.code (.neg (.typedTr 0 (.name c))) ∧
    B.hierarchy.True ∅ (.neg (.typedTr 0 (.name c))) ∧
    B.hierarchy.True ∅ (.typedTr 1 (.name c)) := by
  have : Countable (Signature.typed ⟨ℕ, Empty, Empty.elim⟩).Rel :=
    inferInstanceAs (Countable (Empty ⊕ ℕ))
  have : Countable (Signature.typed ⟨ℕ, Empty, Empty.elim⟩).Name := inferInstanceAs (Countable ℕ)
  have : Infinite (Signature.typed ⟨ℕ, Empty, Empty.elim⟩).Name := inferInstanceAs (Infinite ℕ)
  obtain ⟨name, h⟩ := exists_selfReferential (Signature.typed ⟨ℕ, Empty, Empty.elim⟩)
    fun _ _ => False
  obtain ⟨c, hc⟩ := h (.neg (.typedTr 0 (.var 0)))
  have h := GroundModel.hierarchy_liar (k := 0) hc
  exact ⟨_, c, hc, h.2.2.1, h.2.2.2⟩

end TheoriesOfTruthTest.Examples
