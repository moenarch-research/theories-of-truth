/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import TheoriesOfTruth.Language
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Kripke's theory of truth

The truth predicate gets an extension and an antiextension, and may be undefined for the rest. An
evaluation scheme then says which sentences are true and which are false. This gives a new extension
and antiextension. The step from the old pair to the new one is Kripke's jump. At its fixed points
the sentences `A` and `T ‘A’` have the same status.

The theorems are proved for every scheme that satisfies five conditions, listed in `Scheme`. The
strong Kleene, the weak Kleene and the supervaluation scheme satisfy them (`strongKleene`,
`weakKleene`, `supervaluation`).

## Main definitions

* `Partial D`: pairs of an extension and an antiextension; `Consistent X`: they are disjoint.
* `Scheme M`, `Scheme.jump`.
* `Scheme.IsFixed V X`: `X` is a consistent fixed point of the jump.
* `Scheme.least`, `Scheme.stage`: the least fixed point, and the stages that lead to it.
* `Scheme.Grounded`, `Scheme.Paradoxical`, `Scheme.Intrinsic`.

## Main statements

* `Scheme.isFixed_least`: the least fixed point is consistent.
* `Scheme.exists_stage_eq_least`: the ordinal stages reach the least fixed point.
* `Scheme.IsFixed.val_tr_quote`: at a fixed point `T ‘A’` has the value of `A`.
* `Scheme.exists_isFixed_above`: every consistent pair that is contained in its own jump can be
  extended to a least fixed point above it.
* `Scheme.exists_maximal_above`: every fixed point is contained in a maximal one.
* `Scheme.exists_greatest_intrinsic`: there is a greatest intrinsic fixed point.
* `Scheme.paradoxical_liar`: the Liar has no value in any fixed point.
* `Scheme.truthTeller`: the truth-teller is true in one fixed point and false in another. So it is
  neither grounded nor paradoxical, and has no value in intrinsic fixed points.
* `least_weak_le_strong`, `least_le_super`: the least fixed point of the weak Kleene scheme is
  contained in that of the strong one, and that of every scheme in that of supervaluation.

## References

* S. Kripke, *Outline of a Theory of Truth*, The Journal of Philosophy 72, 1975
* R. L. Martin and P. W. Woodruff, *On representing 'true-in-L' in L*, Philosophia 5, 1975
* B. van Fraassen, *Singular terms, truth-value gaps, and free logic*, The Journal of Philosophy 63,
  1966
* V. McGee, *Truth, Vagueness, and Paradox*, 1991
-/

@[expose] public section

namespace TheoriesOfTruth

open Set

/-! ### Partial extensions -/

/-- A partial extension of the truth predicate: the extension `X.1` and the antiextension `X.2`. The
order is inclusion in both parts. -/
abbrev Partial (D : Type) := Set D × Set D

section Partial

variable {D : Type}

/-- The extension for `true`, the antiextension for `false`. -/
def side (X : Partial D) : Bool → Set D
  | true => X.1
  | false => X.2

/-- Nothing is both in the extension and in the antiextension. -/
def Consistent (X : Partial D) : Prop := Disjoint X.1 X.2

theorem side_mono {X Y : Partial D} (h : X ≤ Y) (b : Bool) : side X b ⊆ side Y b := by
  cases b
  · exact h.2
  · exact h.1

/-- What is contained in a consistent pair is consistent. -/
theorem Consistent.mono {X Y : Partial D} (h : X ≤ Y) (hY : Consistent Y) : Consistent X :=
  Disjoint.mono h.1 h.2 hY

theorem Consistent.false_of_mem {X : Partial D} (h : Consistent X) {d : D} (h₁ : d ∈ X.1)
    (h₂ : d ∈ X.2) : False := Set.disjoint_left.mp h h₁ h₂

/-- A set and its complement form a consistent pair. -/
theorem consistent_total (h : Set D) : Consistent (h, hᶜ) := disjoint_compl_right

/-- The union of a set of partial extensions is consistent, if any two of them are consistent with
each other. -/
theorem consistent_sSup {s : Set (Partial D)} (h : ∀ X ∈ s, ∀ Y ∈ s, Consistent (X ⊔ Y)) :
    Consistent (sSup s) := by
  refine Set.disjoint_left.mpr fun d h₁ h₂ => ?_
  rw [Prod.fst_sSup, sSup_eq_sUnion] at h₁
  rw [Prod.snd_sSup, sSup_eq_sUnion] at h₂
  obtain ⟨_, ⟨X, hX, rfl⟩, h₁⟩ := h₁
  obtain ⟨_, ⟨Y, hY, rfl⟩, h₂⟩ := h₂
  exact (h X hX Y hY).false_of_mem (.inl h₁) (.inr h₂)

end Partial

variable {S : Signature} {n : ℕ}

/-! ### Schemes -/

/-- An evaluation scheme for the ground model `M`. `val X A true` says that the sentence `A` is
true, and `val X A false` that it is false, if the truth predicate has the partial extension `X`. -/
structure Scheme (M : GroundModel S) where
  /-- The values of the sentences. -/
  val : Partial M.Dom → Sentence S → Bool → Prop
  /-- If the truth predicate is defined for more, no sentence loses its value. -/
  mono {X Y : Partial M.Dom} {A : Sentence S} {b : Bool} : X ≤ Y → val X A b → val Y A b
  /-- No sentence is both true and false. -/
  consistent {X : Partial M.Dom} {A : Sentence S} :
    Consistent X → val X A true → val X A false → False
  /-- `T t` is true if `t` denotes something in the extension, and false if it denotes something in
  the antiextension. -/
  val_tr {X : Partial M.Dom} {t : Term S 0} {b : Bool} :
    Consistent X → (val X (.tr t) b ↔ M.den t ∈ side X b)
  /-- Negation exchanges truth and falsity. -/
  val_neg {X : Partial M.Dom} {A : Sentence S} {b : Bool} : val X A.neg b ↔ val X A !b
  /-- If the truth predicate is defined everywhere, the scheme gives the classical values. -/
  val_total {h : Set M.Dom} {A : Sentence S} {b : Bool} :
    val (h, hᶜ) A b ↔ (M.True h A ↔ b = true)

section Schemes

variable (M : GroundModel S) (X : Partial M.Dom)

/-- The strong Kleene scheme. A conjunction is false if one part is false, whether or not the other
part has a value. A universal sentence is false if one instance is false. -/
def Formula.Strong : {n : ℕ} → Formula S n → (Fin n → M.Dom) → Bool → Prop
  | _, .rel r t, e, b => M.rel r (fun i => (t i).eval M e) ↔ b = true
  | _, .eq s t, e, b => s.eval M e = t.eval M e ↔ b = true
  | _, .tr t, e, b => t.eval M e ∈ side X b
  | _, .neg φ, e, b => φ.Strong e !b
  | _, .and φ ψ, e, true => φ.Strong e true ∧ ψ.Strong e true
  | _, .and φ ψ, e, false => φ.Strong e false ∨ ψ.Strong e false
  | _, .all φ, e, true => ∀ d, φ.Strong (Fin.cons d e) true
  | _, .all φ, e, false => ∃ d, φ.Strong (Fin.cons d e) false

/-- The weak Kleene scheme. A sentence has a value only if all its parts and instances have one. -/
def Formula.Weak : {n : ℕ} → Formula S n → (Fin n → M.Dom) → Bool → Prop
  | _, .rel r t, e, b => M.rel r (fun i => (t i).eval M e) ↔ b = true
  | _, .eq s t, e, b => s.eval M e = t.eval M e ↔ b = true
  | _, .tr t, e, b => t.eval M e ∈ side X b
  | _, .neg φ, e, b => φ.Weak e !b
  | _, .and φ ψ, e, true => φ.Weak e true ∧ ψ.Weak e true
  | _, .and φ ψ, e, false => (φ.Weak e false ∧ ∃ b, ψ.Weak e b) ∨ (ψ.Weak e false ∧ ∃ b, φ.Weak e b)
  | _, .all φ, e, true => ∀ d, φ.Weak (Fin.cons d e) true
  | _, .all φ, e, false => (∀ d, ∃ b, φ.Weak (Fin.cons d e) b) ∧ ∃ d, φ.Weak (Fin.cons d e) false

/-- Supervaluation. A sentence is true or false if it is so classically for every extension of the
truth predicate that contains `X.1` and is disjoint from `X.2`. -/
def Super (A : Sentence S) (b : Bool) : Prop :=
  ∀ h, X.1 ⊆ h → Disjoint h X.2 → (M.True h A ↔ b = true)

variable {M X}

/-- Strong Kleene: if the truth predicate is defined for more, no formula loses its value. -/
theorem strong_mono {Y : Partial M.Dom} (h : X ≤ Y) (φ : Formula S n) (e : Fin n → M.Dom)
    (b : Bool) : φ.Strong M X e b → φ.Strong M Y e b := by
  induction φ generalizing b with
  | rel r t => exact id
  | eq s t => exact id
  | tr t => exact fun h' => side_mono h b h'
  | neg φ ih => exact ih e _
  | and φ ψ ih₁ ih₂ => cases b with
    | true => exact And.imp (ih₁ e _) (ih₂ e _)
    | false => exact Or.imp (ih₁ e _) (ih₂ e _)
  | all φ ih => cases b with
    | true => exact fun h' d => ih _ _ (h' d)
    | false => exact Exists.imp fun d => ih _ _

/-- Strong Kleene: under a consistent pair no formula is both true and false. -/
theorem strong_consistent (h : Consistent X) (φ : Formula S n) (e : Fin n → M.Dom) :
    φ.Strong M X e true → φ.Strong M X e false → False := by
  induction φ with
  | rel r t => exact fun h₁ h₂ => Bool.false_ne_true (h₂.mp (h₁.mpr rfl))
  | eq s t => exact fun h₁ h₂ => Bool.false_ne_true (h₂.mp (h₁.mpr rfl))
  | tr t => exact fun h₁ h₂ => h.false_of_mem h₁ h₂
  | neg φ ih => exact fun h₁ h₂ => ih e h₂ h₁
  | and φ ψ ih₁ ih₂ => exact fun h₁ h₂ => h₂.elim (ih₁ e h₁.1) (ih₂ e h₁.2)
  | all φ ih => exact fun h₁ ⟨d, h₂⟩ => ih _ (h₁ d) h₂

/-- Strong Kleene: if the truth predicate is defined everywhere, the values are the classical
ones. -/
theorem strong_total {h : Set M.Dom} (φ : Formula S n) (e : Fin n → M.Dom) (b : Bool) :
    φ.Strong M (h, hᶜ) e b ↔ (φ.Holds M h e ↔ b = true) := by
  induction φ generalizing b with
  | rel r t => rfl
  | eq s t => rfl
  | tr t => cases b <;> simp [Formula.Strong, Formula.Holds, side]
  | neg φ ih => cases b <;> simp [Formula.Strong, Formula.Holds, ih]
  | and φ ψ ih₁ ih₂ => cases b <;> simp [Formula.Strong, Formula.Holds, ih₁, ih₂, imp_iff_not_or]
  | all φ ih => cases b <;> simp [Formula.Strong, Formula.Holds, ih]

/-- Weak Kleene: if the truth predicate is defined for more, no formula loses its value. -/
theorem weak_mono {Y : Partial M.Dom} (h : X ≤ Y) (φ : Formula S n) (e : Fin n → M.Dom)
    (b : Bool) : φ.Weak M X e b → φ.Weak M Y e b := by
  induction φ generalizing b with
  | rel r t => exact id
  | eq s t => exact id
  | tr t => exact fun h' => side_mono h b h'
  | neg φ ih => exact ih e _
  | and φ ψ ih₁ ih₂ => cases b with
    | true => exact And.imp (ih₁ e _) (ih₂ e _)
    | false =>
      exact Or.imp (And.imp (ih₁ e _) (Exists.imp (ih₂ e))) (And.imp (ih₂ e _) (Exists.imp (ih₁ e)))
  | all φ ih => cases b with
    | true => exact fun h' d => ih _ _ (h' d)
    | false => exact And.imp (fun h' d => (h' d).imp (ih _)) (Exists.imp fun d => ih _ _)

/-- What has a value in the weak Kleene scheme has the same value in the strong one. -/
theorem strong_of_weak (φ : Formula S n) (e : Fin n → M.Dom) (b : Bool) :
    φ.Weak M X e b → φ.Strong M X e b := by
  induction φ generalizing b with
  | rel r t => exact id
  | eq s t => exact id
  | tr t => exact id
  | neg φ ih => exact ih e _
  | and φ ψ ih₁ ih₂ => cases b with
    | true => exact And.imp (ih₁ e _) (ih₂ e _)
    | false => exact Or.imp (fun h => ih₁ e _ h.1) (fun h => ih₂ e _ h.1)
  | all φ ih => cases b with
    | true => exact fun h' d => ih _ _ (h' d)
    | false => exact fun h' => h'.2.imp fun d => ih _ _

/-- Weak Kleene: if the truth predicate is defined everywhere, the values are the classical ones. -/
theorem weak_total {h : Set M.Dom} (φ : Formula S n) (e : Fin n → M.Dom) (b : Bool) :
    φ.Weak M (h, hᶜ) e b ↔ (φ.Holds M h e ↔ b = true) := by
  have hb (P : Prop) : ∃ b : Bool, P ↔ b = true := by
    by_cases hP : P
    · exact ⟨true, by simp [hP]⟩
    · exact ⟨false, by simp [hP]⟩
  induction φ generalizing b with
  | rel r t => rfl
  | eq s t => rfl
  | tr t => cases b <;> simp [Formula.Weak, Formula.Holds, side]
  | neg φ ih => cases b <;> simp [Formula.Weak, Formula.Holds, ih]
  | and φ ψ ih₁ ih₂ =>
    cases b <;> simp only [Formula.Weak, Formula.Holds, ih₁, ih₂, hb, and_true, iff_true]
    simp [imp_iff_not_or]
  | all φ ih =>
    cases b <;> simp only [Formula.Weak, Formula.Holds, ih, hb, iff_true, implies_true, true_and]
    simp

/-- What has a value in the strong Kleene scheme has the same value by supervaluation. -/
theorem super_of_strong {A : Sentence S} {b : Bool} (h : A.Strong M X ![] b) : Super M X A b :=
  fun _ h₁ h₂ => (strong_total A _ b).mp
    (strong_mono ⟨h₁, Set.subset_compl_iff_disjoint_left.mpr h₂⟩ A _ b h)

/-- By supervaluation `T t` has the value that the pair gives to what `t` denotes. -/
theorem super_tr (hX : Consistent X) {t : Term S 0} {b : Bool} :
    Super M X (.tr t) b ↔ M.den t ∈ side X b := by
  refine ⟨fun h => ?_, fun h => super_of_strong h⟩
  cases b with
  | true => exact (h X.1 subset_rfl hX).mpr rfl
  | false =>
    by_contra h'
    refine Bool.false_ne_true ((h X.2ᶜ (fun d h₁ h₂ => hX.false_of_mem h₁ h₂)
      disjoint_compl_left).mp h')

end Schemes

section Instances

variable (M : GroundModel S)

/-- The strong Kleene scheme. -/
def strongKleene : Scheme M where
  val X A b := A.Strong M X ![] b
  mono h := strong_mono h _ _ _
  consistent h := strong_consistent h _ _
  val_tr _ := Iff.rfl
  val_neg := Iff.rfl
  val_total := strong_total _ _ _

/-- The weak Kleene scheme. -/
def weakKleene : Scheme M where
  val X A b := A.Weak M X ![] b
  mono h := weak_mono h _ _ _
  consistent h h₁ h₂ := strong_consistent h _ _ (strong_of_weak _ _ _ h₁) (strong_of_weak _ _ _ h₂)
  val_tr _ := Iff.rfl
  val_neg := Iff.rfl
  val_total := weak_total _ _ _

/-- The supervaluation scheme. -/
def supervaluation : Scheme M where
  val := Super M
  mono h h' g h₁ h₂ := h' g (h.1.trans h₁) (h₂.mono_right h.2)
  consistent {X A} hX h₁ h₂ := Bool.false_ne_true
    ((h₂ X.1 subset_rfl hX).mp ((h₁ X.1 subset_rfl hX).mpr rfl))
  val_tr hX := super_tr hX
  val_neg {X A b} := by
    refine forall₃_congr fun h _ _ => ?_
    rw [GroundModel.true_neg]
    cases b <;> simp
  val_total {h A b} := by
    refine ⟨fun h' => h' h subset_rfl disjoint_compl_right, fun h' g h₁ h₂ => ?_⟩
    rwa [show g = h from subset_antisymm (Set.disjoint_compl_right_iff_subset.mp h₂) h₁]

variable {M}

/-- **Supervaluation is the strongest scheme** among those that meet the conditions of `Scheme`:
what has a value in one of them has the same value by supervaluation. The conditions exclude the
variants that look only at consistent extensions of the truth predicate. These can give more
sentences a value, and they violate `val_total`. -/
theorem Scheme.super_of_val (V : Scheme M) {X : Partial M.Dom} {A : Sentence S} {b : Bool}
    (h : V.val X A b) : Super M X A b := fun _ h₁ h₂ =>
  V.val_total.mp (V.mono ⟨h₁, Set.subset_compl_iff_disjoint_left.mpr h₂⟩ h)

end Instances

/-! ### The jump and its fixed points -/

namespace Scheme

variable {M : GroundModel S} (V : Scheme M) {X Y : Partial M.Dom} {A : Sentence S}

/-- **Kripke's jump.** The new extension contains the sentences that are true under `X`. The new
antiextension contains those that are false, and everything that is not a sentence. -/
def jump : Partial M.Dom →o Partial M.Dom where
  toFun X := ({d | ∃ A, M.code A = d ∧ V.val X A true}, {d | ∀ A, M.code A = d → V.val X A false})
  monotone' _ _ h := ⟨fun _ ⟨A, hA, h'⟩ => ⟨A, hA, V.mono h h'⟩,
    fun _ h' A hA => V.mono h (h' A hA)⟩

variable {V}

/-- After the jump a sentence is in the extension iff it was true, and in the antiextension iff it
was false. -/
theorem code_mem_jump {b : Bool} : M.code A ∈ side (V.jump X) b ↔ V.val X A b := by
  cases b with
  | true => exact ⟨fun ⟨_, hB, h⟩ => M.code_injective hB ▸ h, fun h => ⟨A, rfl, h⟩⟩
  | false => exact ⟨fun h => h A rfl, fun h _ hB => M.code_injective hB ▸ h⟩

/-- The jump preserves consistency. -/
theorem consistent_jump (hX : Consistent X) : Consistent (V.jump X) :=
  Set.disjoint_left.mpr fun _ ⟨A, hA, h⟩ h' => V.consistent hX h (h' A hA)

/-- On total extensions the jump is the classical revision rule. -/
theorem jump_total (h : Set M.Dom) : V.jump (h, hᶜ) = (M.revise h, (M.revise h)ᶜ) := by
  refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun d => ?_)
  · exact exists_congr fun A => and_congr_right fun _ => V.val_total.trans (by simp)
  · change (∀ A, M.code A = d → V.val (h, hᶜ) A false) ↔ ¬ ∃ A, M.code A = d ∧ M.True h A
    simp [V.val_total]

variable (V)

/-- A fixed point of Kripke's theory: a consistent partial extension that is equal to its jump. -/
def IsFixed (X : Partial M.Dom) : Prop := Consistent X ∧ V.jump X = X

variable {V}

/-- **At a fixed point the sentence `T t` has the value of the sentence that `t` denotes.** -/
theorem IsFixed.val_tr_iff (h : V.IsFixed X) {t : Term S 0} (ht : M.den t = M.code A) {b : Bool} :
    V.val X (.tr t) b ↔ V.val X A b := by
  rw [V.val_tr h.1, ht, ← code_mem_jump, h.2]

/-- **Transparency**: at a fixed point `T ‘A’` has the value of `A`. -/
theorem IsFixed.val_tr_quote (h : V.IsFixed X) {b : Bool} :
    V.val X (.tr (.quote A)) b ↔ V.val X A b := h.val_tr_iff rfl

/-- The classical extensions that make all T-biconditionals true and contain only sentences are the
fixed points that are defined everywhere. -/
theorem isFixed_total_iff {h : Set M.Dom} :
    V.IsFixed (h, hᶜ) ↔ M.Tarskian h ∧ h ⊆ Set.range M.code := by
  rw [IsFixed, jump_total, ← GroundModel.revise_eq_iff]
  constructor
  · exact fun h' => congrArg Prod.fst h'.2
  · exact fun h' => ⟨consistent_total h, by rw [h']⟩

/-! ### Stages -/

variable (V)

/-- The stage `α` of the construction that starts with `X`: the jump is applied again and again, and
at limits all that has been reached is collected. -/
noncomputable def stageFrom (X : Partial M.Dom) (α : Ordinal.{0}) : Partial M.Dom :=
  OrdinalApprox.lfpApprox V.jump X α

/-- The stage `α` of the construction that starts with an undefined truth predicate. -/
noncomputable abbrev stage (α : Ordinal.{0}) : Partial M.Dom := V.stageFrom ⊥ α

/-- The least fixed point of the jump. -/
def least : Partial M.Dom := V.jump.lfp

variable {V}

/-- The construction starts with `X`. -/
theorem stageFrom_zero : V.stageFrom X 0 = X := OrdinalApprox.lfpApprox_zero _

/-- The next stage is the jump of the present one. -/
theorem stageFrom_succ (hX : X ≤ V.jump X) (α : Ordinal) :
    V.stageFrom X (α + 1) = V.jump (V.stageFrom X α) := OrdinalApprox.lfpApprox_add_one _ hX α

/-- A limit stage is the union of the stages before it. -/
theorem stageFrom_limit {α : Ordinal} (hα : Order.IsSuccLimit α) :
    V.stageFrom X α = ⨆ β : Set.Iio α, V.stageFrom X β :=
  OrdinalApprox.lfpApprox_of_isSuccLimit _ hα

/-- The stages increase. -/
theorem stageFrom_mono : Monotone (V.stageFrom X) := OrdinalApprox.lfpApprox_mono_right _

/-- All stages are consistent. -/
theorem consistent_stageFrom (hc : Consistent X) (hX : X ≤ V.jump X) (α : Ordinal) :
    Consistent (V.stageFrom X α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [stageFrom_zero]
  | add_one α ih =>
    rw [stageFrom_succ hX]
    exact consistent_jump ih
  | limit α hα ih =>
    rw [stageFrom_limit hα]
    refine consistent_sSup ?_
    rintro _ ⟨⟨β, hβ⟩, rfl⟩ _ ⟨⟨γ, hγ⟩, rfl⟩
    refine (ih (max β γ) (max_lt hβ hγ)).mono (sup_le ?_ ?_)
    · exact stageFrom_mono (le_max_left β γ)
    · exact stageFrom_mono (le_max_right β γ)

/-- **Fixed points above a given extension.** If `X` is consistent and contained in its jump, then
some stage of the construction that starts with `X` is the least fixed point that contains `X`. -/
theorem exists_isFixed_above (hc : Consistent X) (hX : X ≤ V.jump X) :
    ∃ α, V.IsFixed (V.stageFrom X α) ∧ X ≤ V.stageFrom X α ∧
      ∀ Y, V.jump Y = Y → X ≤ Y → V.stageFrom X α ≤ Y :=
  ⟨_, ⟨consistent_stageFrom hc hX _, OrdinalApprox.lfpApprox_ord_mem_fixedPoint V.jump hX⟩,
    OrdinalApprox.le_lfpApprox _,
    fun _ hY h => OrdinalApprox.lfpApprox_le_of_mem_fixedPoints V.jump hY h _⟩

/-- **The inductive stages reach the least fixed point.** -/
theorem exists_stage_eq_least : ∃ α, V.stage α = V.least :=
  OrdinalApprox.lfp_mem_range_lfpApprox V.jump

/-- All stages are contained in the least fixed point. -/
theorem stage_le_least (α : Ordinal) : V.stage α ≤ V.least :=
  OrdinalApprox.lfpApprox_le_of_mem_fixedPoints V.jump V.jump.map_lfp bot_le α

/-- **The least fixed point** is consistent. -/
theorem isFixed_least : V.IsFixed V.least := by
  obtain ⟨α, hα⟩ := V.exists_stage_eq_least
  refine ⟨hα ▸ consistent_stageFrom ?_ bot_le α, V.jump.map_lfp⟩
  exact Set.disjoint_empty _

/-- The least fixed point is contained in every other one. -/
theorem IsFixed.least_le (h : V.IsFixed X) : V.least ≤ X := V.jump.lfp_le_fixed h.2

/-! ### Maximal and intrinsic fixed points -/

/-- **Every fixed point is contained in a maximal one.** -/
theorem exists_maximal_above (h : V.IsFixed X) : ∃ Y, X ≤ Y ∧ Maximal V.IsFixed Y := by
  refine zorn_le_nonempty₀ {Y | V.IsFixed Y} (fun c hc hch Y hY => ?_) X h
  have h₁ : Consistent (sSup c) := consistent_sSup fun Z hZ W hW => by
    rcases hch.total hZ hW with h | h
    · rw [sup_eq_right.mpr h]; exact (hc hW).1
    · rw [sup_eq_left.mpr h]; exact (hc hZ).1
  have h₂ : sSup c ≤ V.jump (sSup c) := sSup_le fun Z hZ =>
    (hc hZ).2.ge.trans (V.jump.monotone (le_sSup hZ))
  obtain ⟨α, hα, h₃, -⟩ := exists_isFixed_above h₁ h₂
  exact ⟨_, hα, fun Z hZ => (le_sSup hZ).trans h₃⟩

variable (V)

/-- An intrinsic fixed point does not conflict with any fixed point: nothing is true in the one and
false in the other. -/
def Intrinsic (X : Partial M.Dom) : Prop := V.IsFixed X ∧ ∀ Y, V.IsFixed Y → Consistent (X ⊔ Y)

variable {V}

/-- The least fixed point is intrinsic. -/
theorem intrinsic_least : V.Intrinsic V.least :=
  ⟨isFixed_least, fun Y hY => by rw [sup_eq_right.mpr hY.least_le]; exact hY.1⟩

/-- **There is a greatest intrinsic fixed point.** -/
theorem exists_greatest_intrinsic : ∃ X, IsGreatest {X | V.Intrinsic X} X := by
  set s := {X | V.Intrinsic X}
  -- the union of all intrinsic fixed points does not conflict with any fixed point
  have h₁ (Y : Partial M.Dom) (hY : V.IsFixed Y) : Consistent (sSup s ⊔ Y) := by
    rw [sup_comm, ← sSup_insert]
    refine consistent_sSup ?_
    rintro Z (rfl | hZ) W (rfl | hW)
    · rw [sup_idem]; exact hY.1
    · rw [sup_comm]; exact hW.2 _ hY
    · exact hZ.2 _ hY
    · exact hZ.2 _ hW.1
  have h₂ : sSup s ≤ V.jump (sSup s) := sSup_le fun Z hZ =>
    hZ.1.2.ge.trans (V.jump.monotone (le_sSup hZ))
  have h₃ : Consistent (sSup s) := (h₁ _ isFixed_least).mono le_sup_left
  obtain ⟨α, hα, h₄, h₅⟩ := exists_isFixed_above h₃ h₂
  refine ⟨_, ⟨hα, fun Y hY => ?_⟩, fun Z hZ => (le_sSup hZ).trans h₄⟩
  have h₆ : sSup s ⊔ Y ≤ V.jump (sSup s ⊔ Y) := sup_le
    (h₂.trans (V.jump.monotone le_sup_left)) (hY.2.ge.trans (V.jump.monotone le_sup_right))
  obtain ⟨β, hβ, h₇, -⟩ := exists_isFixed_above (h₁ Y hY) h₆
  exact hβ.1.mono (sup_le (h₅ _ hβ.2 (le_sup_left.trans h₇)) (le_sup_right.trans h₇))

/-! ### The status of sentences -/

variable (V)

/-- A sentence is grounded if it has a value at the least fixed point. -/
def Grounded (A : Sentence S) : Prop := ∃ b, V.val V.least A b

/-- A sentence is paradoxical if it has no value at any fixed point. -/
def Paradoxical (A : Sentence S) : Prop := ∀ X, V.IsFixed X → ∀ b, ¬ V.val X A b

variable {V}

/-- A grounded sentence has the same value at all fixed points. -/
theorem IsFixed.val_of_least (h : V.IsFixed X) {b : Bool} (hA : V.val V.least A b) : V.val X A b :=
  V.mono h.least_le hA

/-- A grounded sentence is not paradoxical. -/
theorem Grounded.not_paradoxical (h : V.Grounded A) : ¬ V.Paradoxical A := fun h' =>
  let ⟨b, hb⟩ := h; h' _ isFixed_least b hb

/-- A sentence is grounded iff it gets a value at some stage. (Kripke calls the first such stage its
level.) -/
theorem grounded_iff_exists_stage : V.Grounded A ↔ ∃ α b, V.val (V.stage α) A b := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨α, hα⟩ := V.exists_stage_eq_least
    exact ⟨α, b, hα ▸ hb⟩
  · rintro ⟨α, b, hb⟩
    exact ⟨b, V.mono (stage_le_least α) hb⟩

/-- `T t` is grounded iff the sentence that `t` denotes is grounded. -/
theorem grounded_tr_iff {t : Term S 0} (ht : M.den t = M.code A) :
    V.Grounded (.tr t) ↔ V.Grounded A :=
  exists_congr fun _ => isFixed_least.val_tr_iff ht

/-- **The Liar is paradoxical**: it has no value at any fixed point. -/
theorem paradoxical_liar {c : S.Name} (hc : M.IsLiar c) : V.Paradoxical (.neg (.tr (.name c))) := by
  intro X hX b hb
  have h : V.val X (.neg (.tr (.name c))) !b :=
    (hX.val_tr_iff (t := .name c) hc).mp (V.val_neg.mp hb)
  cases b with
  | true => exact V.consistent hX.1 hb h
  | false => exact V.consistent hX.1 h hb

/-- **The truth-teller** is true at one fixed point and false at another. -/
theorem truthTeller {c : S.Name} (hc : M.IsTruthTeller c) (b : Bool) :
    ∃ X, V.IsFixed X ∧ V.val X (.tr (.name c)) b := by
  let τ : Sentence S := .tr (.name c)
  obtain ⟨X, hX, hX', hτ⟩ : ∃ X : Partial M.Dom, Consistent X ∧ X ≤ V.jump X ∧
      M.code τ ∈ side X b := by
    cases b with
    | true =>
      refine ⟨({M.code τ}, ∅), Set.disjoint_empty _, ⟨?_, Set.empty_subset _⟩, rfl⟩
      rintro _ rfl
      exact code_mem_jump (b := true).mpr
        ((V.val_tr (X := ({M.code τ}, ∅)) (Set.disjoint_empty _)).mpr hc)
    | false =>
      refine ⟨(∅, {M.code τ}), Set.empty_disjoint _, ⟨Set.empty_subset _, ?_⟩, rfl⟩
      rintro _ rfl
      exact code_mem_jump (b := false).mpr
        ((V.val_tr (X := (∅, {M.code τ})) (Set.empty_disjoint _)).mpr hc)
  obtain ⟨α, hα, h, -⟩ := exists_isFixed_above hX hX'
  refine ⟨_, hα, (V.val_tr hα.1).mpr (side_mono h b ?_)⟩
  rwa [show M.den (.name c) = M.name c from rfl, hc]

/-- The truth-teller is not paradoxical. -/
theorem not_paradoxical_truthTeller {c : S.Name} (hc : M.IsTruthTeller c) :
    ¬ V.Paradoxical (.tr (.name c)) := fun h =>
  let ⟨X, hX, h'⟩ := V.truthTeller hc true; h X hX true h'

/-- The truth-teller has no value at an intrinsic fixed point. -/
theorem Intrinsic.not_val_truthTeller (hX : V.Intrinsic X) {c : S.Name} (hc : M.IsTruthTeller c)
    (b : Bool) : ¬ V.val X (.tr (.name c)) b := by
  intro h
  obtain ⟨Y, hY, h'⟩ := V.truthTeller hc !b
  have h₁ := side_mono (le_sup_left (a := X) (b := Y)) b ((V.val_tr hX.1.1).mp h)
  have h₂ := side_mono (le_sup_right (a := X) (b := Y)) (!b) ((V.val_tr hY.1).mp h')
  cases b with
  | true => exact (hX.2 Y hY).false_of_mem h₁ h₂
  | false => exact (hX.2 Y hY).false_of_mem h₂ h₁

/-- The truth-teller is not grounded. -/
theorem not_grounded_truthTeller {c : S.Name} (hc : M.IsTruthTeller c) :
    ¬ V.Grounded (.tr (.name c)) := fun ⟨b, hb⟩ => intrinsic_least.not_val_truthTeller hc b hb

/-- If there is a truth-teller, there is no greatest fixed point. -/
theorem not_exists_greatest {c : S.Name} (hc : M.IsTruthTeller c) :
    ¬ ∃ X, IsGreatest {X | V.IsFixed X} X := by
  rintro ⟨X, hX, h⟩
  obtain ⟨Y, hY, h₁⟩ := V.truthTeller hc true
  obtain ⟨Z, hZ, h₂⟩ := V.truthTeller hc false
  exact V.consistent hX.1 (V.mono (h hY) h₁) (V.mono (h hZ) h₂)

/-- If there is a paradoxical sentence, the classical revision rule has no fixed point: no set of
sentences makes all T-biconditionals true. -/
theorem Paradoxical.revise_ne (hA : V.Paradoxical A) (h : Set M.Dom) : M.revise h ≠ h := by
  intro hh
  have hX : V.IsFixed (h, hᶜ) := isFixed_total_iff.mpr (GroundModel.revise_eq_iff.mp hh)
  by_cases hA' : M.True h A
  · exact hA _ hX true (V.val_total.mpr (by simp [hA']))
  · exact hA _ hX false (V.val_total.mpr (by simp [hA']))

end Scheme

/-! ### Comparison of the schemes -/

section Comparison

variable {M : GroundModel S}

/-- If one scheme gives values to more sentences than another, for all consistent partial
extensions, then its least fixed point is greater. -/
theorem least_le_least {V W : Scheme M}
    (h : ∀ X, Consistent X → ∀ A b, V.val X A b → W.val X A b) : V.least ≤ W.least := by
  have hW : W.IsFixed W.least := Scheme.isFixed_least
  refine V.jump.lfp_le (le_trans ?_ hW.2.le)
  exact ⟨fun _ ⟨A, hA, h'⟩ => ⟨A, hA, h _ hW.1 _ _ h'⟩, fun _ h' A hA => h _ hW.1 _ _ (h' A hA)⟩

/-- The least fixed point of the weak Kleene scheme is contained in that of the strong one. -/
theorem least_weak_le_strong : (weakKleene M).least ≤ (strongKleene M).least :=
  least_le_least fun _ _ _ _ => strong_of_weak _ _ _

/-- The least fixed point of every scheme in the sense of `Scheme`, in particular of the strong
Kleene scheme, is contained in that of supervaluation. -/
theorem least_le_super (V : Scheme M) : V.least ≤ (supervaluation M).least :=
  least_le_least fun _ _ _ _ => V.super_of_val

/-- The formula does not contain the truth predicate. (Quotation marks make names, so the truth
predicate may occur in quoted sentences.) -/
def Formula.TFree : {n : ℕ} → Formula S n → Prop
  | _, .rel _ _ => True
  | _, .eq _ _ => True
  | _, .tr _ => False
  | _, .neg φ => φ.TFree
  | _, .and φ ψ => φ.TFree ∧ ψ.TFree
  | _, .all φ => φ.TFree

theorem weak_of_tFree {φ : Formula S n} (hφ : φ.TFree) (X : Partial M.Dom) (h : Set M.Dom)
    (e : Fin n → M.Dom) (b : Bool) : φ.Weak M X e b ↔ (φ.Holds M h e ↔ b = true) := by
  rw [← weak_total]
  induction φ generalizing b with
  | rel r t => rfl
  | eq s t => rfl
  | tr t => exact hφ.elim
  | neg φ ih => exact ih hφ e _
  | and φ ψ ih₁ ih₂ =>
    cases b <;> simp only [Formula.Weak, ih₁ hφ.1, ih₂ hφ.2]
  | all φ ih => cases b <;> simp only [Formula.Weak, ih hφ]

/-- **Sentences without the truth predicate are grounded**, and have their classical value at every
fixed point. This is stated for the three schemes. -/
theorem val_of_tFree {A : Sentence S} (hA : A.TFree) (X : Partial M.Dom) (h : Set M.Dom) (b : Bool)
    (hb : M.True h A ↔ b = true) :
    (weakKleene M).val X A b ∧ (strongKleene M).val X A b ∧ (supervaluation M).val X A b := by
  have h₁ := (weak_of_tFree hA X h ![] b).mpr hb
  have h₂ := strong_of_weak _ _ _ h₁
  exact ⟨h₁, h₂, super_of_strong h₂⟩

end Comparison

end TheoriesOfTruth
