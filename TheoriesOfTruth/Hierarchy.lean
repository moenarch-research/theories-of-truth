/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import TheoriesOfTruth.Language
public import Mathlib.Logic.Function.Basic

/-!
# Tarski's hierarchy

Tarski's way out of the paradoxes: truth for a language is not expressed in this language, but in a
richer one. We take a language without truth predicate and add predicates `T₀, T₁, T₂, …`. A formula
has the level `k` if it contains only truth predicates `Tⱼ` with `j < k`. The predicate `Tₖ` is true
of the true sentences of the level `k`, and is itself of the level `k + 1`.

All names of the language may denote any sentence, so a name `c` can still denote the sentence
`¬ Tₖ c`. This sentence is harmless. It has the level `k + 1`, so `Tₖ` does not apply to it. It is
true, and `Tₖ₊₁` says so.

## Main statements

* `GroundModel.hierarchy_tr_iff`: the hierarchy exists. `Tₖ t` is true iff `t` denotes a true
  sentence of the level `k`.
* `GroundModel.hierarchy_tSchema`: the biconditional `Tₖ ‘A’ ↔ A` is true for all sentences `A` of
  the level `k`.
* `GroundModel.hierarchy_liar`: what becomes of the Liar.
* `GroundModel.not_defines_level`: no formula of the level `k` defines truth for the sentences of
  the level `k`, if there is a name for the Liar sentence of this formula.

## References

* A. Tarski, *Der Wahrheitsbegriff in den formalisierten Sprachen*, Studia Philosophica 1, 1935
* A. Tarski, *The semantic conception of truth*, Philosophy and Phenomenological Research 4, 1944
-/

@[expose] public section

namespace TheoriesOfTruth

/-- Adds truth predicates `T₀, T₁, …` to a signature. They are relation symbols with one argument,
and have nothing to do with the untyped predicate `Formula.tr`. -/
def Signature.typed (S : Signature) : Signature where
  Name := S.Name
  Rel := S.Rel ⊕ ℕ
  arity := Sum.elim S.arity fun _ => 1

variable {S : Signature} {n m : ℕ}

/-- The formula `Tₖ t`. -/
def Formula.typedTr (k : ℕ) (t : Term S.typed n) : Formula S.typed n := .rel (.inr k) fun _ => t

/-- The formula is of the level `k`: it does not use the untyped truth predicate, and of the typed
ones it uses only `Tⱼ` with `j < k`. Quoted sentences do not count, because quotation marks make
names. -/
def Formula.IsLevel (k : ℕ) : {n : ℕ} → Formula S.typed n → Prop
  | _, .rel (.inl _) _ => True
  | _, .rel (.inr j) _ => j < k
  | _, .eq _ _ => True
  | _, .tr _ => False
  | _, .neg φ => φ.IsLevel k
  | _, .and φ ψ => φ.IsLevel k ∧ ψ.IsLevel k
  | _, .all φ => φ.IsLevel k

/-- A formula of some level belongs to all higher levels. -/
theorem Formula.IsLevel.mono {k l : ℕ} (hkl : k ≤ l) {φ : Formula S.typed n} (h : φ.IsLevel k) :
    φ.IsLevel l := by
  induction φ with
  | rel r t => cases r with
    | inl r => trivial
    | inr j => exact lt_of_lt_of_le (b := k) h hkl
  | eq s t => trivial
  | tr t => exact h
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all φ ih => exact ih h

/-- Substitution does not change the level of a formula. -/
theorem Formula.isLevel_subst {k : ℕ} (φ : Formula S.typed n) :
    ∀ {m : ℕ} (σ : Fin n → Term S.typed m), (φ.subst σ).IsLevel k ↔ φ.IsLevel k := by
  induction φ with
  | rel r t => intro m σ; cases r <;> rfl
  | eq s t => intro m σ; rfl
  | tr t => intro m σ; rfl
  | neg φ ih => intro m σ; exact ih σ
  | and φ ψ ih₁ ih₂ => intro m σ; exact and_congr (ih₁ σ) (ih₂ σ)
  | all φ ih => intro m σ; exact ih _

namespace GroundModel

variable (B : GroundModel S.typed)

/-- The model `B`, in which the predicate `Tₖ` is given the extension `T k`. -/
def withTruth (T : ℕ → Set B.Dom) : GroundModel S.typed where
  Dom := B.Dom
  code := B.code
  code_injective := B.code_injective
  name := B.name
  rel
    | .inl r => B.rel (.inl r)
    | .inr k => fun d => d (0 : Fin 1) ∈ T k

/-- The first `k` extensions of the hierarchy. The predicates `Tⱼ` with `j ≥ k` are still empty. -/
def typedStage : ℕ → ℕ → Set B.Dom
  | 0 => fun _ => ∅
  | k + 1 => Function.update (typedStage k) k
      {d | ∃ A, B.code A = d ∧ A.IsLevel k ∧ (B.withTruth (typedStage k)).True ∅ A}

/-- **Tarski's hierarchy** over the model `B`. The symbols of the base language keep their meaning,
and `Tₖ` gets the extension that is formed at the step `k`. -/
def hierarchy : GroundModel S.typed := B.withTruth fun k => B.typedStage (k + 1) k

variable {B}

/-- The truth value of a formula of the level `k` depends only on the extensions of `Tⱼ` for
`j < k`. -/
theorem holds_congr_of_isLevel {T T' : ℕ → Set B.Dom} {k : ℕ} (hT : ∀ j < k, T j = T' j)
    {φ : Formula S.typed n} (hφ : φ.IsLevel k) (e : Fin n → B.Dom) :
    φ.Holds (B.withTruth T) ∅ e ↔ φ.Holds (B.withTruth T') ∅ e := by
  have hev {m : ℕ} (t : Term S.typed m) (e : Fin m → B.Dom) :
      t.eval (B.withTruth T) e = t.eval (B.withTruth T') e := by cases t <;> rfl
  induction φ with
  | rel r t => cases r with
    | inl r =>
      exact iff_of_eq (congrArg (B.rel (.inl r)) (funext fun i => hev (t i) e))
    | inr j =>
      change (t (0 : Fin 1)).eval (B.withTruth T) e ∈ T j ↔
        (t (0 : Fin 1)).eval (B.withTruth T') e ∈ T' j
      rw [hev, hT j hφ]
      rfl
  | eq s t =>
    change s.eval (B.withTruth T) e = t.eval (B.withTruth T) e ↔ _
    rw [hev, hev]
    rfl
  | tr t => exact hφ.elim
  | neg φ ih => exact not_congr (ih hφ e)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 e) (ih₂ hφ.2 e)
  | all φ ih => exact forall_congr' fun d => ih hφ _

theorem typedStage_of_lt {j k : ℕ} (h : j < k) : B.typedStage k j = B.typedStage (j + 1) j := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [typedStage, Function.update_of_ne h.ne, ih h]
    · rfl

/-- **The hierarchy exists**: `Tₖ t` is true iff `t` denotes a true sentence of the level `k`. -/
theorem hierarchy_tr_iff (k : ℕ) (t : Term S.typed 0) : B.hierarchy.True ∅ (.typedTr k t) ↔
    ∃ A, B.hierarchy.den t = B.hierarchy.code A ∧ A.IsLevel k ∧ B.hierarchy.True ∅ A := by
  change B.hierarchy.den t ∈ B.typedStage (k + 1) k ↔ _
  rw [typedStage, Function.update_self]
  have key {A : Sentence S.typed} (hA : A.IsLevel k) :
      (B.withTruth (B.typedStage k)).True ∅ A ↔ B.hierarchy.True ∅ A :=
    holds_congr_of_isLevel (fun j hj => typedStage_of_lt hj) hA _
  exact ⟨fun ⟨A, h, hA, h'⟩ => ⟨A, h.symm, hA, (key hA).mp h'⟩,
    fun ⟨A, h, hA, h'⟩ => ⟨A, h.symm, hA, (key hA).mpr h'⟩⟩

/-- If `t` denotes the sentence `A` of the level `k`, then `Tₖ t` is true iff `A` is. -/
theorem hierarchy_tr_iff_of_den {k : ℕ} {t : Term S.typed 0} {A : Sentence S.typed}
    (ht : B.hierarchy.den t = B.hierarchy.code A) (hA : A.IsLevel k) :
    B.hierarchy.True ∅ (.typedTr k t) ↔ B.hierarchy.True ∅ A := by
  rw [hierarchy_tr_iff]
  refine ⟨fun ⟨A', h, _, h'⟩ => ?_, fun h => ⟨A, ht, hA, h⟩⟩
  rwa [B.hierarchy.code_injective (ht.symm.trans h)]

/-- **The T-schema for each level**: `Tₖ ‘A’ ↔ A` is true for the sentences `A` of the level `k`. -/
theorem hierarchy_tSchema {k : ℕ} {A : Sentence S.typed} (hA : A.IsLevel k) :
    B.hierarchy.True ∅ (.iff (.typedTr k (.quote A)) A) :=
  holds_iff.mpr (hierarchy_tr_iff_of_den rfl hA)

/-- The formula `Tₖ x` defines truth for the sentences of the level `k`. -/
theorem hierarchy_defines (k : ℕ) :
    B.hierarchy.Defines ∅ (.typedTr k (.var 0)) {A | A.IsLevel k} := fun A hA =>
  (true_inst (M := B.hierarchy) (.typedTr k (.var 0)) (.quote A)).symm.trans
    (hierarchy_tr_iff_of_den (t := .quote A) rfl hA)

/-- **The Liar in the hierarchy.** Let the name `c` denote the sentence `¬ Tₖ c`. This sentence is
of the level `k + 1`, but not of the level `k`. It is true, and `Tₖ₊₁ c` is true too. -/
theorem hierarchy_liar {k : ℕ} {c : S.Name}
    (hc : B.name c = B.code (.neg (.typedTr k (.name c)))) :
    let L : Sentence S.typed := .neg (.typedTr k (.name c))
    L.IsLevel (k + 1) ∧ ¬ L.IsLevel k ∧ B.hierarchy.True ∅ L ∧
      B.hierarchy.True ∅ (.typedTr (k + 1) (.name c)) := by
  intro L
  have h₁ : L.IsLevel (k + 1) := Nat.lt_succ_self k
  have h₂ : ¬ L.IsLevel k := lt_irrefl k
  have h₃ : B.hierarchy.True ∅ L := by
    rw [true_neg, hierarchy_tr_iff]
    rintro ⟨A, h, hA, -⟩
    have h : L = A := B.code_injective (hc.symm.trans h)
    exact h₂ (h ▸ hA)
  exact ⟨h₁, h₂, h₃, (hierarchy_tr_iff_of_den (B := B) (t := .name c) hc h₁).mpr h₃⟩

/-- **Truth for a level is not definable in this level.** Let `φ(x)` be a formula of the level `k`,
and let the name `c` denote the sentence `¬ φ(c)`. Then `φ` does not define truth for the sentences
of the level `k`. By `hierarchy_defines` a formula of the next level does. -/
theorem not_defines_level {k : ℕ} {φ : Formula S.typed 1} (hφ : φ.IsLevel k) {c : S.Name}
    (hc : B.name c = B.code (φ.neg.inst (.name c))) :
    ¬ B.hierarchy.Defines ∅ φ {A | A.IsLevel k} :=
  not_defines (M := B.hierarchy) (c := c) hc ((Formula.isLevel_subst φ _).mpr hφ)

end GroundModel

end TheoriesOfTruth
