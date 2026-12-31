/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List

/-!
# Languages that can talk about their own sentences

A truth language is a first-order language with names, relation symbols, equality, a truth predicate
`T`, and a quotation name `‘A’` for each of its sentences `A`. A ground model interprets everything
except `T`. Its domain contains the sentences of the language, and `‘A’` denotes `A`. Self-reference
comes from the other names: nothing prevents a name `c` from denoting the sentence `¬ T c`.

The definitions follow the entry of Kremer and Rivello in the Stanford Encyclopedia, which follows
Gupta and Belnap. There are no function symbols.

## Main definitions

* `Term S n`, `Formula S n`: terms and formulas with `n` free variables; `Sentence S`.
* `GroundModel S`: the ground models.
* `Formula.Holds M h φ e`, `GroundModel.True M h A`: classical truth, if `h` is the extension of
  `T`.
* `GroundModel.revise M h`: the set of the sentences that are true if `h` is the extension of `T`.
* `GroundModel.Tarskian M h`: all T-biconditionals are true if `h` is the extension of `T`.
* `GroundModel.SelfReferential M`: each formula `φ(x)` has a name `c` that denotes `φ(c)`.

## Main statements

* `GroundModel.not_defines`: **Tarski's theorem**, for a set of sentences and one name: if `c`
  denotes the sentence `¬ φ(c)`, then `φ` does not define truth for any set of sentences with this
  sentence.
* `GroundModel.tarski_undefinability`: in a self-referential model no formula defines truth.
* `GroundModel.not_tarskian_of_liar`: with a name for a Liar sentence no extension of `T` makes all
  T-biconditionals true.
* `exists_selfReferential`: self-referential models exist for every countable language with
  infinitely many names.

## References

* A. Tarski, *Der Wahrheitsbegriff in den formalisierten Sprachen*, Studia Philosophica 1, 1935
* A. Gupta and N. Belnap, *The Revision Theory of Truth*, 1993
* P. Kremer and E. Rivello, *The Revision Theory of Truth*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace TheoriesOfTruth

/-! ### Syntax -/

/-- The symbols of a truth language apart from the truth predicate, quotation names and the logical
symbols. -/
structure Signature where
  /-- The names, without the quotation names. -/
  Name : Type
  /-- The relation symbols. -/
  Rel : Type
  /-- The number of arguments of a relation symbol. -/
  arity : Rel → ℕ

mutual

/-- Terms with the free variables `0, …, n - 1`. -/
inductive Term (S : Signature) : ℕ → Type
  /-- A variable. -/
  | var {n : ℕ} (i : Fin n) : Term S n
  /-- A name. -/
  | name {n : ℕ} (c : S.Name) : Term S n
  /-- The quotation name of a sentence. -/
  | quote {n : ℕ} (A : Formula S 0) : Term S n

/-- Formulas with the free variables `0, …, n - 1`. The quantifier `all` binds the variable `0`. -/
inductive Formula (S : Signature) : ℕ → Type
  /-- A relation between terms. -/
  | rel {n : ℕ} (r : S.Rel) (t : Fin (S.arity r) → Term S n) : Formula S n
  /-- An equation. -/
  | eq {n : ℕ} (s t : Term S n) : Formula S n
  /-- The truth predicate. -/
  | tr {n : ℕ} (t : Term S n) : Formula S n
  /-- Negation. -/
  | neg {n : ℕ} (φ : Formula S n) : Formula S n
  /-- Conjunction. -/
  | and {n : ℕ} (φ ψ : Formula S n) : Formula S n
  /-- Universal quantification. -/
  | all {n : ℕ} (φ : Formula S (n + 1)) : Formula S n

end

/-- A sentence is a formula without free variables. -/
abbrev Sentence (S : Signature) := Formula S 0

variable {S : Signature} {n m : ℕ}

/-- Induction on formulas. The sentences that are quoted in a formula do not count as parts of
it. -/
@[elab_as_elim, induction_eliminator]
theorem Formula.ind {motive : ∀ n, Formula S n → Prop}
    (rel : ∀ {n} r (t : Fin (S.arity r) → Term S n), motive n (.rel r t))
    (eq : ∀ {n} (s t : Term S n), motive n (.eq s t))
    (tr : ∀ {n} (t : Term S n), motive n (.tr t))
    (neg : ∀ {n} (φ : Formula S n), motive n φ → motive n (.neg φ))
    (and : ∀ {n} (φ ψ : Formula S n), motive n φ → motive n ψ → motive n (.and φ ψ))
    (all : ∀ {n} (φ : Formula S (n + 1)), motive (n + 1) φ → motive n (.all φ)) :
    ∀ {n} (φ : Formula S n), motive n φ
  | _, .rel r t => rel r t
  | _, .eq s t => eq s t
  | _, .tr t => tr t
  | _, .neg φ => neg φ (Formula.ind rel eq tr neg and all φ)
  | _, .and φ ψ => and φ ψ (Formula.ind rel eq tr neg and all φ)
      (Formula.ind rel eq tr neg and all ψ)
  | _, .all φ => all φ (Formula.ind rel eq tr neg and all φ)

namespace Formula

/-- Disjunction. -/
def or (φ ψ : Formula S n) : Formula S n := .neg (.and (.neg φ) (.neg ψ))

/-- The conditional. -/
def imp (φ ψ : Formula S n) : Formula S n := .neg (.and φ (.neg ψ))

/-- The biconditional. -/
def iff (φ ψ : Formula S n) : Formula S n := .and (imp φ ψ) (imp ψ φ)

/-- Existential quantification. -/
def ex (φ : Formula S (n + 1)) : Formula S n := .neg (.all (.neg φ))

end Formula

/-- Replaces the variables in a term. -/
def Term.subst (σ : Fin n → Term S m) : Term S n → Term S m
  | .var i => σ i
  | .name c => .name c
  | .quote A => .quote A

/-- Extends a substitution to one more variable, which is not changed. -/
def liftSubst (σ : Fin n → Term S m) : Fin (n + 1) → Term S (m + 1) :=
  Fin.cons (.var 0) fun i => (σ i).subst fun j => .var j.succ

/-- Replaces the free variables in a formula. Sentences inside quotation marks are not changed. -/
def Formula.subst : {n m : ℕ} → (Fin n → Term S m) → Formula S n → Formula S m
  | _, _, σ, .rel r t => .rel r fun i => (t i).subst σ
  | _, _, σ, .eq s t => .eq (s.subst σ) (t.subst σ)
  | _, _, σ, .tr t => .tr (t.subst σ)
  | _, _, σ, .neg φ => .neg (φ.subst σ)
  | _, _, σ, .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .all φ => .all (φ.subst (liftSubst σ))

/-- The sentence `φ(t)`. -/
def Formula.inst (φ : Formula S 1) (t : Term S 0) : Sentence S := φ.subst fun _ => t

/-! ### Ground models -/

/-- A ground model interprets the names and the relation symbols, but not the truth predicate. The
map `code` puts the sentences into the domain. -/
structure GroundModel (S : Signature) where
  /-- The domain. -/
  Dom : Type
  /-- The sentence as an element of the domain. -/
  code : Sentence S → Dom
  /-- Different sentences are different elements. -/
  code_injective : Function.Injective code
  /-- What the names denote. -/
  name : S.Name → Dom
  /-- The relations. -/
  rel : (r : S.Rel) → (Fin (S.arity r) → Dom) → Prop

variable (M : GroundModel S)

/-- What a term denotes, if `e` assigns values to the variables. The quotation name of `A` denotes
`A`. -/
def Term.eval (e : Fin n → M.Dom) : Term S n → M.Dom
  | .var i => e i
  | .name c => M.name c
  | .quote A => M.code A

/-- Classical truth of a formula, if `h` is the extension of the truth predicate. -/
def Formula.Holds (h : Set M.Dom) : {n : ℕ} → Formula S n → (Fin n → M.Dom) → Prop
  | _, .rel r t, e => M.rel r fun i => (t i).eval M e
  | _, .eq s t, e => s.eval M e = t.eval M e
  | _, .tr t, e => t.eval M e ∈ h
  | _, .neg φ, e => ¬ φ.Holds h e
  | _, .and φ ψ, e => φ.Holds h e ∧ ψ.Holds h e
  | _, .all φ, e => ∀ d, φ.Holds h (Fin.cons d e)

variable {M} {h : Set M.Dom} {e : Fin n → M.Dom}

section Connectives

variable {φ ψ : Formula S n}

@[simp]
theorem holds_or : (φ.or ψ).Holds M h e ↔ φ.Holds M h e ∨ ψ.Holds M h e := by
  simp only [Formula.or, Formula.Holds]
  tauto

@[simp]
theorem holds_imp : (φ.imp ψ).Holds M h e ↔ (φ.Holds M h e → ψ.Holds M h e) := by
  simp only [Formula.imp, Formula.Holds]
  tauto

@[simp]
theorem holds_iff : (φ.iff ψ).Holds M h e ↔ (φ.Holds M h e ↔ ψ.Holds M h e) := by
  simp only [Formula.iff, Formula.Holds, holds_imp]
  tauto

@[simp]
theorem holds_ex {φ : Formula S (n + 1)} :
    φ.ex.Holds M h e ↔ ∃ d, φ.Holds M h (Fin.cons d e) := by
  simp only [Formula.ex, Formula.Holds, not_forall, not_not]

end Connectives

theorem Term.eval_subst (σ : Fin n → Term S m) (e : Fin m → M.Dom) (t : Term S n) :
    (t.subst σ).eval M e = t.eval M fun i => (σ i).eval M e := by
  cases t <;> rfl

theorem eval_liftSubst (σ : Fin n → Term S m) (e : Fin m → M.Dom) (d : M.Dom) :
    (fun i => (liftSubst σ i).eval M (Fin.cons d e)) =
      Fin.cons d fun i => (σ i).eval M e := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  simp only [liftSubst, Fin.cons_succ, Term.eval_subst]
  rfl

/-- Substitution and evaluation commute. -/
theorem holds_subst (φ : Formula S n) : ∀ {m : ℕ} (σ : Fin n → Term S m) (e : Fin m → M.Dom),
    (φ.subst σ).Holds M h e ↔ φ.Holds M h fun i => (σ i).eval M e := by
  induction φ with
  | rel r t => intro m σ e; simp only [Formula.subst, Formula.Holds, Term.eval_subst]
  | eq s t => intro m σ e; simp only [Formula.subst, Formula.Holds, Term.eval_subst]
  | tr t => intro m σ e; simp only [Formula.subst, Formula.Holds, Term.eval_subst]
  | neg φ ih => intro m σ e; simp only [Formula.subst, Formula.Holds, ih]
  | and φ ψ ih₁ ih₂ => intro m σ e; simp only [Formula.subst, Formula.Holds, ih₁, ih₂]
  | all φ ih => intro m σ e; simp only [Formula.subst, Formula.Holds, ih, eval_liftSubst]

namespace GroundModel

variable (M)

/-- The sentence `A` is true, if `h` is the extension of the truth predicate. -/
def True (h : Set M.Dom) (A : Sentence S) : Prop := A.Holds M h ![]

/-- What a closed term denotes. -/
def den (t : Term S 0) : M.Dom := t.eval M ![]

/-- **The revision rule**: the set of the sentences that are true if `h` is the extension of the
truth predicate. -/
def revise (h : Set M.Dom) : Set M.Dom := {d | ∃ A, M.code A = d ∧ M.True h A}

/-- All T-biconditionals `T ‘A’ ↔ A` are true, if `h` is the extension of the truth predicate. -/
def Tarskian (h : Set M.Dom) : Prop := ∀ A, M.True h (.iff (.tr (.quote A)) A)

/-- Each formula `φ(x)` has a name `c` that denotes the sentence `φ(c)`. -/
def SelfReferential : Prop := ∀ φ : Formula S 1, ∃ c, M.name c = M.code (φ.inst (.name c))

/-- The formula `φ(x)` defines truth for the sentences in `𝒮`, if `h` is the extension of the truth
predicate. -/
def Defines (h : Set M.Dom) (φ : Formula S 1) (𝒮 : Set (Sentence S)) : Prop :=
  ∀ A ∈ 𝒮, φ.Holds M h ![M.code A] ↔ M.True h A

variable {M}

@[simp]
theorem true_neg {A : Sentence S} : M.True h A.neg ↔ ¬ M.True h A := Iff.rfl

@[simp]
theorem true_tr {t : Term S 0} : M.True h (.tr t) ↔ M.den t ∈ h := Iff.rfl

/-- The sentence `φ(t)` is true iff `φ` is true of what `t` denotes. -/
theorem true_inst (φ : Formula S 1) (t : Term S 0) :
    M.True h (φ.inst t) ↔ φ.Holds M h ![M.den t] := by
  rw [True, Formula.inst, holds_subst]
  congr! 1
  funext i
  obtain rfl := Subsingleton.elim i 0
  rfl

/-- A sentence is in the revised set iff it is true under the old one. -/
@[simp]
theorem code_mem_revise {A : Sentence S} : M.code A ∈ M.revise h ↔ M.True h A :=
  ⟨fun ⟨_, hB, h⟩ => M.code_injective hB ▸ h, fun h => ⟨A, rfl, h⟩⟩

/-- All T-biconditionals are true iff each sentence is in the extension exactly if it is true. -/
theorem tarskian_iff : M.Tarskian h ↔ ∀ A, M.code A ∈ h ↔ M.True h A := by
  simp only [Tarskian, True, holds_iff, Formula.Holds, Term.eval]

/-- The fixed points of the revision rule are the extensions that contain only sentences and make
all T-biconditionals true. -/
theorem revise_eq_iff : M.revise h = h ↔ M.Tarskian h ∧ h ⊆ Set.range M.code := by
  rw [tarskian_iff]
  constructor
  · intro hh
    refine ⟨fun A => ?_, fun d hd => ?_⟩
    · nth_rw 1 [← hh]
      exact code_mem_revise
    · rw [← hh] at hd
      exact ⟨hd.choose, hd.choose_spec.1⟩
  · rintro ⟨h₁, h₂⟩
    ext d
    constructor
    · rintro ⟨A, rfl, hA⟩
      exact (h₁ A).mpr hA
    · intro hd
      obtain ⟨A, rfl⟩ := h₂ hd
      exact code_mem_revise.mpr ((h₁ A).mp hd)

/-! ### Undefinability -/

/-- **Tarski's theorem, for one name.** If the name `c` denotes the sentence `¬ φ(c)`, then `φ` does
not define truth for any set of sentences that contains this sentence. -/
theorem not_defines {φ : Formula S 1} {c : S.Name} (hc : M.name c = M.code (φ.neg.inst (.name c)))
    {𝒮 : Set (Sentence S)} (h𝒮 : φ.neg.inst (.name c) ∈ 𝒮) : ¬ M.Defines h φ 𝒮 := by
  intro hφ
  have h₁ := hφ _ h𝒮
  rw [true_inst, show M.den (.name c) = M.name c from rfl, hc] at h₁
  exact iff_not_self h₁

/-- **Tarski's undefinability theorem.** In a self-referential model no formula of the language
defines truth for all sentences of the language, whatever the extension of `T` is. -/
theorem tarski_undefinability (hM : M.SelfReferential) (h : Set M.Dom) :
    ¬ ∃ φ, M.Defines h φ Set.univ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨c, hc⟩ := hM φ.neg
  exact not_defines hc (Set.mem_univ _) hφ

/-- The name `c` denotes the Liar sentence `¬ T c`. -/
def IsLiar (M : GroundModel S) (c : S.Name) : Prop := M.name c = M.code (.neg (.tr (.name c)))

/-- The name `c` denotes the truth-teller `T c`. -/
def IsTruthTeller (M : GroundModel S) (c : S.Name) : Prop := M.name c = M.code (.tr (.name c))

/-- A self-referential model has a name for a Liar sentence. -/
theorem SelfReferential.exists_isLiar (hM : M.SelfReferential) : ∃ c, M.IsLiar c :=
  hM (.neg (.tr (.var 0)))

/-- A self-referential model has a name for a truth-teller. -/
theorem SelfReferential.exists_isTruthTeller (hM : M.SelfReferential) : ∃ c, M.IsTruthTeller c :=
  hM (.tr (.var 0))

/-- **The Liar.** If a name denotes the sentence that says that what it denotes is not true, then no
extension of the truth predicate makes all T-biconditionals true. -/
theorem not_tarskian_of_liar {c : S.Name} (hc : M.IsLiar c) (h : Set M.Dom) : ¬ M.Tarskian h := by
  intro hT
  have h₁ := tarskian_iff.mp hT (.neg (.tr (.name c)))
  rw [true_neg, true_tr, show M.den (.name c) = M.name c from rfl, hc] at h₁
  exact iff_not_self h₁

end GroundModel

/-! ### Self-referential models exist -/

section Countable

variable [Encodable S.Name] [Encodable S.Rel]

mutual

/-- A numbering of terms. -/
def Term.number : {n : ℕ} → Term S n → ℕ
  | _, .var i => Nat.pair 0 i
  | _, .name c => Nat.pair 1 (Encodable.encode c)
  | _, .quote A => Nat.pair 2 A.number

/-- A numbering of formulas. -/
def Formula.number : {n : ℕ} → Formula S n → ℕ
  | _, .rel r t => Nat.pair 0 (Nat.pair (Encodable.encode r)
      (Encodable.encode (List.ofFn fun i => (t i).number)))
  | _, .eq s t => Nat.pair 1 (Nat.pair s.number t.number)
  | _, .tr t => Nat.pair 2 t.number
  | _, .neg φ => Nat.pair 3 φ.number
  | _, .and φ ψ => Nat.pair 4 (Nat.pair φ.number ψ.number)
  | _, .all φ => Nat.pair 5 φ.number

end

mutual

theorem Term.number_injective : ∀ {n : ℕ} (s t : Term S n), s.number = t.number → s = t
  | _, .var i, t, h => by
    cases t <;> simp_all [Term.number, Nat.pair_eq_pair, Fin.ext_iff]
  | _, .name c, t, h => by
    cases t <;> simp_all [Term.number, Nat.pair_eq_pair]
  | _, .quote A, t, h => by
    cases t with
    | quote B =>
      simp only [Term.number, Nat.pair_eq_pair, true_and] at h
      rw [Formula.number_injective A B h]
    | _ => simp [Term.number, Nat.pair_eq_pair] at h

/-- Different formulas have different numbers. -/
theorem Formula.number_injective : ∀ {n : ℕ} (φ ψ : Formula S n), φ.number = ψ.number → φ = ψ
  | _, .rel r t, ψ, h => by
    cases ψ with
    | rel r' t' =>
      simp only [Formula.number, Nat.pair_eq_pair, true_and, Encodable.encode_inj] at h
      obtain ⟨rfl, h⟩ := h
      have h := List.ofFn_injective h
      exact congrArg _ (funext fun i => Term.number_injective (t i) (t' i) (congrFun h i))
    | _ => simp [Formula.number, Nat.pair_eq_pair] at h
  | _, .eq s t, ψ, h => by
    cases ψ with
    | eq s' t' =>
      simp only [Formula.number, Nat.pair_eq_pair, true_and] at h
      rw [Term.number_injective s s' h.1, Term.number_injective t t' h.2]
    | _ => simp [Formula.number, Nat.pair_eq_pair] at h
  | _, .tr t, ψ, h => by
    cases ψ with
    | tr t' =>
      simp only [Formula.number, Nat.pair_eq_pair, true_and] at h
      rw [Term.number_injective t t' h]
    | _ => simp [Formula.number, Nat.pair_eq_pair] at h
  | _, .neg φ, ψ, h => by
    cases ψ with
    | neg φ' =>
      simp only [Formula.number, Nat.pair_eq_pair, true_and] at h
      rw [Formula.number_injective φ φ' h]
    | _ => simp [Formula.number, Nat.pair_eq_pair] at h
  | _, .and φ χ, ψ, h => by
    cases ψ with
    | and φ' χ' =>
      simp only [Formula.number, Nat.pair_eq_pair, true_and] at h
      rw [Formula.number_injective φ φ' h.1, Formula.number_injective χ χ' h.2]
    | _ => simp [Formula.number, Nat.pair_eq_pair] at h
  | _, .all φ, ψ, h => by
    cases ψ with
    | all φ' =>
      simp only [Formula.number, Nat.pair_eq_pair, true_and] at h
      rw [Formula.number_injective φ φ' h]
    | _ => simp [Formula.number, Nat.pair_eq_pair] at h

end

end Countable

/-- A countable signature has countably many formulas. -/
instance [Countable S.Name] [Countable S.Rel] : Countable (Formula S n) := by
  have := Encodable.ofCountable S.Name
  have := Encodable.ofCountable S.Rel
  exact ⟨⟨Formula.number, Formula.number_injective⟩⟩

/-- **Self-referential models exist.** If the signature is countable and has infinitely many names,
one can give the names to the formulas `φ(x)` in such a way that the name `c` of `φ` denotes `φ(c)`.
The relation symbols can be interpreted at will. -/
theorem exists_selfReferential (S : Signature) [Countable S.Name] [Infinite S.Name]
    [Countable S.Rel] (R : (r : S.Rel) → (Fin (S.arity r) → Sentence S) → Prop) :
    ∃ name : S.Name → Sentence S,
      GroundModel.SelfReferential ⟨Sentence S, id, Function.injective_id, name, R⟩ := by
  obtain ⟨f⟩ : Nonempty (S.Name ≃ ℕ) := nonempty_equiv_of_countable
  have : Nonempty (Formula S 1) := ⟨.tr (.var 0)⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (Formula S 1)
  refine ⟨fun c => (g (f c)).inst (.name c), fun φ => ?_⟩
  obtain ⟨k, hk⟩ := hg φ
  exact ⟨f.symm k, by simp [hk]⟩

end TheoriesOfTruth
