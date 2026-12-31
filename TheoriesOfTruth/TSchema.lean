/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import TheoriesOfTruth.Language
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range

/-!
# A classical language with its own truth predicate

Tarski's theorem needs self-reference. A language can have quotation names for all its sentences, a
truth predicate for all of them, and classical logic, and still all T-biconditionals can be true.
This is so if the only names are the quotation names and there are no relation symbols except
equality. Gupta (1982) proved results of this kind. The proof here is for this simple case.

The idea: whether a sentence is true depends only on the truth values of the sentences that are
quoted in it, as long as there are infinitely many truths and infinitely many untruths. Quotation is
well-founded, so the truth values can be defined by recursion.

## Main statements

* `holds_congr_of_quotes`: truth depends only on the quoted sentences.
* `exists_tarskian`: there is an extension of the truth predicate that contains only sentences and
  makes all T-biconditionals true.

## References

* A. Gupta, *Truth and paradox*, Journal of Philosophical Logic 11, 1982
* P. Kremer and E. Rivello, *The Revision Theory of Truth*, Stanford Encyclopedia of Philosophy,
  section 2.3
-/

@[expose] public section

namespace TheoriesOfTruth

variable {S : Signature} {n : ℕ}

/-! ### Quoted sentences -/

/-- The sentence that is quoted in a term. -/
def Term.quotes : Term S n → Set (Sentence S)
  | .var _ => ∅
  | .name _ => ∅
  | .quote A => {A}

/-- The sentences that are quoted in a formula. Quotations inside quotations do not count. -/
def Formula.quotes : {n : ℕ} → Formula S n → Set (Sentence S)
  | _, .rel _ t => ⋃ i, (t i).quotes
  | _, .eq s t => s.quotes ∪ t.quotes
  | _, .tr t => t.quotes
  | _, .neg φ => φ.quotes
  | _, .and φ ψ => φ.quotes ∪ ψ.quotes
  | _, .all φ => φ.quotes

theorem Term.finite_quotes (t : Term S n) : t.quotes.Finite := by
  cases t <;> simp [Term.quotes]

/-- A formula quotes finitely many sentences. -/
theorem Formula.finite_quotes (φ : Formula S n) : φ.quotes.Finite := by
  induction φ with
  | rel r t => exact Set.finite_iUnion fun i => (t i).finite_quotes
  | eq s t => exact s.finite_quotes.union t.finite_quotes
  | tr t => exact t.finite_quotes
  | neg φ ih => exact ih
  | and φ ψ ih₁ ih₂ => exact ih₁.union ih₂
  | all φ ih => exact ih

mutual

/-- How deep quotations are nested in a term. -/
def Term.depth : {n : ℕ} → Term S n → ℕ
  | _, .var _ => 0
  | _, .name _ => 0
  | _, .quote A => A.depth + 1

/-- How deep quotations are nested in a formula. -/
def Formula.depth : {n : ℕ} → Formula S n → ℕ
  | _, .rel _ t => Finset.univ.sup fun i => (t i).depth
  | _, .eq s t => max s.depth t.depth
  | _, .tr t => t.depth
  | _, .neg φ => φ.depth
  | _, .and φ ψ => max φ.depth ψ.depth
  | _, .all φ => φ.depth

end

theorem Term.depth_lt {t : Term S n} {A : Sentence S} (h : A ∈ t.quotes) : A.depth < t.depth := by
  cases t with
  | var i => exact h.elim
  | name c => exact h.elim
  | quote B => rw [Set.mem_singleton_iff.mp h, Term.depth]; exact Nat.lt_succ_self _

/-- A quoted sentence has a smaller depth than the formula it is quoted in. -/
theorem Formula.depth_lt {φ : Formula S n} {A : Sentence S} (h : A ∈ φ.quotes) :
    A.depth < φ.depth := by
  induction φ with
  | rel r t =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact (Term.depth_lt hi).trans_le (Finset.le_sup (f := fun i => (t i).depth)
      (Finset.mem_univ i))
  | eq s t => exact lt_max_iff.mpr (h.imp Term.depth_lt Term.depth_lt)
  | tr t => exact Term.depth_lt h
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact lt_max_iff.mpr (h.imp ih₁ ih₂)
  | all φ ih => exact ih h

/-! ### Truth depends only on the quoted sentences -/

section Matching

variable {D : Type} {h h' Q : Set D} {e e' : Fin n → D}

/-- The values `e` and `e'` cannot be told apart by equality, by the elements of `Q`, and by the
sets `h` and `h'`. -/
structure Matching (h h' Q : Set D) (e e' : Fin n → D) : Prop where
  /-- `e i` is in `h` iff `e' i` is in `h'`. -/
  mem (i : Fin n) : e i ∈ h ↔ e' i ∈ h'
  /-- The same values are equal. -/
  eq (i j : Fin n) : e i = e j ↔ e' i = e' j
  /-- The same values are equal to a given element of `Q`. -/
  eq_const (i : Fin n) {q : D} (hq : q ∈ Q) : e i = q ↔ e' i = q

theorem Matching.symm (H : Matching h h' Q e e') : Matching h' h Q e' e :=
  ⟨fun i => (H.mem i).symm, fun i j => (H.eq i j).symm, fun i _ hq => (H.eq_const i hq).symm⟩

/-- A matching can be extended by a partner for each new value. -/
theorem Matching.extend (H : Matching h h' Q e e') (hQ : Q.Finite)
    (hQh : ∀ q ∈ Q, q ∈ h ↔ q ∈ h') (h₁ : h'.Infinite) (h₂ : h'ᶜ.Infinite) (d : D) :
    ∃ d', Matching h h' Q (Fin.cons d e : Fin (n + 1) → D) (Fin.cons d' e') := by
  obtain ⟨d', hmem, heq, hconst⟩ : ∃ d', (d ∈ h ↔ d' ∈ h') ∧ (∀ j, d = e j ↔ d' = e' j) ∧
      ∀ q ∈ Q, d = q ↔ d' = q := by
    by_cases hd : ∃ i, e i = d
    · obtain ⟨i, rfl⟩ := hd
      exact ⟨e' i, H.mem i, H.eq i, fun q hq => H.eq_const i hq⟩
    by_cases hdQ : d ∈ Q
    · exact ⟨d, hQh d hdQ, fun j => by rw [eq_comm, H.eq_const j hdQ, eq_comm], fun q _ => Iff.rfl⟩
    · -- a new value gets a new partner on the same side
      have hfin : (Q ∪ Set.range e').Finite := hQ.union (Set.finite_range e')
      obtain ⟨d', h₃, h₄⟩ : ∃ d', (d ∈ h ↔ d' ∈ h') ∧ d' ∉ Q ∪ Set.range e' := by
        by_cases hh : d ∈ h
        · obtain ⟨d', h₃, h₄⟩ := (h₁.sdiff hfin).nonempty
          exact ⟨d', iff_of_true hh h₃, h₄⟩
        · obtain ⟨d', h₃, h₄⟩ := (h₂.sdiff hfin).nonempty
          exact ⟨d', iff_of_false hh h₃, h₄⟩
      refine ⟨d', h₃,
        fun j => iff_of_false (fun h => hd ⟨j, h.symm⟩) fun h => h₄ (.inr ⟨j, h.symm⟩),
        fun q hq => iff_of_false (fun h => hdQ (h ▸ hq)) fun h => h₄ (.inl (h ▸ hq))⟩
  refine ⟨d', fun i => ?_, fun i j => ?_, fun i q hq => ?_⟩
  · refine Fin.cases hmem (fun i => ?_) i
    simpa using H.mem i
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using heq j
    · simpa [eq_comm] using heq i
    · simpa using H.eq i j
  · refine Fin.cases (hconst q hq) (fun i => ?_) i
    simpa using H.eq_const i hq

end Matching

section NoNames

variable [IsEmpty S.Name] [IsEmpty S.Rel] {M : GroundModel S}

/-- Two infinite sets with infinite complements that agree on the sentences quoted in a formula give
the formula the same truth value. -/
theorem holds_congr_of_quotes {h h' Q : Set M.Dom} (hQ : Q.Finite) (hQh : ∀ q ∈ Q, q ∈ h ↔ q ∈ h')
    (h₁ : h.Infinite) (h₂ : hᶜ.Infinite) (h₃ : h'.Infinite) (h₄ : h'ᶜ.Infinite) (φ : Formula S n)
    (hφ : M.code '' φ.quotes ⊆ Q) (e e' : Fin n → M.Dom) (H : Matching h h' Q e e') :
    φ.Holds M h e ↔ φ.Holds M h' e' := by
  induction φ with
  | rel r t => exact (IsEmpty.false r).elim
  | eq s t =>
    rw [Formula.quotes, Set.image_union, Set.union_subset_iff] at hφ
    cases s with
    | name c => exact isEmptyElim c
    | var i => cases t with
      | name c => exact isEmptyElim c
      | var j => exact H.eq i j
      | quote B => exact H.eq_const i (hφ.2 ⟨B, rfl, rfl⟩)
    | quote A => cases t with
      | name c => exact isEmptyElim c
      | var j => exact eq_comm.trans ((H.eq_const j (hφ.1 ⟨A, rfl, rfl⟩)).trans eq_comm)
      | quote B => rfl
  | tr t => cases t with
    | name c => exact isEmptyElim c
    | var i => exact H.mem i
    | quote A => exact hQh _ (hφ ⟨A, rfl, rfl⟩)
  | neg φ ih => exact not_congr (ih hφ e e' H)
  | and φ ψ ih₁ ih₂ =>
    rw [Formula.quotes, Set.image_union, Set.union_subset_iff] at hφ
    exact and_congr (ih₁ hφ.1 e e' H) (ih₂ hφ.2 e e' H)
  | all φ ih =>
    constructor
    · intro hh d'
      obtain ⟨d, hd⟩ := H.symm.extend hQ (fun q hq => (hQh q hq).symm) h₁ h₂ d'
      exact (ih hφ _ _ hd.symm).mp (hh d)
    · intro hh d
      obtain ⟨d', hd⟩ := H.extend hQ hQh h₃ h₄ d
      exact (ih hφ _ _ hd).mpr (hh d')

/-! ### The truth values -/

/-- A sequence of different sentences. -/
def manySentences : ℕ → Sentence S
  | 0 => .all (.eq (.var 0) (.var 0))
  | k + 1 => .neg (manySentences k)

omit [IsEmpty S.Name] [IsEmpty S.Rel] in
theorem manySentences_injective : Function.Injective (manySentences (S := S)) := by
  intro k
  induction k with
  | zero => intro l h; cases l with
    | zero => rfl
    | succ l => simp [manySentences] at h
  | succ k ih => intro l h; cases l with
    | zero => simp [manySentences] at h
    | succ l => rw [ih (Formula.neg.inj h)]

/-- Infinitely many sentences that are true whatever the truth predicate is: `‘A’ = ‘A’`. -/
def trivialTruth (k : ℕ) : Sentence S := .eq (.quote (manySentences k)) (.quote (manySentences k))

omit [IsEmpty S.Name] [IsEmpty S.Rel] in
theorem trivialTruth_injective : Function.Injective (trivialTruth (S := S)) := fun _ _ h =>
  manySentences_injective (Term.quote.inj (Formula.eq.inj h).1)

/-- A set of sentences, except that the values of the sentences quoted in `A` are given by `v`. -/
def withValues (M : GroundModel S) (A : Sentence S) (v : ∀ B ∈ A.quotes, Prop) : Set M.Dom :=
  {d | ∃ B, M.code B = d ∧ ((∃ hB : B ∈ A.quotes, v B hB) ∨
    (B ∉ A.quotes ∧ B ∈ Set.range (trivialTruth (S := S))))}

/-- The truth values of the sentences, by recursion on quotation. -/
def quoteTruth (M : GroundModel S) (A : Sentence S) : Prop :=
  M.True (withValues M A fun B _ => quoteTruth M B) A
termination_by A.depth
decreasing_by exact Formula.depth_lt ‹_›

variable (M)

/-- **A classical language can contain its own truth predicate.** If the quotation names are the
only names and equality is the only relation, there is an extension of the truth predicate that
contains only sentences and makes all T-biconditionals true. -/
theorem exists_tarskian : ∃ h, M.Tarskian h ∧ h ⊆ Set.range M.code := by
  let h : Set M.Dom := M.code '' {A | quoteTruth M A}
  have hcode (A : Sentence S) : M.code A ∈ h ↔ quoteTruth M A := M.code_injective.mem_set_image
  have hinj : Function.Injective fun k => M.code (trivialTruth k) :=
    M.code_injective.comp trivialTruth_injective
  have hinj' : Function.Injective fun k => M.code (.neg (trivialTruth k)) :=
    M.code_injective.comp fun _ _ h => trivialTruth_injective (Formula.neg.inj h)
  have h₁ : h.Infinite := (Set.infinite_range_of_injective hinj).mono <| by
    rintro _ ⟨k, rfl⟩
    rw [hcode, quoteTruth]
    rfl
  have h₂ : hᶜ.Infinite := (Set.infinite_range_of_injective hinj').mono <| by
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_compl_iff, hcode, quoteTruth]
    exact fun h => h rfl
  refine ⟨h, GroundModel.tarskian_iff.mpr fun A => ?_, Set.image_subset_range _ _⟩
  set g := withValues M A fun B _ => quoteTruth M B with hg
  have hgcode (B : Sentence S) : M.code B ∈ g ↔ (B ∈ A.quotes ∧ quoteTruth M B) ∨
      (B ∉ A.quotes ∧ B ∈ Set.range (trivialTruth (S := S))) := by
    constructor
    · rintro ⟨B', hB', h⟩
      obtain rfl := M.code_injective hB'
      exact h.imp_left fun ⟨hB, h⟩ => ⟨hB, h⟩
    · exact fun h => ⟨B, rfl, h.imp_left fun ⟨hB, h⟩ => ⟨hB, h⟩⟩
  have hfin : (M.code '' A.quotes).Finite := A.finite_quotes.image _
  have h₃ : g.Infinite := ((Set.infinite_range_of_injective hinj).sdiff hfin).mono <| by
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact (hgcode _).mpr (.inr ⟨fun h => hk ⟨_, h, rfl⟩, k, rfl⟩)
  have h₄ : gᶜ.Infinite := ((Set.infinite_range_of_injective hinj').sdiff hfin).mono <| by
    rintro _ ⟨⟨k, rfl⟩, hk⟩ h
    rcases (hgcode _).mp h with h | ⟨-, l, hl⟩
    · exact hk ⟨_, h.1, rfl⟩
    · simp [trivialTruth] at hl
  rw [hcode, quoteTruth, ← hg]
  refine holds_congr_of_quotes hfin ?_ h₃ h₄ h₁ h₂ A subset_rfl _ _
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [hgcode, hcode]
  simp [hB]

end NoNames

end TheoriesOfTruth
