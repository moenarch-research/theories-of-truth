/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import TheoriesOfTruth.Kripke
public import Mathlib.Order.WellFounded
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Yablo's paradox

There are infinitely many sentences `Y₀, Y₁, Y₂, …`, and each says that all later ones are not true.
No sentence refers to itself, not even through others, but there is no way to give them truth
values.

We first look at the pattern alone. A relation `R` tells which sentences a sentence talks about, and
sentence `x` says that all `y` with `R x y` are not true. The Liar is the case of a loop, and
Yablo's paradox is the order of the natural numbers. Then the sentences are written down in a
language with a truth predicate.

## Main statements

* `not_solves_of_trans`: **Yablo's paradox** for each transitive relation without end points.
* `yablo_finite`: each finite part of Yablo's paradox has a solution. So the paradox has no finite
  core.
* `existsUnique_solves`: if all chains of reference end, there is exactly one solution.
* `exists_solves_of_finite_rows`: if each sentence talks about finitely many later ones, there is a
  solution.
* `paradoxical_yablo`: in Kripke's theory all sentences of Yablo's sequence are paradoxical.
* `not_tarskian_yablo`: no extension of the truth predicate satisfies their T-biconditionals.

## References

* S. Yablo, *Truth and reflection*, Journal of Philosophical Logic 14, 1985
* S. Yablo, *Paradox without self-reference*, Analysis 53, 1993
* T. Bolander, *Self-Reference and Paradox*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace TheoriesOfTruth

/-! ### The pattern of reference -/

section Pattern

variable {α : Type*} (R : α → α → Prop) (v : α → Prop)

/-- The values `v` fit what the sentence `x` says: all sentences `y` with `R x y` are not true. -/
def FitsAt (x : α) : Prop := v x ↔ ∀ y, R x y → ¬ v y

/-- The values `v` fit what all the sentences say. -/
def Solves : Prop := ∀ x, FitsAt R v x

variable {R v}

/-- **Yablo's paradox.** If the relation is transitive, and each sentence talks about some sentence,
then there are no fitting truth values. -/
theorem not_solves_of_trans [Nonempty α] (htrans : ∀ x y z, R x y → R y z → R x z)
    (hserial : ∀ x, ∃ y, R x y) : ¬ Solves R v := by
  intro h
  -- a true sentence would talk about a true one
  have hfalse (x : α) : ¬ v x := by
    intro hx
    obtain ⟨y, hy⟩ := hserial x
    have hx' := (h x).mp hx
    exact hx' y hy ((h y).mpr fun z hz => hx' z (htrans x y z hy hz))
  obtain ⟨x⟩ := ‹Nonempty α›
  exact hfalse x ((h x).mpr fun y _ => hfalse y)

/-- Yablo's paradox for the natural numbers: the sentence `n` says that all sentences `k > n` are
not true. -/
theorem yablo (v : ℕ → Prop) : ¬ ∀ n, v n ↔ ∀ k, n < k → ¬ v k :=
  not_solves_of_trans (R := fun n k => n < k) (fun _ _ _ => lt_trans)
    fun n => ⟨n + 1, n.lt_succ_self⟩

/-- **Each finite part of Yablo's paradox can be satisfied**: for finitely many of the sentences
there are truth values, for all sentences, that fit what these sentences say. -/
theorem yablo_finite (s : Finset ℕ) : ∃ v : ℕ → Prop, ∀ n ∈ s, v n ↔ ∀ k, n < k → ¬ v k := by
  refine ⟨fun k => k = s.sup id + 1, fun n hn => ?_⟩
  have h : n < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  exact iff_of_false h.ne fun h' => h' _ h rfl

/-- **A sentence that talks about itself only is a Liar**: there is no fitting value. -/
theorem not_solves_of_loop {x : α} (h : ∀ y, R x y ↔ y = x) : ¬ Solves R v := by
  intro hv
  have := hv x
  simp only [FitsAt, h, forall_eq] at this
  exact iff_not_self this

/-- **If all chains of reference end, there is exactly one solution.** -/
theorem existsUnique_solves (h : WellFounded fun y x => R x y) : ∃! v, Solves R v := by
  refine ⟨h.fix fun x v => ∀ y (hy : R x y), ¬ v y hy, fun x => ?_, fun w hw => funext fun x => ?_⟩
  · unfold FitsAt
    nth_rw 1 [h.fix_eq]
  · induction x using h.induction with
    | _ x ih =>
      rw [h.fix_eq, eq_iff_iff.mpr (hw x)]
      exact propext (forall₂_congr fun y hy => by rw [ih y hy])

/-- Compactness: if each sentence talks about finitely many others, and the truth values can be
chosen for each finite set of sentences, then they can be chosen for all together. -/
theorem exists_solves_of_finite (hrow : ∀ x, {y | R x y}.Finite)
    (h : ∀ s : Finset α, ∃ v, ∀ x ∈ s, FitsAt R v x) : ∃ v, Solves R v := by
  classical
  let C (x : α) : Set (α → Bool) := {v | FitsAt R (fun y => v y = true) x}
  have hC (x : α) : IsClosed (C x) := by
    have h₁ : C x = ({v | v x = true} ∩ ⋂ y ∈ {y | R x y}, {v | v y = false}) ∪
        ({v | v x = false} ∩ ⋃ y ∈ {y | R x y}, {v | v y = true}) := by
      ext v
      cases hv : v x <;> simp [C, FitsAt, hv]
    have h₂ (y : α) (b : Bool) : IsClosed {v : α → Bool | v y = b} :=
      isClosed_eq (continuous_apply y) continuous_const
    rw [h₁]
    exact ((h₂ _ _).inter (isClosed_biInter fun y _ => h₂ y _)).union
      ((h₂ _ _).inter ((hrow x).isClosed_biUnion fun y _ => h₂ y _))
  have h₃ : (⋂ x, C x).Nonempty := by
    refine CompactSpace.iInter_nonempty hC fun s => ?_
    obtain ⟨v, hv⟩ := h s
    exact ⟨fun x => decide (v x), by simpa [C] using hv⟩
  obtain ⟨v, hv⟩ := h₃
  exact ⟨_, fun x => Set.mem_iInter.mp hv x⟩

/-- **Without infinitary sentences there is no paradox of Yablo's kind.** If each sentence talks
about finitely many later ones, there are fitting truth values. -/
theorem exists_solves_of_finite_rows {R : ℕ → ℕ → Prop} (hrow : ∀ n, {k | R n k}.Finite)
    (hlater : ∀ n k, R n k → n < k) : ∃ v, Solves R v := by
  refine exists_solves_of_finite hrow fun s => ?_
  -- cut the relation off after the last sentence in `s`
  let N := s.sup id
  have hwf : WellFounded fun k n => R n k ∧ n ≤ N := by
    refine Subrelation.wf (r := InvImage (· < ·) fun k => N + 1 - k) ?_
      (InvImage.wf _ wellFounded_lt)
    intro k n h
    have := hlater n k h.1
    change N + 1 - k < N + 1 - n
    lia
  obtain ⟨v, hv, -⟩ := existsUnique_solves hwf
  refine ⟨v, fun n hn => (hv n).trans ?_⟩
  simp [show n ≤ N from Finset.le_sup (f := id) hn]

end Pattern

/-! ### Yablo's sentences in a language with a truth predicate -/

/-- A language with infinitely many predicates `G₀, G₁, …` and no names except the quotation
names. -/
def yabloSignature : Signature where
  Name := Empty
  Rel := ℕ
  arity _ := 1

/-- The sentence `Yₙ`: for all `x`, if `Gₙ x`, then `x` is not true. -/
def yabloSentence (n : ℕ) : Sentence yabloSignature :=
  .all (.imp (.rel n fun _ => .var 0) (.neg (.tr (.var 0))))

/-- The predicate `Gₙ` is true of the sentences `Yₖ` with `k > n`, and of nothing else. -/
def yabloModel : GroundModel yabloSignature where
  Dom := Sentence yabloSignature
  code := id
  code_injective := Function.injective_id
  name := Empty.elim
  rel n d := ∃ k : ℕ, (show ℕ from n) < k ∧ d (0 : Fin 1) = yabloSentence k

/-- The sentence `Yₙ` says that the sentences `Yₖ` with `k > n` are not true. -/
theorem true_yabloSentence (h : Set yabloModel.Dom) (n : ℕ) :
    yabloModel.True h (yabloSentence n) ↔ ∀ k, n < k → yabloSentence k ∉ h := by
  have h₁ : yabloModel.True h (yabloSentence n) ↔
      ∀ d : Sentence yabloSignature, (∃ k, n < k ∧ d = yabloSentence k) → d ∉ h :=
    forall_congr' fun d => holds_imp (M := yabloModel) (h := h) (e := Fin.cons d ![])
  rw [h₁]
  exact ⟨fun h' k hk => h' _ ⟨k, hk, rfl⟩, fun h' d ⟨k, hk, hd⟩ => hd ▸ h' k hk⟩

/-- **No extension of the truth predicate satisfies the T-biconditionals of Yablo's sentences.** -/
theorem not_tarskian_yablo (h : Set yabloModel.Dom) : ¬ yabloModel.Tarskian h := fun hT =>
  yablo (fun n => yabloSentence n ∈ h) fun n =>
    (GroundModel.tarskian_iff.mp hT (yabloSentence n)).trans (true_yabloSentence h n)

/-- **Yablo's sentences are paradoxical** in Kripke's theory: they have no value at any fixed point
of any scheme. -/
theorem paradoxical_yablo (V : Scheme yabloModel) (n : ℕ) : V.Paradoxical (yabloSentence n) := by
  intro X hX
  have hmem {n : ℕ} {b : Bool} : V.val X (yabloSentence n) b ↔ yabloSentence n ∈ side X b := by
    nth_rw 2 [← hX.2]
    exact Scheme.code_mem_jump.symm
  -- if one of the sentences were true, all later ones would be false, but the next would be true
  have htrue (n : ℕ) : ¬ V.val X (yabloSentence n) true := by
    intro h
    have h₁ (k : ℕ) (hk : n < k) : yabloSentence k ∈ X.2 := by
      have := (V.super_of_val h X.2ᶜ (Set.subset_compl_iff_disjoint_right.mpr hX.1)
        disjoint_compl_left).mpr rfl
      exact not_not.mp ((true_yabloSentence _ n).mp this k hk)
    have h₂ := V.super_of_val (hmem (b := false).mpr (h₁ (n + 1) n.lt_succ_self)) X.1 subset_rfl
      hX.1
    refine Bool.false_ne_true (h₂.mp ((true_yabloSentence _ _).mpr fun k hk h₃ => ?_))
    exact hX.1.false_of_mem h₃ (h₁ k (n.lt_succ_self.trans hk))
  rintro (_ | _) h
  · refine Bool.false_ne_true ((V.super_of_val h X.1 subset_rfl hX.1).mp
      ((true_yabloSentence _ n).mpr fun k _ hk => htrue k (hmem.mpr hk)))
  · exact htrue n h

end TheoriesOfTruth
