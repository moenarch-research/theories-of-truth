/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import TheoriesOfTruth.Kripke

/-!
# The revision theory of truth

Start with any hypothesis about the extension of the truth predicate, and revise it again and again:
the new extension is the set of the sentences that are true under the old one. At a limit stage each
sentence that has settled on a value keeps it, and the others may get any value. A sentence is
categorical if it settles on the same value in all such sequences, whatever the initial hypothesis
is.

The definitions are those of Gupta and Belnap, in the version of the entry in the Stanford
Encyclopedia. Sequences are indexed by all ordinals of the lowest universe.

## Main definitions

* `IsRevision M s`: `s` is a revision sequence.
* `Settles s d b`: the value of `d` is `b` from some stage on. `NearlySettles`: the same, except for
  finitely many steps after each limit.
* `Categorical M A b`: `A` settles on `b` in each revision sequence. `NearlyCategorical` is the
  version for near stability.

## Main statements

* `exists_isRevision`: each hypothesis is the start of a revision sequence.
* `IsRevision.finite_stage`: the first `ω` stages are the iterates of the revision rule.
* `liar_unstable`: the Liar does not settle in any revision sequence, not even nearly.
* `truthTeller_const`: the truth-teller keeps its initial value for ever. So it settles in every
  sequence but is not categorical.
* `IsRevision.le_of_preserved`: what the revision rule preserves holds at all later stages.
* `categorical_of_grounded`: what is grounded in Kripke's sense, for any scheme, is categorical with
  the same value.
* `nearlyCategorical_neg`: `T ‘¬A’ ↔ ¬ T ‘A’` is nearly stably true in each revision sequence.
* `not_categorical_neg`: it is not stably true in each, if there is a name for the Liar.

## References

* A. Gupta, *Truth and paradox*, Journal of Philosophical Logic 11, 1982
* H. G. Herzberger, *Notes on naive semantics*, Journal of Philosophical Logic 11, 1982
* A. Gupta and N. Belnap, *The Revision Theory of Truth*, 1993
* P. Kremer and E. Rivello, *The Revision Theory of Truth*, Stanford Encyclopedia of Philosophy
-/

@[expose] public section

namespace TheoriesOfTruth

open Order

variable {S : Signature} {D : Type}

/-! ### Stability -/

/-- The value of `d` is `b` at all stages from `θ` on and before `η`. -/
def SettledBelow (s : Ordinal.{0} → Set D) (η : Ordinal.{0}) (d : D) (b : Bool) : Prop :=
  ∃ θ < η, ∀ ζ, θ ≤ ζ → ζ < η → (d ∈ s ζ ↔ b = true)

/-- The value of `d` in the sequence is stably `b`: it is `b` from some stage on. -/
def Settles (s : Ordinal.{0} → Set D) (d : D) (b : Bool) : Prop :=
  ∃ θ, ∀ ζ, θ ≤ ζ → (d ∈ s ζ ↔ b = true)

/-- The value of `d` in the sequence is nearly stably `b`: from some stage `θ` on, it is `b` except
for finitely many steps after each stage. -/
def NearlySettles (s : Ordinal.{0} → Set D) (d : D) (b : Bool) : Prop :=
  ∃ θ, ∀ ζ ≥ θ, ∃ n : ℕ, ∀ m ≥ n, (d ∈ s (ζ + (m : ℕ)) ↔ b = true)

/-- What settles also settles nearly. -/
theorem Settles.nearlySettles {s : Ordinal.{0} → Set D} {d : D} {b : Bool} (h : Settles s d b) :
    NearlySettles s d b :=
  let ⟨θ, h⟩ := h
  ⟨θ, fun _ hζ => ⟨0, fun _ _ => h _ (hζ.trans le_self_add)⟩⟩

/-- A sequence does not settle nearly on both values. -/
theorem NearlySettles.unique {s : Ordinal.{0} → Set D} {d : D} {b b' : Bool}
    (h : NearlySettles s d b) (h' : NearlySettles s d b') : b = b' := by
  obtain ⟨θ, h⟩ := h
  obtain ⟨θ', h'⟩ := h'
  obtain ⟨n, hn⟩ := h (max θ θ') (le_max_left _ _)
  obtain ⟨n', hn'⟩ := h' (max θ θ') (le_max_right _ _)
  have := (hn _ (le_max_left n n')).symm.trans (hn' _ (le_max_right n n'))
  exact Bool.eq_iff_iff.mpr this

/-! ### Revision sequences -/

variable (M : GroundModel S)

/-- A revision sequence for the ground model `M`. -/
structure IsRevision (s : Ordinal.{0} → Set M.Dom) : Prop where
  /-- Each stage is revised to the next one. -/
  succ (ζ : Ordinal.{0}) : s (ζ + 1) = M.revise (s ζ)
  /-- What has settled on a value below a limit has this value at the limit. -/
  limit {η : Ordinal.{0}} (hη : IsSuccLimit η) {d : M.Dom} {b : Bool} (h : SettledBelow s η d b) :
    d ∈ s η ↔ b = true

/-- The sentence `A` is stably `b` in every revision sequence. For `b = true` it is categorically
true, or valid by the theory `T*` of Gupta and Belnap. -/
def Categorical (A : Sentence S) (b : Bool) : Prop := ∀ s, IsRevision M s → Settles s (M.code A) b

/-- The sentence `A` is nearly stably `b` in every revision sequence. For `b = true` it is valid by
the theory `T#` of Gupta and Belnap. -/
def NearlyCategorical (A : Sentence S) (b : Bool) : Prop :=
  ∀ s, IsRevision M s → NearlySettles s (M.code A) b

/-- The revision sequence that starts with `h` and gives, at each limit, the value in `x` to
everything that has not settled. For `x = ∅` this is Herzberger's rule, and for `x = h` the first
rule of Gupta. -/
noncomputable def revisionSequence (h x : Set M.Dom) (α : Ordinal.{0}) : Set M.Dom :=
  Ordinal.limitRecOn α h (fun _ s => M.revise s) fun η _ s =>
    {d | (∃ θ, ∃ _ : θ < η, ∀ ζ, θ ≤ ζ → ∀ hζ : ζ < η, d ∈ s ζ hζ) ∨
      (d ∈ x ∧ ¬ ∃ θ, ∃ _ : θ < η, ∀ ζ, θ ≤ ζ → ∀ hζ : ζ < η, d ∉ s ζ hζ)}

variable {M}

/-- The sequence starts with `h`. -/
@[simp]
theorem revisionSequence_zero (h x : Set M.Dom) : revisionSequence M h x 0 = h :=
  Ordinal.limitRecOn_zero ..

/-- The next stage is the revision of the present one. -/
theorem revisionSequence_succ (h x : Set M.Dom) (α : Ordinal.{0}) :
    revisionSequence M h x (α + 1) = M.revise (revisionSequence M h x α) :=
  Ordinal.limitRecOn_add_one ..

/-- At a limit the sequence contains what has settled on "true", and what is in `x` and has not
settled on "false". -/
theorem mem_revisionSequence_limit (h x : Set M.Dom) {η : Ordinal.{0}} (hη : IsSuccLimit η)
    (d : M.Dom) : d ∈ revisionSequence M h x η ↔
      SettledBelow (revisionSequence M h x) η d true ∨
        (d ∈ x ∧ ¬ SettledBelow (revisionSequence M h x) η d false) := by
  unfold revisionSequence
  rw [Ordinal.limitRecOn_limit _ _ _ _ hη]
  simp only [SettledBelow, Set.mem_ofPred_eq, exists_prop, iff_true, Bool.false_eq_true, iff_false]

theorem not_settledBelow_both {s : Ordinal.{0} → Set D} {η : Ordinal.{0}} {d : D}
    (h : SettledBelow s η d true) (h' : SettledBelow s η d false) : False := by
  obtain ⟨θ, hθ, h⟩ := h
  obtain ⟨θ', hθ', h'⟩ := h'
  have := (h _ (le_max_left θ θ') (max_lt hθ hθ')).symm.trans
    (h' _ (le_max_right θ θ') (max_lt hθ hθ'))
  simp at this

/-- The sequence is a revision sequence. -/
theorem isRevision_revisionSequence (h x : Set M.Dom) :
    IsRevision M (revisionSequence M h x) where
  succ := revisionSequence_succ h x
  limit hη d b hb := by
    rw [mem_revisionSequence_limit h x hη]
    cases b with
    | true => simp [hb]
    | false => simpa [hb] using fun h' => not_settledBelow_both h' hb

variable (M) in
/-- **Each hypothesis is the start of a revision sequence.** -/
theorem exists_isRevision (h : Set M.Dom) : ∃ s, IsRevision M s ∧ s 0 = h :=
  ⟨_, isRevision_revisionSequence h ∅, revisionSequence_zero h ∅⟩

variable {s : Ordinal.{0} → Set M.Dom} {A : Sentence S}

/-- The finite stages of a revision sequence are the iterates of the revision rule. -/
theorem IsRevision.finite_stage (hs : IsRevision M s) (n : ℕ) : s n = M.revise^[n] (s 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, Nat.cast_succ, hs.succ]

/-- A sentence is in the next stage iff it is true at this one. -/
theorem IsRevision.code_mem_succ (hs : IsRevision M s) (ζ : Ordinal.{0}) :
    M.code A ∈ s (ζ + 1) ↔ M.True (s ζ) A := by rw [hs.succ, GroundModel.code_mem_revise]

/-- A set of sentences that makes all T-biconditionals true gives a constant revision sequence. -/
theorem isRevision_const {h : Set M.Dom} (hT : M.Tarskian h) (hh : h ⊆ Set.range M.code) :
    IsRevision M fun _ => h where
  succ _ := (GroundModel.revise_eq_iff.mpr ⟨hT, hh⟩).symm
  limit _ _ _ h' := let ⟨θ, hθ, h'⟩ := h'; h' θ le_rfl hθ

/-! ### The Liar and the truth-teller -/

/-- The Liar changes its value at each step. -/
theorem IsRevision.liar_succ (hs : IsRevision M s) {c : S.Name} (hc : M.IsLiar c)
    (ζ : Ordinal.{0}) : M.name c ∈ s (ζ + 1) ↔ M.name c ∉ s ζ := by
  nth_rw 1 [hc]
  exact hs.code_mem_succ ζ

/-- **The Liar is unstable** in every revision sequence. It does not even settle nearly. -/
theorem liar_unstable (hs : IsRevision M s) {c : S.Name} (hc : M.IsLiar c) (b : Bool) :
    ¬ NearlySettles s (M.code (.neg (.tr (.name c)))) b := by
  rintro ⟨θ, h⟩
  obtain ⟨n, hn⟩ := h θ le_rfl
  have h₁ := hn n le_rfl
  have h₂ := hn (n + 1) n.le_succ
  rw [Nat.cast_succ, ← add_assoc, ← hc, hs.liar_succ hc] at h₂
  rw [← hc] at h₁
  exact iff_not_self (h₁.trans h₂.symm)

/-- **The truth-teller** has the same value at all stages of a revision sequence. -/
theorem truthTeller_const (hs : IsRevision M s) {c : S.Name} (hc : M.IsTruthTeller c)
    (ζ : Ordinal.{0}) : M.name c ∈ s ζ ↔ M.name c ∈ s 0 := by
  induction ζ using Ordinal.limitRecOn with
  | zero => rfl
  | add_one ζ ih =>
    rw [← ih]
    nth_rw 1 [hc]
    exact hs.code_mem_succ ζ
  | limit η hη ih =>
    by_cases h : M.name c ∈ s 0
    · have := hs.limit hη (d := M.name c) (b := true)
        ⟨0, hη.bot_lt, fun ζ _ hζ => by simp [ih ζ hζ, h]⟩
      simp [this, h]
    · have := hs.limit hη (d := M.name c) (b := false)
        ⟨0, hη.bot_lt, fun ζ _ hζ => by simp [ih ζ hζ, h]⟩
      simp [this, h]

/-- The truth-teller settles in every revision sequence. -/
theorem truthTeller_settles (hs : IsRevision M s) {c : S.Name} (hc : M.IsTruthTeller c) :
    ∃ b, Settles s (M.code (.tr (.name c))) b := by
  classical
  refine ⟨decide (M.name c ∈ s 0), 0, fun ζ _ => ?_⟩
  rw [← hc, truthTeller_const hs hc ζ, decide_eq_true_iff]

/-- The truth-teller is not categorical, not even nearly: it can settle on both values. -/
theorem truthTeller_not_nearlyCategorical {c : S.Name} (hc : M.IsTruthTeller c) (b : Bool) :
    ¬ NearlyCategorical M (.tr (.name c)) b := by
  intro h
  obtain ⟨s, hs, h₀⟩ := exists_isRevision M {d | b = false}
  have h' : Settles s (M.code (.tr (.name c))) !b := by
    refine ⟨0, fun ζ _ => ?_⟩
    rw [← hc, truthTeller_const hs hc ζ, h₀]
    cases b <;> simp
  have := (h s hs).unique h'.nearlySettles
  cases b <;> simp at this

/-! ### Grounded sentences are categorical -/

/-- **Invariants.** Let `Y` be a partial extension that is preserved by the revision rule: if a
hypothesis agrees with `Y`, so does the revised one. If one stage of a revision sequence agrees with
`Y`, all later stages do. -/
theorem IsRevision.le_of_preserved (hs : IsRevision M s) {Y : Partial M.Dom}
    (hY : ∀ h, Y ≤ (h, hᶜ) → Y ≤ (M.revise h, (M.revise h)ᶜ)) {θ : Ordinal.{0}}
    (h₀ : Y ≤ (s θ, (s θ)ᶜ)) : ∀ ζ, θ ≤ ζ → Y ≤ (s ζ, (s ζ)ᶜ) := by
  intro ζ hζ
  induction ζ using Ordinal.limitRecOn with
  | zero => rwa [← nonpos_iff_eq_zero.mp hζ]
  | add_one ζ ih =>
    rcases hζ.eq_or_lt with rfl | hζ
    · exact h₀
    · rw [hs.succ]
      exact hY _ (ih (lt_add_one_iff.mp hζ))
  | limit η hη ih =>
    rcases hζ.eq_or_lt with rfl | hζ
    · exact h₀
    · refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · exact (hs.limit hη (b := true) ⟨θ, hζ, fun ζ h₁ h₂ => by
          simpa using (ih ζ h₂ h₁).1 hd⟩).mpr rfl
      · exact fun h => Bool.false_ne_true ((hs.limit hη (b := false) ⟨θ, hζ, fun ζ h₁ h₂ => by
          simpa using (ih ζ h₂ h₁).2 hd⟩).mp h)

/-- The stages of Kripke's construction are contained in the stages of every revision sequence. -/
theorem stage_le (V : Scheme M) (hs : IsRevision M s) (α : Ordinal.{0}) :
    ∀ ζ, α ≤ ζ → V.stage α ≤ (s ζ, (s ζ)ᶜ) := by
  induction α using Ordinal.limitRecOn with
  | zero => intro ζ _; rw [Scheme.stage, Scheme.stageFrom_zero]; exact bot_le
  | add_one α ih =>
    have hjump := V.stageFrom_succ (X := ⊥) bot_le α
    refine hs.le_of_preserved (fun h hh => ?_) ?_
    · rw [Scheme.stage, hjump, ← V.jump_total]
      exact V.jump.monotone ((Scheme.stageFrom_mono (lt_add_one α).le).trans hh)
    · rw [Scheme.stage, hjump, hs.succ, ← V.jump_total]
      exact V.jump.monotone (ih α le_rfl)
  | limit α hα ih =>
    intro ζ hζ
    rw [Scheme.stage, Scheme.stageFrom_limit hα]
    exact iSup_le fun β => ih β β.2 ζ (β.2.le.trans hζ)

/-- **Grounded sentences are categorical.** If `A` has the value `b` at the least fixed point of
Kripke's construction, for any scheme, then it settles on `b` in every revision sequence. -/
theorem categorical_of_grounded (V : Scheme M) {b : Bool} (h : V.val V.least A b) :
    Categorical M A b := by
  intro s hs
  obtain ⟨α, hα⟩ := V.exists_stage_eq_least
  refine ⟨α, fun ζ hζ => ?_⟩
  have h₁ : M.code A ∈ side V.least b := by
    rw [← Scheme.isFixed_least.2]
    exact Scheme.code_mem_jump.mpr h
  have h₂ := side_mono (hα ▸ stage_le V hs α ζ hζ) b h₁
  cases b with
  | true => exact iff_of_true h₂ rfl
  | false => exact iff_of_false h₂ Bool.false_ne_true

/-! ### Truth and negation -/

/-- The sentence `T ‘¬A’ ↔ ¬ T ‘A’`. -/
def negSchema (A : Sentence S) : Sentence S :=
  .iff (.tr (.quote A.neg)) (.neg (.tr (.quote A)))

/-- `T ‘¬A’ ↔ ¬ T ‘A’` is true iff exactly one of `A` and `¬A` is in the extension. -/
theorem true_negSchema {h : Set M.Dom} :
    M.True h (negSchema A) ↔ (M.code A.neg ∈ h ↔ M.code A ∉ h) := holds_iff

/-- **Truth commutes with negation, nearly**: `T ‘¬A’ ↔ ¬ T ‘A’` is nearly stably true in every
revision sequence. It is true at the stage `ζ + 2` for each `ζ`, so it can fail only at `0`, at the
limits, and at their successors. -/
theorem nearlyCategorical_neg (A : Sentence S) : NearlyCategorical M (negSchema A) true := by
  intro s hs
  refine ⟨0, fun ζ _ => ⟨2, fun m hm => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show ζ + ((k + 2 : ℕ) : Ordinal) = ζ + k + 1 + 1 by
      rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc, ← add_assoc],
    hs.code_mem_succ, true_negSchema, hs.code_mem_succ, hs.code_mem_succ]
  simp

/-- **Truth does not commute with negation at the limits.** If the name `c` denotes the Liar `L`,
then `T ‘¬L’ ↔ ¬ T ‘L’` is not stably true in every revision sequence. -/
theorem not_categorical_neg {c : S.Name} (hc : M.IsLiar c) :
    ¬ Categorical M (negSchema (.neg (.tr (.name c)))) true := by
  intro h
  set L : Sentence S := .neg (.tr (.name c))
  -- at limits Herzberger's rule makes both the Liar and its negation false
  have hs := isRevision_revisionSequence (M := M) ∅ ∅
  set s := revisionSequence M ∅ ∅
  obtain ⟨θ, hθ⟩ := h s hs
  have hη : IsSuccLimit (θ + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  have hL (A : Sentence S) (hA : ∀ ζ, M.code A ∈ s (ζ + 1 + 1) ↔ M.code A ∉ s (ζ + 1)) :
      M.code A ∉ s (θ + Ordinal.omega0) := by
    rw [mem_revisionSequence_limit ∅ ∅ hη]
    rintro (⟨θ', hθ', h'⟩ | ⟨h', -⟩)
    · have h₁ := (h' (θ' + 1) le_self_add (hη.add_one_lt hθ')).mpr rfl
      have h₂ := (h' (θ' + 1 + 1) (le_self_add.trans le_self_add)
        (hη.add_one_lt (hη.add_one_lt hθ'))).mpr rfl
      exact (hA θ').mp h₂ h₁
    · exact h'
  have h₁ : M.code L ∉ s (θ + Ordinal.omega0) := hL L fun ζ => by
    rw [← hc]; exact hs.liar_succ hc (ζ + 1)
  have h₂ : M.code L.neg ∉ s (θ + Ordinal.omega0) := hL L.neg fun ζ => by
    have h' (h : Set M.Dom) : M.True h L.neg ↔ M.name c ∈ h := not_not
    rw [hs.code_mem_succ, hs.code_mem_succ, h', h', hs.liar_succ hc]
  have h₃ := (hθ (θ + Ordinal.omega0 + 1) (le_self_add.trans le_self_add)).mpr rfl
  rw [hs.code_mem_succ, true_negSchema] at h₃
  exact h₂ (h₃.mpr h₁)

end TheoriesOfTruth
