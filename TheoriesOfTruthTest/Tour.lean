/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TheoriesOfTruth

/-!
# Four notes on a board

Somebody has pinned four notes to a board.

* Note 0: “Note 0 is note 0.”
* Note 1: “What note 0 says is true.”
* Note 2: “What note 2 says is not true.”
* Note 3: “What note 3 says is true.”

Which of them are true? Note 0 is, and so is note 1. Note 2 is the **Liar**. If it is true, then it
is not true, as it says. If it is not true, then it is true, since that is what it says. Note 3 is
the **truth-teller**. One can call it true or not true without any contradiction, but nothing
decides which.

```figure
n0 (0,0) "0" "note 0 is note 0" .accent
n1 (1.5,0) "1" "0 is true" .accent
n2 (0,1.2) "2" "2 is not true" .mark
n3 (1.5,1.2) "3" "3 is true"
n1 -> n0
n2 -> n2
n3 -> n3
caption: An arrow goes from a note to the note whose truth it talks about.
```

A **theory of truth** says what “true” means in a language whose sentences can talk about each
other. This page follows the four notes through several of them.
-/

namespace TheoriesOfTruthTest.Tour

open TheoriesOfTruth

/-!
# The board as a language

The language has a name for each note and the word “true”. A **ground model** says what there is and
what the names stand for. Here the things are the sentences themselves.
-/

/-- Four names, no other vocabulary. -/
abbrev words : Signature := ⟨Fin 4, Empty, Empty.elim⟩

/-- What the notes say. -/
def note : Fin 4 → Sentence words
  | 0 => .eq (.name 0) (.name 0)
  | 1 => .tr (.name 0)
  | 2 => .neg (.tr (.name 2))
  | 3 => .tr (.name 3)

/-- The name `i` stands for what the note `i` says. -/
def board : GroundModel words where
  Dom := Sentence words
  code := id
  code_injective := Function.injective_id
  name := note
  rel r := r.elim

theorem liar : board.IsLiar (2 : Fin 4) := rfl

theorem teller : board.IsTruthTeller (3 : Fin 4) := rfl

/-!
`board.True h A` says that `A` is true if the word “true” applies to the sentences in the set `h`.
We want an `h` for which this fits: for each sentence `A`, “`A` is true” should hold exactly if `A`
does. These conditions are Tarski’s **T-biconditionals**. No `h` satisfies all of them, because of
note 2.
-/

example (h : Set board.Dom) : ¬ board.Tarskian h :=
  GroundModel.not_tarskian_of_liar liar h

/-!
Tarski drew a more general conclusion. Call a language self-referential if for each property that
can be expressed in it, there is a sentence that says of itself that it has the property. In such a
language no formula, however complicated, is satisfied by exactly the true sentences.
-/

example {S : Signature} {M : GroundModel S} (hM : M.SelfReferential) (h : Set M.Dom) :
    ¬ ∃ φ, M.Defines h φ Set.univ := GroundModel.tarski_undefinability hM h

/-!
Tarski’s own way out is a ladder of languages, each of which can talk only about the truth of
sentences below it. The library builds it for the levels 0, 1, 2, … (`hierarchy_tr_iff`). On the
ladder each “true” has a level. The sentence “this sentence is not true of level 0” is no paradox
there: it is not true of level 0, but it is true of level 1 (`hierarchy_liar`).

The word “not” is not to blame. Take a sentence `C` that says: “If `C` is true, then the moon is
made of cheese.” In every theory with the usual laws for “if … then”, the T-biconditional for `C` is
enough to prove that the moon is made of cheese. This is **Curry’s paradox**.
-/

example {F : Type} (Θ : Theory F) (C cheese : F)
    (hC : Θ.Equiv C (Θ.imp (Θ.T C) cheese)) (hT : Θ.TSentence C) : Θ.Pr cheese :=
  Theory.curry hC hT

/-!
# Kripke: call true only what you must

Kripke leaves gaps. We begin without calling anything true or false. Then we go through the
sentences again and again, and write down each value that is settled by the values we have.

| | note 0 | note 1 | note 2 | note 3 |
| --- | --- | --- | --- | --- |
| at the start | | | | |
| after one round | true | | | |
| after two rounds | true | true | | |
| at the end | true | true | | |

Note 0 does not need the word “true”. Note 1 has to wait for it. The notes 2 and 3 wait for
themselves, and never get a value. A sentence that gets a value in this way is called
**grounded**. With quantifiers it can take infinitely many rounds, and more rounds after those.

There are different rules for what is settled if parts of a sentence have no value. In the **strong
Kleene** scheme, for example, “`A` or `B`” is true as soon as one of the two is true. The library
has three such rules, and a general notion `Scheme` that covers them. The end of the process is
called `least`.
-/

/-- The strong Kleene scheme for the board. -/
abbrev K : Scheme board := strongKleene board

/-- At the end the notes 0 and 1 are true. -/
example : K.val K.least (note 0) true ∧ K.val K.least (note 1) true := by
  have h₀ : K.val K.least (note 0) true :=
    (val_of_tFree (M := board) (A := note 0) trivial _ ∅ _ (iff_of_true rfl rfl)).2.1
  exact ⟨h₀, (Scheme.isFixed_least.val_tr_iff rfl).mpr h₀⟩

/-!
The end of the process is a **fixed point**: a further round changes nothing, and “`A` is true” has
the same value as `A`, or neither has one. There are other fixed points, in which more sentences
have values. They show the difference between the notes 2 and 3. The Liar has no value in any fixed
point; Kripke calls such sentences **paradoxical**. The truth-teller is true in one fixed point and
false in another. This holds for every scheme.
-/

example (V : Scheme board) : V.Paradoxical (note 2) :=
  Scheme.paradoxical_liar liar

example (V : Scheme board) (b : Bool) : ∃ X, V.IsFixed X ∧ V.val X (note 3) b :=
  Scheme.truthTeller teller b

/-!
# Gupta and Belnap: guess, and correct the guess

One can also begin with an arbitrary guess that calls every note true or not true. Then one reads
the notes again, takes the guess for the meaning of “true”, and gets a new guess. The set
`board.revise h` is what comes out of the guess `h`.
-/

/-- One revision, for the four notes only. -/
def step (v : Fin 4 → Bool) : Fin 4 → Bool := ![true, v 0, !v 2, v 3]

/-- It is what the library does with a guess `h` that has the values `v`. -/
example (h : Set board.Dom) (v : Fin 4 → Bool) (hv : ∀ i, note i ∈ h ↔ v i = true)
    (i : Fin 4) : note i ∈ board.revise h ↔ step v i = true := by
  refine GroundModel.code_mem_revise.trans ?_
  match i with
  | 0 => exact iff_of_true rfl rfl
  | 1 => exact hv 0
  | 2 => exact (not_congr (hv 2)).trans (by simp [step])
  | 3 => exact hv 3

/-- Five rounds, where 1 means “true”. At first only note 3 is called true. -/
def rounds : List (List ℕ) := (List.range 5).map fun n =>
  List.ofFn fun i => (step^[n] ![false, false, false, true] i).toNat

/-- info: [[0, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1]] -/
#guard_msgs in
#eval rounds

/-!
The notes 0 and 1 become true, whatever the guess was. Note 2 changes in every round. Note 3 keeps
the value that was guessed. Gupta and Belnap continue such sequences beyond all finite stages, with
a rule for the limits: what has settled keeps its value.

Then the Liar settles on no value, in any revision sequence. The truth-teller always settles, but on
which value depends on the guess. And whatever is grounded in Kripke’s sense gets the same value, in
the end, in every revision sequence.
-/

example {s : Ordinal → Set board.Dom} (hs : IsRevision board s) (b : Bool) :
    ¬ Settles s (note 2) b :=
  fun h => liar_unstable hs liar b h.nearlySettles

example {s : Ordinal → Set board.Dom} (hs : IsRevision board s) :
    ∃ b, Settles s (note 3) b := truthTeller_settles hs teller

example (V : Scheme board) {A : Sentence words} {b : Bool} (h : V.val V.least A b) :
    Categorical board A b := categorical_of_grounded V h

/-!
# A paradox without a circle

Is it the circle that makes the Liar paradoxical? Put notes in a ring, and let each say that the
next one is not true. One note alone is the Liar. With two notes, one can be true and the other not.
Let us count the ways to give fitting values.
-/

/-- The number of ways, for a ring of `n + 1` notes. -/
def ways (n : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin (n + 1) → Bool => ∀ i, v i = !v (i + 1)).card

/-- Rings of 1 to 6 notes: a paradox if the number is odd. -/
example : (List.range 6).map ways = [0, 2, 0, 2, 0, 2] := by decide +kernel

/-!
So circles need not be paradoxical. Yablo found that a paradox does not need a circle either. Take
infinitely many notes in a row. Each says: “All later notes are not true.”

```figure
y0 (0,0) "0"
y1 (0.65,0) "1"
y2 (1.3,0) "2"
y3 (1.95,0) "3"
y4 (2.6,0) "…" .plain
y0 -> y1
y1 -> y2
y2 -> y3
y3 -> y4
y0 -> y2 .curve
y1 -> y3 .curve
caption: Each note talks about all later ones; only some of the arrows are drawn.
```

Suppose that note `n` is true. Then all later notes are not true. But then what note `n + 1` says is
right, so it is true, a contradiction. So no note is true. But then what note 0 says is right.
-/

example (v : ℕ → Prop) : ¬ ∀ n, v n ↔ ∀ k, n < k → ¬ v k := yablo v

/-- For finitely many of the notes there are fitting values: the paradox needs all of them. -/
example (s : Finset ℕ) : ∃ v : ℕ → Prop, ∀ n ∈ s, v n ↔ ∀ k, n < k → ¬ v k :=
  yablo_finite s

/-!
If instead every chain of notes that talk about notes comes to an end, there is exactly one way to
give the values (`existsUnique_solves`). The library also writes Yablo’s notes in a language with
the word “true”, and proves that all of them are paradoxical in Kripke’s sense
(`paradoxical_yablo`).
-/

end TheoriesOfTruthTest.Tour
