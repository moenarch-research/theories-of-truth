# theories-of-truth

[![CI](https://github.com/moenarch-research/theories-of-truth/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/theories-of-truth/actions/workflows/ci.yml)

Formal theories of truth, in Lean 4 on top of Mathlib: the Liar and Curry’s paradox, Tarski’s undefinability theorem and his hierarchy, Kripke’s fixed points, revision sequences, and Yablo’s paradox.

**[Tour with examples](https://moenarch-research.github.io/theories-of-truth/)** · [all definitions and theorems](https://moenarch-research.github.io/theories-of-truth/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`TheoriesOfTruth.Paradox`](TheoriesOfTruth/Paradox.lean) | abstract theories with a truth operation: Curry’s paradox, the Liar, Montague’s theorem |
| [`TheoriesOfTruth.Language`](TheoriesOfTruth/Language.lean) | first-order languages with a truth predicate and quotation names; ground models; Tarski’s undefinability theorem; self-referential models exist |
| [`TheoriesOfTruth.TSchema`](TheoriesOfTruth/TSchema.lean) | a classical language without self-reference that contains its own truth predicate |
| [`TheoriesOfTruth.Hierarchy`](TheoriesOfTruth/Hierarchy.lean) | Tarski’s hierarchy of truth predicates; what becomes of the Liar in it |
| [`TheoriesOfTruth.Kripke`](TheoriesOfTruth/Kripke.lean) | the strong Kleene, weak Kleene and supervaluation schemes; the jump; ordinal stages; least, maximal and intrinsic fixed points; grounded and paradoxical sentences |
| [`TheoriesOfTruth.Revision`](TheoriesOfTruth/Revision.lean) | revision sequences over all ordinals; stable, nearly stable and categorical sentences; grounded sentences are categorical |
| [`TheoriesOfTruth.Yablo`](TheoriesOfTruth/Yablo.lean) | Yablo’s paradox as a pattern of reference and as sentences of a language; its finite parts; when a pattern has a solution |

For example:

```lean
theorem GroundModel.tarski_undefinability (hM : M.SelfReferential) (h : Set M.Dom) :
    ¬ ∃ φ, M.Defines h φ Set.univ

theorem Scheme.exists_greatest_intrinsic : ∃ X, IsGreatest {X | V.Intrinsic X} X

theorem categorical_of_grounded (V : Scheme M) {b : Bool} (h : V.val V.least A b) :
    Categorical M A b
```

A ground model says what the names denote. This one has a single name, which denotes the sentence that says that what the name denotes is true:

```lean
def sig : Signature := ⟨Unit, Empty, Empty.elim⟩

def teller : Sentence sig := .tr (.name ())

def model : GroundModel sig :=
  ⟨Sentence sig, id, Function.injective_id, fun _ => teller, fun r => r.elim⟩
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "TheoriesOfTruth"
git = "https://github.com/moenarch-research/theories-of-truth"
rev = "v0.1.0"
```

Then `import TheoriesOfTruth`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The language has names, relation symbols, equality, negation, conjunction, the universal quantifier, the truth predicate, and a quotation name for each sentence. It has no function symbols. Self-reference comes from names that denote sentences in which they occur, not from an arithmetic of syntax. All types of symbols and domains live in Lean’s lowest universe, and so do the ordinals that index the stages.

The antiextension of the truth predicate contains everything that is not a sentence, as in Kripke’s paper.

The theorems of `Kripke` hold for each evaluation scheme that meets the five conditions in `Scheme`. Supervaluation is the version that looks at all classical extensions compatible with the partial one. The versions that look only at consistent, or at maximal consistent, extensions are not covered.

Revision sequences follow Definition 3.7 in the article of Kremer and Rivello: at a limit, a sentence that has not settled may get any value. The calculi of Gupta and Belnap for circular definitions are not covered.

`exists_tarskian` is for languages with no names except quotations and no relation symbols except equality. Gupta’s more general theorems are not covered.

The hierarchy has the levels 0, 1, 2, and so on, and no transfinite levels.

Axiomatic theories of truth over arithmetic are not covered. [arithmetic-bridge](https://github.com/moenarch-research/arithmetic-bridge) applies the paradoxes of Curry and Montague to formulas of arithmetic. Löb’s theorem and the modal logic of provability are in [provability-logic](https://github.com/moenarch-research/provability-logic).

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The test on all patterns of reference between two or three sentences is proved with `decide +kernel`: Lean’s kernel goes through the cases.

## Related work

* [many-valued-logic](https://github.com/moenarch-research/many-valued-logic) has a propositional version of Kripke’s construction for strong Kleene logic, without quantifiers and ordinal stages.
* [Foundation](https://github.com/FormalizedFormalLogic/Foundation) proves Tarski’s theorem and the incompleteness theorems for arithmetic, with a real diagonal lemma.
* [MeTTapedia](https://github.com/zariuq/MeTTapedia) has Kripke’s least and greatest fixed points for propositional strong Kleene systems, with finite stages and evidence trees (`lean/mettapedia/Mettapedia/GSLT/Logic/KripkeFixedPoint.lean`).
* [ZTL](https://github.com/inventor1975/ZTL) treats the Liar, grounding and Yablo’s sequence for finite and infinite systems of propositional definitions in a logic of its own.
* [YabloParadox](https://github.com/FormalizedFormalLogic/YabloParadox) treats the provability version of Yablo’s sequence in arithmetic, and [lean4-yablo](https://github.com/SnO2WMaN/lean4-yablo) has a short proof of the paradox.

## Origin

Written for moenarch-research.

## References

* J. Beall, M. Glanzberg and E. Ripley, *Liar Paradox*, Stanford Encyclopedia of Philosophy
* T. Bolander, *Self-Reference and Paradox*, Stanford Encyclopedia of Philosophy
* A. Gupta, *Truth and paradox*, Journal of Philosophical Logic 11 (1982)
* A. Gupta and N. Belnap, *The Revision Theory of Truth* (1993)
* P. Kremer and E. Rivello, *The Revision Theory of Truth*, Stanford Encyclopedia of Philosophy
* S. Kripke, *Outline of a Theory of Truth*, The Journal of Philosophy 72 (1975)
* R. L. Martin and P. W. Woodruff, *On representing ‘true-in-L’ in L*, Philosophia 5 (1975)
* A. Tarski, *Der Wahrheitsbegriff in den formalisierten Sprachen*, Studia Philosophica 1 (1935)
* S. Yablo, *Paradox without self-reference*, Analysis 53 (1993)

## Licence

[Apache 2.0](LICENSE)
