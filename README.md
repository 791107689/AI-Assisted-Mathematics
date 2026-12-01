# AI-Assisted Mathematics

Verified proofs, counterexamples and ongoing investigations of graph conjectures from the [Graffiti.pc Written on the Wall II catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).

## Results

| Conjecture | Outcome | Result |
| --- | --- | --- |
| [WOWII 354](solved/wowii-354/) | Reproduced counterexample | A 36-vertex tree has total domination number 14 and a proposed lower bound of 15. |
| [WOWII 356](solved/wowii-356/) | Alternative proof | Twice the average positive distance to the leaf set is a lower bound for total domination. |

**Repository totals** · 2 verified conjectures · 1 proof · 1 counterexample · 1 [partial result](partial-results/).

Each solved entry records the source statement, definitions, mathematical argument, Lean sources, verification output and literature checks. The counts describe this repository's certificates. The catalogue maintainers track their own statuses. **Original catalogue resolutions claimed here: 0.** Both indexed conjectures had public Lean solutions before this project. The 354 witness is isomorphic to the earlier witness. Our 356 proof uses a different bound on the distance sum. [Earlier 36-vertex certificate](https://github.com/vjdad4m/maths/blob/main/graffiti-354/Counterexample354.lean) · [Earlier proof](https://github.com/vjdad4m/maths/blob/main/graffiti-356/Proof356.lean)

## Previously reported work

The following entries have public precedents and are excluded from the totals above.

| Conjecture | Earlier result |
| --- | --- |
| WOWII 367 | Gebendorfer's written proof distinguishes the strict-mode statement from the reading that allows ties, for which a four-vertex path is a counterexample. [Issue and manuscript](https://github.com/google-deepmind/formal-conjectures/issues/7509) · [Lean submission](https://github.com/google-deepmind/formal-conjectures/pull/7513) |
| WOWII 369 | A 29-vertex counterexample is public under the convention that a unique mode contributes one. The restriction to tied modes also has a public proof. [Counterexample submission](https://github.com/google-deepmind/formal-conjectures/pull/8319) · [Tied-mode theorem](https://github.com/levzzz5154/open-problems-lean/blob/5fac952e5ea3aebe76ece3fc5f32999e99a34d87/Graffiti369Ties.lean) |

## Verification and authorship

The repository owner selected the research questions and authorized publication. Codex agents developed the arguments, implementations and formalizations. A separate AI reviewer checked source alignment and the mathematical arguments. Each entry identifies the claims covered by Lean and any additional computational or paper results. Human peer review and a conclusive priority determination remain outstanding.

## Ongoing investigations

| Entry | Scope | Result |
| --- | --- | --- |
| [WOWII 444](partial-results/wowii-444/) | Follow-up to an earlier counterexample | The maximum diversity of incident four-clique counts grows cubically with the permitted deletion budget. The exact maximum remains open here. |
