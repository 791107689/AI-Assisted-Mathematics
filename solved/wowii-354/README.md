# WOWII 354 — a 36-vertex counterexample

**Result.** A tree with total domination number 14 has two centers and 15 components in the subgraph induced by the open neighborhood of its degree-two vertices. The proposed lower bound is 15.

**Prior resolution.** The same 36-vertex tree already appeared in the public Lean work of vjdad4m/maths, up to relabeling. This entry supplies a reproduction. The [isomorphism checker](verification/check_prior.py) verifies the vertex correspondence against all 35 edges. [Earlier 36-vertex certificate](https://github.com/vjdad4m/maths/blob/main/graffiti-354/Counterexample354.lean)

## Catalogue statement

For a tree $T$ on more than two vertices let $D_2$ be its set of degree-two vertices and $C$ the set of vertices of minimum eccentricity. Let $N(D_2)$ be the union of the open neighborhoods of vertices of $D_2$. The conjecture asserts

$$2\gamma_t(T)\ \ge\ |C|\,c\bigl(T[N(D_2)]\bigr).$$

Here $c$ counts connected components, including isolated vertices. A total dominating set contains a neighbor of every vertex, including every selected vertex. The displayed integer form retains the catalogue's factor of one half. [UHD catalogue, row 354](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [Definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)

## Construction and proof

Start with the 34-vertex tree pictured in the catalogue for Feit's counterexample to #240. Subdivide the edge whose endpoints in our labeling are 4 and 19 with vertex 34. Attach a new leaf 35 to 34. The [complete edge list](verification/witness.json) defines the result independently of the source picture. Subdivision and leaf attachment preserve the tree property. [Feit's seed graph](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/cedalm240.jpg)

Every total dominating set contains the neighbor of every leaf. The resulting 13 forced vertices are 1, 2, 6, 7, 13, 14, 17, 18, 28, 29, 30, 31, and 34. They leave precisely 22, 23, and 34 undominated. Adding vertex 19 dominates all three. This proves $\gamma_t(T)=14$.

The path $0,1,2,3,4,34,19,23,25,29,30,32$ has length 11. Vertices 19 and 34 each have eccentricity 6. The midpoint property of tree diameters, or the [distance check](verification/check_witness.py), gives exactly these two centers. The open neighborhood of the twelve degree-two vertices consists of 0, 2, 4, 6, 8, 11, 12, 17, 18, 22, 23, 28, 29, 32, and 33. No listed edge joins two of them. The doubled inequality therefore reads $28\ge30$.

A chain made from the 34-vertex seed has an additive shortfall that grows without bound. [Construction and proof](chains.md)

## Formal and computational verification

[The final theorem](lean/Refutation354.lean) proves that the graph is a Mathlib tree and violates the doubled inequality. It suffices to prove a 14-element total dominating set exists, at least two vertices lie in the Mathlib center, and the induced open neighborhood has exactly 15 Mathlib connected components. The elementary argument above also gives the exact minimum.

From this directory run **python verification/check_witness.py**. No external Python packages are required. With Elan and the pinned toolchain, change to **lean/**, run **lake exe cache get**, then **python verify.py**. See the [Lean build and axiom log](verification/lean-build.log) and [source-alignment review](verification/review.md).

## Prior work and attribution

Gebendorfer's related result treats the closed neighborhood. The five-vertex example discussed there has two centers, two open-neighborhood components and total domination number two. It gives equality in the current half-coefficient statement. The 36-vertex construction adapts Feit's published tree. The earlier public certificate refutes the exact catalogue formula with this same tree. Minimum order remains unverified here. [Earlier discussion](https://github.com/google-deepmind/formal-conjectures/issues/7276) · [Closed-neighborhood formalization](https://github.com/google-deepmind/formal-conjectures/pull/7373) · [DeLaViña et al., 2009](https://www.uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf)

Codex agents proposed the modification, reconstructed the edge list, wrote the proof, programs and Lean formalization, and independently checked the catalogue alignment. The repository owner directed and authorized this work. The review is an AI review.
