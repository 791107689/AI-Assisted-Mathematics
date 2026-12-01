# WOWII 356 — total domination and distance to the nearest leaf

**Result.** For any tree $T$ with at least three vertices, its total domination number is at least twice the average positive distance to its leaf set. A tree has at most two centers, so this proves the catalogue inequality.

**Prior resolution.** vjdad4m/maths published a Lean proof using chains rooted at the tree center and a lower bound from a diameter path. That argument also yields the factor-two bound. This entry gives an alternative proof using positive distance layers and the number of nonleaves. [Earlier proof](https://github.com/vjdad4m/maths/blob/main/graffiti-356/Proof356.lean)

## Catalogue statement

Let $L$ be the leaf set, $C$ the center, $d(v)=\min_{\ell\in L}d_T(v,\ell)$, $q=|V(T)\setminus L|$, and $A=\sum_v d(v)$. UHD row 356 asks whether $\gamma_t(T)\ge |C|A/q$. Definition 109 excludes zero distances from the average, so the denominator counts exactly the nonleaves. A set totally dominates if every vertex has a neighbor in it. [UHD catalogue, row 356](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [Definitions 64, 94 and 109](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)

## Proof

Choose a vertex $x$ of maximum leaf distance $H$. Since $q>0$, $H\ge1$ and $x$ has at least two neighbors. Choose two components of $T-x$. Each contains an original leaf. Along either path from $x$ to such a leaf, the integer distance to the leaf set changes by at most one per edge. The paths therefore visit every level from 1 to $H-1$, and they are disjoint away from $x$. Counting two vertices at each of these levels gives

$$A\le qH-2\sum_{j=1}^{H-1}(H-j)
= H(q+1-H)\le\left\lfloor (q+1)^2/4\right\rfloor.$$

The Chellali–Haynes bound gives $2\gamma_t(T)\ge q+2$. For a direct proof, take a minimum total dominating set $D$. Its open neighborhoods cover all $n$ vertices. The degree-sum identity for a tree therefore gives

$$n\le\sum_{v\in D}\deg v
\le 2|D|+\sum_{\deg v\ge3}(\deg v-2)
=2|D|+|L|-2.$$

For $q=2m$ this gives $2A/q\le m+1\le\gamma_t(T)$. For $q=2m+1$ it gives $2A/q\le 2(m+1)^2/(2m+1)\le m+2\le\gamma_t(T)$. The middle inequality also holds at $m=0$. Thus $\gamma_t(T)\ge2A/q$, as asserted. [Chellali–Haynes bound, quoted as Theorem 5 in DeLaViña et al.](https://www.uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf)

## Equality in the catalogue inequality

Equality holds exactly for trees whose nonleaves induce a path on $q\equiv2\pmod4$ vertices, with all leaves attached to the ends of that path and at least one leaf at each end.

For odd $q>1$ the rounding step above is strict. For $q=1$ the tree is a star and the original bound is $2\ge1$. For $q=2m$, equality forces $H=m$ and exactly two vertices at each positive level. Indeed $2H-1\le q$, the quadratic bound is strictly increasing up to $m$, and each of the lower levels must contribute its minimum deficit. In particular exactly two vertices have a leaf neighbor. Removing all leaves leaves a tree whose endpoints must be among those two vertices. It is therefore a path, and only its endpoints can carry leaves.

Conversely, for such a path on $2m$ nonleaves, the positive depths are $1,2,\ldots,m,m,\ldots,2,1$. The diameter has odd length $2m+1$ and there are two centers. Keeping one leaf at each end preserves total domination number: in one direction replace selected leaves of the same support by one representative, and in the other direction the forced support already dominates every added leaf. It remains to test the path on $n=2m+2$ vertices. To attain the lower bound $n/2$, every selected vertex must have degree two and every vertex must have precisely one selected neighbor. The membership sequence along the path must repeat $0,1,1,0$ by the recurrence $x_{i+1}=1-x_{i-1}$. This meets both endpoint conditions exactly when $4\mid n$ and then supplies the required total dominating set. Equivalently, $q\equiv2\pmod4$.

## Verification and prior work

[The Lean theorem](lean/Official356.lean) proves the original real-valued inequality and the positivity of its denominator. It uses Mathlib graph distance, center and tree predicates. [The stronger theorem](lean/Strong356.lean) uses the infimum of sizes of total dominating sets. The equality classification above has a paper proof and a finite computational check. Only the inequality is certified in Lean.

With Elan installed, change to **lean/**, run **lake exe cache get**, then **python verify.py**. From this conjecture directory run **python verification/check_trees.py --max-n 16** with NetworkX installed. The census covers all 32,506 nonisomorphic trees of orders 3–16, with 84 catalogue equalities. It compares its dynamic program to exhaustive vertex-subset search through order 9. [Census](verification/census.json) · [Build and axiom log](verification/lean-build.log) · [Source-alignment review](verification/review.md)

Expanded repository searches located a previous solution of the exact statement. Credit for that public proof belongs to vjdad4m/maths, and credit for the domination lower bound used here belongs to Chellali and Haynes. Priority for the equality characterization remains unverified. [Earlier proof](https://github.com/vjdad4m/maths/blob/main/graffiti-356/Proof356.lean) · [Formal Conjectures search](https://github.com/google-deepmind/formal-conjectures/issues?q=356+in%3Atitle) · [Palomar search](https://data.palomar-registry.org/api/v1/results?q=356)

Codex agents derived the distance bound and equality classification, wrote the proof, enumeration and Lean code, and independently checked their agreement with the source. The repository owner directed and authorized this work. The review is an AI review.
