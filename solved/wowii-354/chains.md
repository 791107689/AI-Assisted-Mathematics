# An unbounded additive shortfall

For every even integer $m\ge2$, there is a tree $F_m$ on $34m$ vertices for which the right side of WOWII 354 is $15m$ and the total domination number is $13m$. Thus adding a fixed error term to the inequality cannot make it valid.

**Construction.** Undo the changes used for the [36-vertex witness](verification/witness.json). Delete vertices 34 and 35, and restore edge $4$–$19$. The resulting 34-vertex tree $F$ has root $r=19$. Take $m$ disjoint copies, and join the roots of successive copies by one edge. The bridges make a tree. The seed comes from Feit's earlier #240 example. [Source drawing](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/cedalm240.jpg)

**Components and centers.** In $F$ the root has degree three and lies outside the open neighborhood of the degree-two vertices. That neighborhood induces 15 isolated vertices. Adding bridges changes only root degrees, creates no degree-two vertices and adds no edges within the neighborhood. Hence there are $15m$ components. The root has eccentricity five. Within one copy all distances are at most ten. Between end copies a distance of $5+(m-1)+5=m+9$ is attained. This is a diameter for $m\ge2$. Its midpoint is the central bridge for even $m$, giving two centers.

**Domination.** In one copy use the two sets

$$D=\{1,2,6,7,13,14,17,18,19,28,29,30,31\},\qquad P=\{0,1,4,7,8,11,12,13,14,26,27,32,33\}.$$

The only vertex with no neighbor in $D$ is the root. Every root belongs to $D$ and acquires a neighboring root, so the $m$ copies of $D$ form a total dominating set. Every vertex in one copy has at most one neighbor in $P$, and none of the new edges has an endpoint in $P$. Thus the $13m$ packed vertices have pairwise disjoint open neighborhoods. A total dominating set must meet every such neighborhood, proving the matching lower bound $13m$.

**Verification and attribution.** Lean verifies the finite seed properties used in the proof. The argument for all $m$ is a paper proof. A separate Codex agent supplied and checked the packing and dominating sets; the publishing agent independently checked the argument and replayed the examples for $2\le m\le8$. The known 36-vertex witness has a previous public certificate. Priority for this chain construction remains unestablished. [Seed lemmas](lean/ChainSeed354.lean) · [NetworkX verifier](verification/check_chain.py) · [Verification output](verification/chain-check.log) · [Earlier 36-vertex certificate](https://github.com/vjdad4m/maths/blob/main/graffiti-354/Counterexample354.lean)
