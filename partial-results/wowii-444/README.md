# WOWII 444 follow-up — cubic growth of local four-clique count diversity

**Extremal question.** How many different incident four-clique counts can a connected graph have if deleting at most $B$ vertices leaves an induced subgraph of maximum degree at most one? The maximum grows as $\Theta(B^3)$. Its exact value and best asymptotic constant remain undetermined here.

## Source and earlier counterexample

UHD defines $\alpha_2(G)$ as the largest size of an induced subgraph of maximum degree at most one. Set $b=n-\alpha_2(G)$ and let $D$ count the distinct values of the number of copies of $K_4$ incident to a vertex. WOWII 444 proposes $b\ge\lfloor D/2\rfloor$ for connected graphs of order greater than three. A public 13-vertex counterexample and an infinite repeated-block family already refute the catalogue conjecture. We study the growth of $D$ as a function of $b$. [UHD statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [Definition 118](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json) · [Earlier counterexample](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa)

## Upper bound

Take a maximum set $S$ inducing maximum degree at most one. Its complement has size $b$. Every $v\in S$ has at most $b+1$ neighbors. Each incident four-clique corresponds to a distinct triple of neighbors, so its count is an integer in $[0,\binom{b+1}{3}]$. The other $b$ vertices add at most $b$ more values. Therefore

$$D\le 1+b+\binom{b+1}{3}.$$

## Construction

Fix $m\ge2$. Make disjoint independent sets $P,Q$ of size $m$, and include every edge between them. Distinguish $p_0\in P$ and $q_0\in Q$. Make three ordered sets $Z_0,Z_1,Z_2$ of size $m-1$, with independent union. The neighbors in $P\cup Q$ of a vertex of $Z_0$ are $p_0,q_0$. For $Z_1$ use $P\cup\{q_0\}$, and for $Z_2$ use all of $P\cup Q$. These five sets form a core of size $5m-3$.

For each $0\le i,j,k<m$, make a vertex $y_{ijk}$ adjacent to every vertex of $P\cup Q$ and to prefixes of lengths $i,j,k$ in $Z_0,Z_1,Z_2$. The $m^3$ new vertices form an independent set $Y$. This specifies every edge and gives a connected graph.

Every triangle among the neighbors of $y_{ijk}$ has one vertex in each of $P,Q,Z_0\cup Z_1\cup Z_2$. Each included vertex of $Z_0,Z_1,Z_2$ contributes respectively $1,m,m^2$ such triangles. Consequently the four-clique count at $y_{ijk}$ is

$$i+mj+m^2k.$$

Uniqueness of base-$m$ digits gives all counts $0,\ldots,m^3-1$. Thus $D\ge m^3$ and $b\le5m-3$. In fact $b=5m-3$ for $m\ge5$. Every core vertex sees at least $m^2$ vertices in $Y$. A set inducing maximum degree at most one that uses a core vertex must omit at least $m^2-1$ vertices of $Y$. Taking all $5m-3$ core vertices could compensate for at most that many omissions because $5m-3\le m^2-1$ for $m\ge5$. So $Y$ has maximum possible size.

Let $F(B)$ be the maximum of $D$ over connected graphs of order greater than three with $b\le B$, for $B\ge7$. Taking $m=\lfloor(B+3)/5\rfloor$ gives

$$\left\lfloor\frac{B+3}{5}\right\rfloor^3\le F(B)\le1+B+\binom{B+1}{3}.$$

This determines the exponent and gives an unbounded additive shortfall in the original catalogue inequality.

## Reproduction

Run `python verification/check_counts.py --max-m 6` from this directory. It constructs the actual graphs and enumerates four-cliques by common neighbors. For $m=2,3$ it also checks every four-element subset independently. The unbounded estimates follow from the proof. [Computation log](verification/checks.log)

Lean proves the universal upper bound for the actual number of distinct incident four-clique counts. For the construction it checks the distinct base-$m$ scores and classifies the possible four-cliques through a fixed external vertex. The lower bound for the entire graph family and the deletion-number argument are paper results. To replay the Lean modules, enter `lean/`, run `lake exe cache get` and then `python verify.py`. [Upper bound](lean/K4ProfileBound.lean) · [Score arithmetic](lean/Lower444.lean) · [Local graph](lean/LowerGraph444.lean) · [Axiom log](verification/lean-build.log) · [Independent review and attribution](verification/review.md)
