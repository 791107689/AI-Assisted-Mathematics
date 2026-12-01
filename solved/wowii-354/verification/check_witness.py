"""Verify the 36-vertex counterexample using only the Python standard library."""
import json
from collections import deque
from pathlib import Path

data = json.loads(Path(__file__).with_name("witness.json").read_text(encoding="utf-8"))
n = data["n"]
edges = data["edges"]
adj = [set() for _ in range(n)]
for a, b in edges:
    assert 0 <= a < b < n and b not in adj[a]
    adj[a].add(b)
    adj[b].add(a)


def distances(start):
    depth = {start: 0}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if w not in depth:
                depth[w] = depth[v] + 1
                queue.append(w)
    return depth


assert n == 36 and len(edges) == n - 1 and len(distances(0)) == n
ecc = [max(distances(v).values()) for v in range(n)]
centers = [v for v in range(n) if ecc[v] == min(ecc)]
assert centers == [19, 34]
d2 = {v for v in range(n) if len(adj[v]) == 2}
open_n = set().union(*(adj[v] for v in d2))
assert len(d2) == 12 and len(open_n) == 15 and all(not (adj[v] & open_n) for v in open_n)
supports = set().union(*(neighbors for neighbors in adj if len(neighbors) == 1))
assert len(supports) == 13
undominated = {v for v in range(n) if not (adj[v] & supports)}
assert undominated == {22, 23, 34}
witness = supports | {19}
assert len(witness) == 14 and all(neighbors & witness for neighbors in adj)
assert 2 * len(witness) < len(centers) * len(open_n)
print("36 vertices, 35 edges, connected. Diameter 11, centers 19 and 34." if max(ecc) == 11 else "Unexpected diameter.")
assert max(ecc) == 11
print("13 forced support vertices need at least one more vertex. Adding 19 suffices.")
print("12 degree-two vertices. Their open neighborhood induces 15 singleton components.")
print("Exact total domination number 14. The doubled catalogue bound would require 28 >= 30.")
