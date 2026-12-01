"""Check the unbounded-gap family for m=2,...,8. Requires NetworkX."""
import json
from pathlib import Path
import networkx as nx

data = json.loads(Path(__file__).with_name("witness.json").read_text())
seed = nx.Graph(edge for edge in data["edges"] if max(edge) < 34)
seed.add_edge(4, 19)
dominating = {1, 2, 6, 7, 13, 14, 17, 18, 19, 28, 29, 30, 31}
packing = {0, 1, 4, 7, 8, 11, 12, 13, 14, 26, 27, 32, 33}
assert nx.is_tree(seed) and nx.eccentricity(seed, 19) == 5
assert [v for v in seed if not dominating.intersection(seed[v])] == [19]
for m in range(2, 9):
    tree = nx.Graph()
    for i in range(m):
        tree.add_edges_from(((i, u), (i, v)) for u, v in seed.edges)
        if i:
            tree.add_edge((i-1, 19), (i, 19))
    selected = {(i, v) for i in range(m) for v in dominating}
    packed = {(i, v) for i in range(m) for v in packing}
    assert len(packed) == len(selected) == 13*m
    assert all(selected.intersection(tree[v]) for v in tree)
    assert all(len(packed.intersection(tree[v])) <= 1 for v in tree)
    open_n = {u for v in tree if tree.degree(v) == 2 for u in tree[v]}
    assert len(open_n) == 15*m and tree.subgraph(open_n).number_of_edges() == 0
    assert nx.is_tree(tree) and nx.diameter(tree) == m+9
    center_count = len(nx.center(tree))
    assert center_count == (1 if m % 2 else 2)
    print(f"m={m}, n={len(tree)}, gamma={len(packed)}, components={len(open_n)}, centers={center_count}")
