"""Verify WOWII 356 and the proposed equality characterization on unlabeled trees."""
import argparse
from collections import deque
import json

import networkx as nx
def total_domination_number(tree):
    """Minimum selected vertices, each vertex adjacent to a selected vertex."""
    root = 0
    parent = {root: None}
    order = [root]
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    dp = {}
    inf = len(tree) + 1
    for u in reversed(order):
        children = [v for v in tree[u] if v != parent[u]]
        for selected in (0, 1):
            # Key: whether any child was selected.
            current = {0: selected}
            for v in children:
                nxt = {0: inf, 1: inf}
                for has_child, cost in current.items():
                    for child_selected in (0, 1):
                        for child_has_child in (0, 1):
                            # Every child must be dominated by its child or u.
                            if not (child_has_child or selected):
                                continue
                            new_has = has_child or child_selected
                            nxt[new_has] = min(nxt[new_has], cost + dp[v, child_selected, child_has_child])
                current = nxt
            for has_child in (0, 1):
                dp[u, selected, has_child] = current.get(has_child, inf)
    return min(dp[root, selected, 1] for selected in (0, 1))


def brute_gamma(tree):
    """Independent brute force validator for small trees."""
    n = len(tree)
    for size in range(n + 1):
        from itertools import combinations
        for chosen in combinations(tree.nodes(), size):
            chosen = set(chosen)
            if all(any(v in chosen for v in tree[u]) for u in tree):
                return size
    raise AssertionError("Tree with no total dominating set")





def leaf_depths(tree):
    depths = {v: 0 for v in tree if tree.degree(v) == 1}
    queue = deque(depths)
    while queue:
        v = queue.popleft()
        for w in tree[v]:
            if w not in depths:
                depths[w] = depths[v] + 1
                queue.append(w)
    return depths


def check_tree(tree, verify_brute):
    depths = leaf_depths(tree)
    q = sum(depth > 0 for depth in depths.values())
    total = sum(depths.values())
    height = max(depths.values())
    centers = len(nx.center(tree))
    gamma = total_domination_number(tree)
    if verify_brute:
        assert brute_gamma(tree) == gamma
    assert all(sum(x == j for x in depths.values()) >= 2 for j in range(1, height))
    assert total <= (q + 1) ** 2 // 4
    assert 2 * gamma >= q + 2
    assert 2 * total <= gamma * q
    supports = sum(depth == 1 for depth in depths.values())
    slack = gamma * q - centers * total
    assert slack >= 0
    assert (slack == 0) == (q % 4 == 2 and supports == 2)
    return slack == 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-n', type=int, default=16)
    args = parser.parse_args()
    rows = []
    for n in range(3, args.max_n + 1):
        count = tight = 0
        for tree in nx.nonisomorphic_trees(n):
            tight += check_tree(tree, n <= 9)
            count += 1
        rows.append({'n':n,'trees':count,'equal':tight})
    print(json.dumps({'orders':rows,'trees':sum(r['trees'] for r in rows),'equal':sum(r['equal'] for r in rows)},indent=2))
