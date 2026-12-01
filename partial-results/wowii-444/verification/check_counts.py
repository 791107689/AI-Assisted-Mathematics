"""Construct the graphs in the extremal note and count four-cliques directly."""
import argparse
from itertools import combinations, product


def build(m):
    p = list(range(m))
    q = list(range(m, 2*m))
    start = 2*m
    digits = [list(range(start+j*(m-1), start+(j+1)*(m-1))) for j in range(3)]
    core = 5*m-3
    adj = [set() for _ in range(core+m**3)]

    def connect(a, b):
        for u in a:
            for v in b:
                adj[u].add(v)
                adj[v].add(u)

    connect(p, q)
    connect(digits[0], [p[0], q[0]])
    connect(digits[1], p + [q[0]])
    connect(digits[2], p + q)
    for i, j, k in product(range(m), repeat=3):
        x = core+i+m*j+m*m*k
        connect([x], p+q+digits[0][:i]+digits[1][:j]+digits[2][:k])
    return core, adj


def four_clique_counts(adj):
    counts = [0]*len(adj)
    for u, neighbors in enumerate(adj):
        for v in neighbors:
            if v <= u:
                continue
            common = neighbors & adj[v]
            for w in common:
                if w <= v:
                    continue
                for x in common & adj[w]:
                    if x > w:
                        for a in (u, v, w, x):
                            counts[a] += 1
    return counts


def check(m):
    core, adj = build(m)
    seen = {0}
    stack = [0]
    while stack:
        new = adj[stack.pop()] - seen
        seen.update(new)
        stack.extend(new)
    assert len(seen) == len(adj)
    outside = set(range(core, len(adj)))
    assert all(adj[v].isdisjoint(outside) for v in outside)
    assert min(len(adj[v] & outside) for v in range(core)) >= m*m
    counts = four_clique_counts(adj)
    if m <= 3:
        brute = [0]*len(adj)
        for group in combinations(range(len(adj)), 4):
            if all(v in adj[u] for u, v in combinations(group, 2)):
                for vertex in group:
                    brute[vertex] += 1
        assert brute == counts
    assert counts[core:] == list(range(m**3))
    print(f"m={m}, vertices={len(adj)}, core={core}, distinct={len(set(counts))}, "
          f"external scores=0..{m**3-1}, certified shortfall >= {len(set(counts))//2-core}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-m", type=int, default=6)
    for m in range(2, parser.parse_args().max_m+1):
        check(m)
