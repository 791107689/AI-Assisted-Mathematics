"""Check an explicit isomorphism from the earlier public witness to witness.json.

Source of the parent edges: vjdad4m/maths, graffiti-354/Counterexample354.lean,
definition Graffiti354.parent. Vertex 0 is the root.
"""
import json
from pathlib import Path

parent = [0, 0, 0, 0, 3, 4, 5, 6, 5, 3, 9, 10, 11, 10,
          1, 14, 15, 16, 17, 16, 14, 20, 21, 22, 21,
          1, 25, 26, 27, 28, 27, 25, 31, 32, 33, 32]
image = [34, 19, 35, 4, 3, 2, 1, 0, 9, 5, 6, 7, 8, 10, 22, 20,
         17, 13, 11, 15, 24, 28, 31, 33, 27, 23, 21, 18, 14, 12,
         16, 25, 29, 30, 32, 26]
witness = json.loads(Path(__file__).with_name("witness.json").read_text())
assert sorted(image) == list(range(witness["n"]))
edges = {tuple(sorted((image[v], image[parent[v]]))) for v in range(1, len(parent))}
assert edges == {tuple(edge) for edge in witness["edges"]}
print("The bijection carries all 35 earlier witness edges onto the released witness.")
