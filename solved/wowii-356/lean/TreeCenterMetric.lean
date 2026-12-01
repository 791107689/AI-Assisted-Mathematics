import Mathlib

/-! Basic tree-path metric facts needed for a proof of the two-center theorem. -/

namespace SimpleGraph

theorem IsTree.length_eq_dist_of_isPath
    {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    p.length = G.dist u v := by
  obtain ⟨q, hq, hqdist⟩ := (hT.connected u v).exists_path_of_dist
  have hpq : p = q := Subtype.mk.inj (hT.isAcyclic.subsingleton_path u v |>.elim ⟨p, hp⟩ ⟨q, hq⟩)
  exact hpq ▸ hqdist

theorem IsTree.dist_add_dist_of_mem_path
    {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v w : V} (p : G.Walk u v) (hp : p.IsPath)
    (hw : w ∈ p.support) :
    G.dist u w + G.dist w v = G.dist u v := by
  classical
  have hdist := hT.length_eq_dist_of_isPath p hp
  have hleft := length_eq_dist_of_subwalk hdist (p.isSubwalk_takeUntil hw)
  have hright := length_eq_dist_of_subwalk hdist (p.isSubwalk_dropUntil hw)
  calc
    G.dist u w + G.dist w v = (p.takeUntil w hw).length + (p.dropUntil w hw).length := by rw [hleft, hright]
    _ = p.length := by
      rw [← Walk.length_append]
      exact congrArg Walk.length (p.take_spec hw)
    _ = G.dist u v := hdist

/-- A vertex whose distance to `v` is one more than its distance to
`u` lies on the `u` side of the bridge `u-v`. -/
theorem IsTree.reachable_delete_edge_of_dist
    {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v x : V} (huv : G.Adj u v)
    (hx : G.dist x v = G.dist x u + 1) :
    (G.deleteEdges {s(u, v)}).Reachable x u := by
  classical
  obtain ⟨p, hp, _⟩ := (hT.connected x u).exists_path_of_dist
  rw [reachable_deleteEdges_iff_exists_walk]
  refine ⟨p, ?_⟩
  intro he
  have hv : v ∈ p.support := p.snd_mem_support_of_mem_edges he
  have hd := hT.dist_add_dist_of_mem_path p hp hv
  have huvone : G.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
  omega

/-- Opposite sides of a tree edge force every connecting walk to use it. -/
theorem IsTree.edge_mem_walk_of_opposite_dist
    {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v x y : V} (huv : G.Adj u v)
    (hx : G.dist x v = G.dist x u + 1)
    (hy : G.dist y u = G.dist y v + 1)
    (p : G.Walk x y) : s(u, v) ∈ p.edges := by
  let H := G.deleteEdges {s(u, v)}
  have hxu : H.Reachable x u := hT.reachable_delete_edge_of_dist huv hx
  have hyv : H.Reachable y v :=
    by simpa [H, Sym2.eq_swap] using
      (hT.reachable_delete_edge_of_dist huv.symm hy)
  have hbridge : ¬H.Reachable u v :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
  by_contra hp
  have hxy : H.Reachable x y :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hp⟩
  exact hbridge (hxu.symm.trans (hxy.trans hyv))

/-- Distances between the opposite sides of a tree edge split at that edge. -/
theorem IsTree.dist_cross_edge
    {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v x y : V} (huv : G.Adj u v)
    (hx : G.dist x v = G.dist x u + 1)
    (hy : G.dist y u = G.dist y v + 1) :
    G.dist x y = G.dist x u + 1 + G.dist v y := by
  obtain ⟨p, hp, _⟩ := (hT.connected x y).exists_path_of_dist
  have he := hT.edge_mem_walk_of_opposite_dist huv hx hy p
  have hu : u ∈ p.support := p.fst_mem_support_of_mem_edges he
  have hv : v ∈ p.support := p.snd_mem_support_of_mem_edges he
  have hdu := hT.dist_add_dist_of_mem_path p hp hu
  have hdv := hT.dist_add_dist_of_mem_path p hp hv
  omega

#print axioms IsTree.length_eq_dist_of_isPath
#print axioms IsTree.dist_add_dist_of_mem_path
#print axioms IsTree.reachable_delete_edge_of_dist
#print axioms IsTree.edge_mem_walk_of_opposite_dist
#print axioms IsTree.dist_cross_edge

end SimpleGraph
