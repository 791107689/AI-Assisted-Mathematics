import TreeCenterMetric
import Center356

/-! Metric geometry of two hypothetical tree centers. The bridge argument is
kept as a separate parameter so that it can be supplied by TreeCenterMetric. -/

namespace SimpleGraph

theorem not_both_centers_of_uniform_improvement
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (x y m : V)
    (himprove : ∀ w : V,
      G.dist m w + 1 ≤ max (G.dist x w) (G.dist y w)) :
    ¬ (x ∈ G.center ∧ y ∈ G.center) := by
  intro ⟨hx,hy⟩
  obtain ⟨w,hw⟩ := G.exists_edist_eq_eccent_of_finite m
  have hmw : ((G.dist m w : ℕ) : ℕ∞) = G.eccent m := by
    rw [(hconn m w).coe_dist_eq_edist, hw]
  have hxr : ((G.dist x w : ℕ) : ℕ∞) ≤ G.radius := by
    rw [(hconn x w).coe_dist_eq_edist]
    exact (G.edist_le_eccent).trans (by simpa only [mem_center_iff] using hx.le)
  have hyr : ((G.dist y w : ℕ) : ℕ∞) ≤ G.radius := by
    rw [(hconn y w).coe_dist_eq_edist]
    exact (G.edist_le_eccent).trans (by simpa only [mem_center_iff] using hy.le)
  have hmr : ((G.dist m w + 1 : ℕ) : ℕ∞) ≤ G.radius := by
    have him := himprove w
    rcases le_total (G.dist x w) (G.dist y w) with hxy | hyx
    · rw [max_eq_right hxy] at him
      exact (ENat.natCast_le_natCast.mpr him).trans hyr
    · rw [max_eq_left hyx] at him
      exact (ENat.natCast_le_natCast.mpr him).trans hxr
  have hrad : G.radius ≤ G.eccent m := G.radius_le_eccent
  have hcontra : ((G.dist m w + 1 : ℕ) : ℕ∞) ≤ (G.dist m w : ℕ∞) := by
    exact hmr.trans (hmw ▸ hrad)
  have hcontra' : G.dist m w + 1 ≤ G.dist m w :=
    ENat.natCast_le_natCast.mp (by simpa using hcontra)
  omega

theorem not_both_centers_of_first_neighbor_split
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (x y m : V)
    (hd : 2 ≤ G.dist x y)
    (hsplit : ∀ w : V,
      G.dist m w + 1 = G.dist x w ∨
      (G.dist y w = G.dist y x + G.dist x w ∧
       G.dist m w = G.dist x w + 1)) :
    ¬ (x ∈ G.center ∧ y ∈ G.center) := by
  apply not_both_centers_of_uniform_improvement hconn x y m
  intro w
  rcases hsplit w with hA | ⟨hB,hC⟩
  · exact hA.le.trans (le_max_left _ _)
  · have hdist : 2 ≤ G.dist y x := by simpa only [G.dist_comm] using hd
    have h : G.dist m w + 1 ≤ G.dist y w := by omega
    exact h.trans (le_max_right _ _)

/-- The geometry lemma packaged as the pairwise adjacency property required
by the existing clique bound on a tree's center. -/
theorem IsTree.centers_pairwise_adj_of_first_neighbor_split
    {V : Type*} [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    (hsplitExists : ∀ x y : V, 2 ≤ G.dist x y →
      ∃ m : V, ∀ w : V,
        G.dist m w + 1 = G.dist x w ∨
        (G.dist y w = G.dist y x + G.dist x w ∧
         G.dist m w = G.dist x w + 1))
    {x y : V} (hx : x ∈ G.center) (hy : y ∈ G.center)
    (hne : x ≠ y) : G.Adj x y := by
  by_contra hnadj
  have hd : 2 ≤ G.dist x y := by
    have := hT.connected.one_lt_dist_of_ne_of_not_adj hne hnadj
    omega
  obtain ⟨m,hm⟩ := hsplitExists x y hd
  exact (not_both_centers_of_first_neighbor_split hT.connected x y m hd hm) ⟨hx,hy⟩

theorem IsTree.centers_pairwise_adj
    {V : Type*} [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    {x y : V} (hx : x ∈ G.center) (hy : y ∈ G.center)
    (hne : x ≠ y) : G.Adj x y := by
  by_contra hnadj
  have hd : 2 ≤ G.dist x y := by
    have := hT.connected.one_lt_dist_of_ne_of_not_adj hne hnadj
    omega
  obtain ⟨p,hp,hplen⟩ := (hT.connected x y).exists_path_of_dist
  have hpos : 0 < p.length := by omega
  have hnotnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr hpos
  let m := p.snd
  have hadj : G.Adj x m := p.adj_snd hnotnil
  have hmPath : m ∈ p.support := p.getVert_mem_support 1
  have hdistPath := hT.dist_add_dist_of_mem_path p hp hmPath
  have hxm : G.dist x m = 1 := dist_eq_one_iff_adj.mpr hadj
  have hfirst : G.dist y x = G.dist y m + 1 := by
    have hdyx : G.dist y x = G.dist x y := G.dist_comm
    have hdym : G.dist y m = G.dist m y := G.dist_comm
    omega
  have hsplit (w : V) :
      G.dist m w + 1 = G.dist x w ∨
      (G.dist y w = G.dist y x + G.dist x w ∧
       G.dist m w = G.dist x w + 1) := by
    rcases hT.dist_eq_dist_add_one_of_adj w hadj with hA | hB
    · left
      have hmw : G.dist m w = G.dist w m := G.dist_comm
      have hxw : G.dist x w = G.dist w x := G.dist_comm
      omega
    · right
      have hcross := hT.dist_cross_edge hadj.symm hfirst hB
      constructor
      · omega
      · have hmw : G.dist m w = G.dist w m := G.dist_comm
        have hxw : G.dist x w = G.dist w x := G.dist_comm
        omega
  exact (not_both_centers_of_first_neighbor_split hT.connected x y m hd hsplit) ⟨hx,hy⟩

theorem IsTree.center_ncard_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree) :
    G.center.ncard ≤ 2 :=
  tree_center_ncard_le_two_of_pairwise_adj G hT
    (fun {u v} hu hv hne => hT.centers_pairwise_adj hu hv hne)

#print axioms not_both_centers_of_uniform_improvement
#print axioms not_both_centers_of_first_neighbor_split
#print axioms IsTree.centers_pairwise_adj_of_first_neighbor_split
#print axioms IsTree.centers_pairwise_adj
#print axioms IsTree.center_ncard_le_two

end SimpleGraph
