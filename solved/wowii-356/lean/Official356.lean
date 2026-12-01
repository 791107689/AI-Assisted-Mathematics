import Strong356
import CenterGeometry356

namespace WoW356
open Finset SimpleGraph WoW356Layers
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def positiveDepthVertices : Finset V :=
  univ.filter (fun v => 0 < leafDepth G v)

/-- WOWII definition 109: include only positive distances to the set of leaves. -/
noncomputable def averageDistanceFromLeaves : ℝ :=
  (∑ v ∈ positiveDepthVertices G, leafDepth G v : ℕ) /
    ((positiveDepthVertices G).card : ℝ)

omit [DecidableEq V] in
theorem positiveDepthVertices_eq [Nontrivial V] (hT : G.IsTree) :
    positiveDepthVertices G = nonleaves G := by
  ext v
  simp only [positiveDepthVertices, nonleaves, mem_filter, mem_univ, true_and]
  exact depth_pos_iff G hT v

theorem denominator_positive (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    0 < (positiveDepthVertices G).card := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [positiveDepthVertices_eq G hT]
  by_contra! hz
  have hone (v : V) : G.degree v = 1 := by
    have hlo := G.minDegree_le_degree v
    rw [hT.minDegree_eq_one_of_nontrivial] at hlo
    by_contra hn1
    have hm : v ∈ nonleaves G := Finset.mem_filter.mpr ⟨mem_univ _,by omega⟩
    have := Finset.card_pos.mpr ⟨v,hm⟩
    omega
  have hd := G.sum_degrees_eq_twice_card_edges
  simp [hone] at hd
  have hcount := hT.card_edgeFinset
  omega

theorem wowii356 (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    (totalDominationNumber G : ℝ) ≥ (G.center.ncard : ℝ) * averageDistanceFromLeaves G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have havg : averageDistanceFromLeaves G = meanPositiveLeafDistance G := by
    simp only [averageDistanceFromLeaves, positiveDepthVertices_eq G hT, meanPositiveLeafDistance]
  rw [havg]
  have hnonneg : 0 ≤ meanPositiveLeafDistance G := by
    unfold meanPositiveLeafDistance
    positivity
  have hc : G.center.ncard ≤ 2 := hT.center_ncard_le_two
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hnonneg).trans
    (nearest_leaf_quotient G hT)

#print axioms denominator_positive
#print axioms wowii356
end WoW356
