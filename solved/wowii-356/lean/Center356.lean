import Mathlib

/-! The clique bound used after CenterGeometry356 proves that distinct centers are adjacent. -/

theorem tree_center_ncard_le_two_of_pairwise_adj
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hT : G.IsTree)
    (hpair : ∀ ⦃u v : V⦄, u ∈ G.center → v ∈ G.center → u ≠ v → G.Adj u v) :
    G.center.ncard ≤ 2 := by
  classical
  have hc : G.IsClique G.center := by
    intro u hu v hv huv
    exact hpair hu hv huv
  have hfin : G.center.Finite := Set.toFinite _
  have hcfin : G.IsClique (G.center.toFinset : Finset V) := by
    simpa using hc
  simpa [Set.ncard_eq_toFinset_card G.center hfin] using
    (hcfin.card_le_of_colorable hT.colorable_two)

#print axioms tree_center_ncard_le_two_of_pairwise_adj
