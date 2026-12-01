import TreeLayers356
import Core356

namespace WoW356
open Finset SimpleGraph WoW356Layers
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nonleaves : Finset V := univ.filter (fun v => 2 ≤ G.degree v)
def totalDominates (D : Finset V) := ∀ v, ∃ u ∈ D, G.Adj u v
noncomputable def totalDominationNumber := sInf {k : ℕ | ∃ D : Finset V, totalDominates G D ∧ D.card = k}

theorem two_depth_sum_le [Nontrivial V] (hT : G.IsTree) (D : Finset V)
    (hd : totalDominates G D) :
    2 * (∑ v ∈ nonleaves G, leafDepth G v) ≤ D.card * (nonleaves G).card := by
  classical
  let Q := nonleaves G
  by_cases hQ : Q.Nonempty
  · obtain ⟨x,hx,hmax⟩ := Q.exists_max_image (leafDepth G) hQ
    have pos (v : V) (hv : v ∈ Q) : 0 < leafDepth G v :=
      (depth_pos_iff G hT v).2 (Finset.mem_filter.mp hv).2
    have hrange (v : V) (hv : v ∈ Q) := And.intro (pos v hv) (hmax v hv)
    have lower (j : ℕ) (hj : 1 ≤ j) (hjx : j < leafDepth G x) :
        2 ≤ (Q.filter (fun v => leafDepth G v = j)).card := by
      have h := tree_two_at_leaf_depth G hT j ⟨x,hjx⟩
      apply h.trans
      apply Finset.card_le_card
      intro w hw
      have he := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (depth_pos_iff G hT w).mp (by omega)⟩, he⟩
    have htop : 0 < (Q.filter (fun v => leafDepth G v = leafDepth G x)).card :=
      Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨hq,hA⟩ := finset_level_count_bounds Q _ _ (pos x hx) hrange lower htop
    have hγ := tree_total_domination_nonleaves_bound G hT D hd
    exact depth_count_algebra _ _ _ _ (pos x hx) hq hA hγ
  · have he : nonleaves G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
    simp [he]

theorem nearest_leaf_bound [Nontrivial V] (hT : G.IsTree) :
    2 * (∑ v ∈ nonleaves G, leafDepth G v) ≤ totalDominationNumber G * (nonleaves G).card := by
  classical
  have hu : totalDominates G univ := by
    intro v
    have hpos := G.minDegree_le_degree v
    rw [hT.minDegree_eq_one_of_nontrivial] at hpos
    obtain ⟨u,hvu⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
    exact ⟨u,mem_univ _,hvu.symm⟩
  obtain ⟨D,hd,he⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ D : Finset V, totalDominates G D ∧ D.card = k})
    ⟨univ.card,univ,hu,rfl⟩
  change D.card = totalDominationNumber G at he
  simpa [← he] using two_depth_sum_le G hT D hd

#print axioms nearest_leaf_bound

noncomputable def meanPositiveLeafDistance : ℝ :=
  (∑ v ∈ nonleaves G, leafDepth G v : ℕ) / ((nonleaves G).card : ℝ)

theorem nearest_leaf_quotient [Nontrivial V] (hT : G.IsTree) :
    2 * meanPositiveLeafDistance G ≤ (totalDominationNumber G : ℝ) := by
  unfold meanPositiveLeafDistance
  by_cases h : (nonleaves G).card = 0
  · simp [h]
  · have hp : (0 : ℝ) < (nonleaves G).card := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast nearest_leaf_bound G hT

#print axioms nearest_leaf_quotient
end WoW356
