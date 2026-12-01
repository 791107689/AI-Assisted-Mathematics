import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace WoW356Layers
open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any positive level below a deeper vertex contains two vertices, whenever
the depth changes by at most one per edge and positive-depth vertices are internal. -/
theorem two_at_level (hG : G.IsAcyclic) (f : V → ℕ)
    (lip : ∀ u v, G.Adj u v → f u ≤ f v + 1)
    (internal : ∀ v, 0 < f v → 2 ≤ G.degree v)
    (j : ℕ) (deeper : ∃ x, j < f x) :
    2 ≤ (univ.filter (fun v => f v = j)).card := by
  classical
  obtain ⟨x,hx⟩ := deeper
  let U : Set V := {v | j < f v ∨ ∃ w, j < f w ∧ G.Adj v w}
  let F := G.induce U
  have : Nonempty U := ⟨⟨x,Or.inl hx⟩⟩
  have hedge := (hG.induce U).ncard_edgeSet_add_one_le_card
  change F.edgeSet.ncard + 1 ≤ Nat.card U at hedge
  rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] at hedge
  have hsum := F.sum_degrees_eq_twice_card_edges
  have bound (v : U) : 2 ≤ F.degree v + (if f v.val = j then 1 else 0) := by
    by_cases hd : j < f v.val
    · have hn : G.neighborSet v.val ⊆ U := by
        intro w hw
        exact Or.inr ⟨v.val, hd, ((G.mem_neighborSet _ _).mp hw).symm⟩
      have eqdeg : F.degree v = G.degree v.val :=
        SimpleGraph.degree_induce_of_neighborSet_subset hn
      have := internal v.val (by omega)
      omega
    · obtain hp | ⟨w,hw,hadj⟩ := v.property
      · contradiction
      · have := lip w v.val hadj.symm
        have he : f v.val = j := by omega
        have hpos : 0 < F.degree v := (F.degree_pos_iff_exists_adj v).2
          ⟨⟨w,Or.inl hw⟩,hadj⟩
        simp [he]
        omega
  have hs := Finset.sum_le_sum (s := (univ : Finset U)) (fun v _ => bound v)
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_boole] at hs
  have hc : (univ.filter (fun v : U => f v.val = j)).card ≤
      (univ.filter (fun v : V => f v = j)).card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro a ha
      simpa using ha
    · exact Subtype.val_injective.injOn
  change F.edgeFinset.card + 1 ≤ Fintype.card U at hedge
  change Fintype.card U * 2 ≤ (∑ v : U, F.degree v) +
    (univ.filter (fun v : U => f v.val = j)).card at hs
  omega

#print axioms two_at_level

/-- Ordinary graph distance to the closest vertex of degree one. -/
noncomputable def leafDepth (v : V) : ℕ :=
  sInf {k : ℕ | ∃ l : V, G.degree l = 1 ∧ G.dist l v = k}

theorem depth_attained [Nontrivial V] (hT : G.IsTree) (v : V) :
    ∃ l : V, G.degree l = 1 ∧ G.dist l v = leafDepth G v := by
  obtain ⟨w,hw⟩ := hT.exists_vert_degree_one_of_nontrivial
  exact Nat.sInf_mem (s := {k : ℕ | ∃ l : V, G.degree l = 1 ∧ G.dist l v = k})
    ⟨G.dist w v,w,hw,rfl⟩

theorem depth_le (v l : V) (hl : G.degree l = 1) : leafDepth G v ≤ G.dist l v :=
  Nat.sInf_le (s := {k : ℕ | ∃ w : V, G.degree w = 1 ∧ G.dist w v = k}) ⟨l, hl, rfl⟩

theorem depth_lip [Nontrivial V] (hT : G.IsTree) (u v : V) (ha : G.Adj u v) :
    leafDepth G u ≤ leafDepth G v + 1 := by
  obtain ⟨l,hl,he⟩ := depth_attained G hT v
  have hb := depth_le G u l hl
  have hc := ha.symm.diff_dist_adj (u := l)
  omega

theorem depth_zero_iff [Nontrivial V] (hT : G.IsTree) (v : V) :
    leafDepth G v = 0 ↔ G.degree v = 1 := by
  constructor
  · intro h
    obtain ⟨l,hl,he⟩ := depth_attained G hT v
    have heq : l = v := hT.connected.dist_eq_zero_iff.mp (he.trans h)
    exact heq ▸ hl
  · intro h
    simpa using depth_le G v v h

theorem depth_pos_iff [Nontrivial V] (hT : G.IsTree) (v : V) :
    0 < leafDepth G v ↔ 2 ≤ G.degree v := by
  have h := depth_zero_iff G hT v
  have hmin := G.minDegree_le_degree v
  rw [hT.minDegree_eq_one_of_nontrivial] at hmin
  omega

theorem tree_two_at_leaf_depth [Nontrivial V] (hT : G.IsTree)
    (j : ℕ) (deeper : ∃ x, j < leafDepth G x) :
    2 ≤ (univ.filter (fun v => leafDepth G v = j)).card :=
  two_at_level G hT.isAcyclic _ (depth_lip G hT)
    (fun v => (depth_pos_iff G hT v).mp) j deeper

#print axioms tree_two_at_leaf_depth
end WoW356Layers
