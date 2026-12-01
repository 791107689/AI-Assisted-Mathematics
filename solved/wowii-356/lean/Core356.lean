import Mathlib

set_option maxHeartbeats 0

/- The final numerical step of the proposed WOWII 356 argument. The
   combinatorial hypotheses are kept explicit. -/

theorem depth_count_algebra
    (q H A γ : ℕ)
    (hH : 1 ≤ H)
    (hq : 2 * H ≤ q + 1)
    (hA : A + H * (H - 1) ≤ q * H)
    (hγ : q + 2 ≤ 2 * γ) :
    2 * A ≤ γ * q := by
  have hsub : H - 1 + 1 = H := Nat.sub_add_cancel hH
  by_cases hsplit : 2 * H ≤ q
  · have hsquare : 0 ≤ ((q : ℤ) - 2 * H) ^ 2 := sq_nonneg _
    nlinarith
  · have heq : q + 1 = 2 * H := by omega
    have hgamma : H + 1 ≤ γ := by omega
    nlinarith

/-- Every total dominating set covers the vertices by its open neighborhoods. -/
theorem card_le_sum_degrees_of_totalDominating
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V)
    (hD : ∀ v : V, ∃ u ∈ D, G.Adj u v) :
    Fintype.card V ≤ ∑ u ∈ D, G.degree u := by
  let U : Finset V := D.biUnion (fun u => G.neighborFinset u)
  have hU : U = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨u, hu, huv⟩ := hD v
    exact Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr huv⟩
  calc
    Fintype.card V = U.card := by simp [hU]
    _ ≤ ∑ u ∈ D, (G.neighborFinset u).card := Finset.card_biUnion_le
    _ = ∑ u ∈ D, G.degree u := by simp [G.card_neighborFinset_eq_degree]

/-- The degree-sum counting step, isolated from graph-specific facts. A tree
    supplies `hsum` by the handshaking lemma and its edge count. -/
theorem degree_count_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ) (D : Finset V)
    (hpositive : ∀ v, 1 ≤ f v)
    (hsum : (∑ v : V, f v) + 2 = 2 * Fintype.card V)
    (hcover : Fintype.card V ≤ ∑ v ∈ D, f v) :
    (Finset.univ.filter (fun v => 2 ≤ f v)).card + 2 ≤ 2 * D.card := by
  let R : Finset V := Finset.univ \ D
  let Q : Finset V := Finset.univ.filter (fun v => 2 ≤ f v)
  have hpart : (∑ v ∈ R, f v) + (∑ v ∈ D, f v) = ∑ v : V, f v := by
    exact Finset.sum_sdiff (Finset.subset_univ D)
  have hcard : R.card + D.card = Fintype.card V := by
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  have hR : R.card + (R.filter (fun v => 2 ≤ f v)).card ≤ ∑ v ∈ R, f v := by
    calc
      R.card + (R.filter (fun v => 2 ≤ f v)).card =
          ∑ v ∈ R, (1 + if 2 ≤ f v then 1 else 0) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_one, Finset.card_filter]
            rfl
      _ ≤ ∑ v ∈ R, f v := by
        apply Finset.sum_le_sum
        intro v hv
        have hvpos := hpositive v
        by_cases h : 2 ≤ f v <;> simp [h] <;> omega
  have hQ : Q.card ≤ (R.filter (fun v => 2 ≤ f v)).card + D.card := by
    have hsubset : Q ⊆ (R.filter (fun v => 2 ≤ f v)) ∪ D := by
      intro v hv
      by_cases hd : v ∈ D
      · exact Finset.mem_union.mpr (Or.inr hd)
      · apply Finset.mem_union.mpr
        left
        change v ∈ (Finset.univ \ D).filter (fun v => 2 ≤ f v)
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨hd, (Finset.mem_filter.mp hv).2⟩
    exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
  change Q.card + 2 ≤ 2 * D.card
  omega

/-- If every level from 1 through H has at least two vertices, the total
    number of vertices in those levels is at least 2H. -/
theorem level_count_all_two (c : ℕ → ℕ) (H : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ H → 2 ≤ c j) :
    2 * H ≤ ∑ j ∈ Finset.Icc 1 H, c j := by
  calc
    2 * H = ∑ _j ∈ Finset.Icc 1 H, (2 : ℕ) := by
      simp [Nat.card_Icc, Nat.mul_comm]
    _ ≤ ∑ j ∈ Finset.Icc 1 H, c j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact h j hj'.1 hj'.2

/-- Pure layer-count arithmetic: all positive layers below the deepest
    contain at least two vertices and the deepest contains at least one. -/
theorem level_count_bounds (c : ℕ → ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hlower : ∀ j, 1 ≤ j → j < H → 2 ≤ c j)
    (htop : 1 ≤ c H) :
    2 * H ≤ (∑ j ∈ Finset.Icc 1 H, c j) + 1 ∧
    (∑ j ∈ Finset.Icc 1 H, j * c j) + H * (H - 1) ≤
      (∑ j ∈ Finset.Icc 1 H, c j) * H := by
  induction H with
  | zero => omega
  | succ h ih =>
    by_cases hh : h = 0
    · subst h
      simp at *
      omega
    · have hpos : 1 ≤ h := by omega
      have hlowOld : ∀ j, 1 ≤ j → j < h → 2 ≤ c j := by
        intro j hj hjh
        exact hlower j hj (by omega)
      have htopOld : 1 ≤ c h := by
        have := hlower h hpos (by omega)
        omega
      obtain ⟨hqOld, hAOld⟩ := ih hpos hlowOld htopOld
      have hqStrong : 2 * h ≤ ∑ j ∈ Finset.Icc 1 h, c j := by
        apply level_count_all_two c h
        intro j hj hjle
        exact hlower j hj (by omega)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ h + 1) c,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ h + 1) (fun j => j * c j)]
      have hm1 : h - 1 + 1 = h := Nat.sub_add_cancel hpos
      have hnext : h + 1 - 1 = h := by omega
      rw [hnext]
      constructor <;> nlinarith

/-- The preceding sequence inequality applied to actual finite depth layers. -/
theorem finset_level_count_bounds
    {V : Type*} [DecidableEq V]
    (Q : Finset V) (depth : V → ℕ) (H : ℕ)
    (hH : 1 ≤ H)
    (hrange : ∀ v ∈ Q, 1 ≤ depth v ∧ depth v ≤ H)
    (hlower : ∀ j, 1 ≤ j → j < H →
      2 ≤ (Q.filter (fun v => depth v = j)).card)
    (htop : 1 ≤ (Q.filter (fun v => depth v = H)).card) :
    2 * H ≤ Q.card + 1 ∧
    (∑ v ∈ Q, depth v) + H * (H - 1) ≤ Q.card * H := by
  let c : ℕ → ℕ := fun j => (Q.filter (fun v => depth v = j)).card
  have hmap : ∀ v ∈ Q, depth v ∈ Finset.Icc 1 H := by
    intro v hv
    exact Finset.mem_Icc.mpr (hrange v hv)
  have hq : Q.card = ∑ j ∈ Finset.Icc 1 H, c j := by
    exact Finset.card_eq_sum_card_fiberwise hmap
  have hA : (∑ v ∈ Q, depth v) =
      ∑ j ∈ Finset.Icc 1 H, j * c j := by
    calc
      (∑ v ∈ Q, depth v) =
          ∑ j ∈ Finset.Icc 1 H,
            ∑ v ∈ Q with depth v = j, depth v :=
        (Finset.sum_fiberwise_of_maps_to hmap depth).symm
      _ = ∑ j ∈ Finset.Icc 1 H, j * c j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hconst : ∀ v ∈ Q.filter (fun v => depth v = j), depth v = j := by
          intro v hv
          exact (Finset.mem_filter.mp hv).2
        rw [Finset.sum_const_nat hconst]
        simp only [c]
        exact Nat.mul_comm _ _
  have hbounds := level_count_bounds c H hH (by exact hlower) (by exact htop)
  simpa only [← hq, ← hA] using hbounds

/-- The actual tree and total-domination lower bound used in WOWII 356. -/
theorem tree_total_domination_nonleaves_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTree : G.IsTree) (D : Finset V)
    (hD : ∀ v : V, ∃ u ∈ D, G.Adj u v) :
    (Finset.univ.filter (fun v => 2 ≤ G.degree v)).card + 2 ≤ 2 * D.card := by
  have hpositive : ∀ v, 1 ≤ G.degree v := by
    intro v
    obtain ⟨u, hu, huv⟩ := hD v
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  have hsum : (∑ v : V, G.degree v) + 2 = 2 * Fintype.card V := by
    have he := hTree.card_edgeFinset
    have hd := G.sum_degrees_eq_twice_card_edges
    omega
  exact degree_count_bound (fun v => G.degree v) D hpositive hsum
    (card_le_sum_degrees_of_totalDominating G D hD)

/-- The exact tree conclusion after the remaining distance-to-leaves
    layer property has been supplied. -/
theorem tree_depth_inequality_from_layer_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTree : G.IsTree) (D : Finset V)
    (hD : ∀ v : V, ∃ u ∈ D, G.Adj u v)
    (depth : V → ℕ) (H : ℕ)
    (hH : 1 ≤ H)
    (hrange : ∀ v ∈ Finset.univ.filter (fun v => 2 ≤ G.degree v),
      1 ≤ depth v ∧ depth v ≤ H)
    (hlower : ∀ j, 1 ≤ j → j < H →
      2 ≤ ((Finset.univ.filter (fun v => 2 ≤ G.degree v)).filter
        (fun v => depth v = j)).card)
    (htop : 1 ≤ ((Finset.univ.filter (fun v => 2 ≤ G.degree v)).filter
      (fun v => depth v = H)).card) :
    2 * (∑ v ∈ Finset.univ.filter (fun v => 2 ≤ G.degree v), depth v) ≤
      D.card * (Finset.univ.filter (fun v => 2 ≤ G.degree v)).card := by
  let Q : Finset V := Finset.univ.filter (fun v => 2 ≤ G.degree v)
  obtain ⟨hq, hA⟩ := finset_level_count_bounds Q depth H hH hrange hlower htop
  have hγ : Q.card + 2 ≤ 2 * D.card :=
    tree_total_domination_nonleaves_bound G hTree D hD
  exact depth_count_algebra Q.card H (∑ v ∈ Q, depth v) D.card hH hq hA hγ

#print axioms depth_count_algebra
#print axioms card_le_sum_degrees_of_totalDominating
#print axioms degree_count_bound
#print axioms level_count_all_two
#print axioms level_count_bounds
#print axioms finset_level_count_bounds
#print axioms tree_total_domination_nonleaves_bound
#print axioms tree_depth_inequality_from_layer_bounds
