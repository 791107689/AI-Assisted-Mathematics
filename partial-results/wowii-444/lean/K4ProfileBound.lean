import Mathlib

/-! A universal bound on the number of distinct vertex-incident K4 counts in
terms of a dissociation deletion set. -/

namespace K4Profile

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The literal number of 4-cliques containing a vertex. -/
def incidentK4Count (v : V) : ℕ :=
  ((G.cliqueFinset 4).filter (fun s => v ∈ s)).card

/-- The number of distinct incident-K4 counts, as in WOWII 444. -/
def distinctK4Counts : ℕ :=
  (univ.image (incidentK4Count G)).card

theorem incidentK4Count_le_choose_degree (v : V) :
    incidentK4Count G v ≤ (G.neighborFinset v).card.choose 3 := by
  let A := (G.cliqueFinset 4).filter (fun s => v ∈ s)
  let P := (G.neighborFinset v).powersetCard 3
  have hmap : Set.MapsTo (fun s : Finset V => s.erase v) (A : Set (Finset V)) P := by
    intro s hs
    have hcl : G.IsNClique 4 s := G.mem_cliqueFinset_iff.mp (mem_filter.mp hs).1
    have hv : v ∈ s := (mem_filter.mp hs).2
    apply mem_powersetCard.mpr
    constructor
    · intro w hw
      have hws : w ∈ s := mem_of_mem_erase hw
      have hne : v ≠ w := by
        intro h
        subst w
        simp at hw
      exact (G.mem_neighborFinset v w).mpr (hcl.1 hv hws hne)
    · have hc : s.card = 4 := hcl.2
      simp [card_erase_of_mem hv, hc]
  have hinj : (A : Set (Finset V)).InjOn (fun s => s.erase v) := by
    intro s hs t ht h
    have hvS : v ∈ s := (mem_filter.mp hs).2
    have hvT : v ∈ t := (mem_filter.mp ht).2
    calc
      s = insert v (s.erase v) := (insert_erase hvS).symm
      _ = insert v (t.erase v) := congrArg (insert v) h
      _ = t := insert_erase hvT
  have hc := Finset.card_le_card_of_injOn (fun s : Finset V => s.erase v) hmap hinj
  simpa [incidentK4Count, A, P, card_powersetCard] using hc

#print axioms incidentK4Count_le_choose_degree

/-- A vertex set induces maximum degree at most one. -/
def IsDissociationSet (S : Finset V) : Prop :=
  ∀ v ∈ S, ((G.neighborFinset v) ∩ S).card ≤ 1

theorem neighbor_card_le_complement_add_one
    (S : Finset V) (hS : IsDissociationSet G S)
    (v : V) (hv : v ∈ S) :
    (G.neighborFinset v).card ≤ (univ \ S).card + 1 := by
  have hout : ((G.neighborFinset v) \ S).card ≤ (univ \ S).card := by
    apply card_le_card
    intro w hw
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩
  have hin := hS v hv
  have hpart := card_inter_add_card_sdiff (G.neighborFinset v) S
  omega

theorem distinctK4Counts_le_of_dissociation
    (S : Finset V) (hS : IsDissociationSet G S) :
    distinctK4Counts G ≤
      (univ \ S).card + 1 + (((univ \ S).card + 1).choose 3) := by
  let B : Finset V := univ \ S
  let b := B.card
  let M := (b + 1).choose 3
  let f := incidentK4Count G
  have hcount (v : V) (hv : v ∈ S) : f v ≤ M := by
    apply (incidentK4Count_le_choose_degree G v).trans
    exact Nat.choose_le_choose 3 (neighbor_card_le_complement_add_one G S hS v hv)
  have hsmall : (S.image f).card ≤ M + 1 := by
    have hsub : S.image f ⊆ range (M + 1) := by
      intro q hq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
      exact mem_range.mpr (Nat.lt_succ_of_le (hcount v hv))
    exact (card_le_card hsub).trans (by simp)
  have hbig : (B.image f).card ≤ b := card_image_le
  have hcover : S ∪ B = univ := by
    ext v
    simp [B]
  have hsplit : distinctK4Counts G = (S.image f ∪ B.image f).card := by
    simp only [distinctK4Counts, ← image_union, hcover, f]
  rw [hsplit]
  have hbound := card_union_le (S.image f) (B.image f)
  dsimp [M, b, B] at *
  omega

/-- The maximum cardinality of a vertex set inducing maximum degree at most one. -/
noncomputable def alphaTwo : ℕ := by
  classical
  exact ((univ : Finset V).powerset.filter (IsDissociationSet G)).sup Finset.card

theorem exists_max_dissociation :
    ∃ S : Finset V, IsDissociationSet G S ∧ S.card = alphaTwo G := by
  classical
  let F : Finset (Finset V) :=
    (univ : Finset V).powerset.filter (IsDissociationSet G)
  have hne : F.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [F, IsDissociationSet]
  obtain ⟨S,hS,hmax⟩ := F.exists_mem_eq_sup hne Finset.card
  exact ⟨S, (mem_filter.mp hS).2, hmax.symm⟩

/-- A bound expressed using the actual 2-independence number. -/
theorem distinctK4Counts_le_alphaTwo :
    distinctK4Counts G ≤
      (Fintype.card V - alphaTwo G) + 1 +
        ((Fintype.card V - alphaTwo G + 1).choose 3) := by
  obtain ⟨S,hS,hsize⟩ := exists_max_dissociation G
  have hcompl : (univ \ S).card = Fintype.card V - alphaTwo G := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, hsize]
  simpa only [hcompl] using distinctK4Counts_le_of_dissociation G S hS

#print axioms neighbor_card_le_complement_add_one
#print axioms distinctK4Counts_le_of_dissociation
#print axioms distinctK4Counts_le_alphaTwo

end K4Profile
