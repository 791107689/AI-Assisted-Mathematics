import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Counterexample354_36

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev V354 := Fin 36

def directedEdge354 (u v : V354) : Prop :=
  edges354.any (fun e => e.1 == u.val && e.2 == v.val) = true

def graph354 : SimpleGraph V354 := SimpleGraph.fromRel directedEdge354

instance : DecidableRel directedEdge354 := fun u v => by
  unfold directedEdge354
  infer_instance

instance : DecidableRel graph354.Adj := fun u v => by
  unfold graph354 SimpleGraph.fromRel
  infer_instance

theorem graph354_edges : graph354.edgeFinset.card = 35 := by
  classical
  decide

theorem graph354_adj_iff (u v : V354) :
    graph354.Adj u v ↔ adj354 u.val v.val = true := by
  fin_cases u <;> fin_cases v <;> decide

theorem graph354_degree_eq (v : V354) : graph354.degree v = degree354 v.val := by
  fin_cases v <;> decide

theorem graph354_reachable_root (v : V354) : graph354.Reachable v 0 := by
  have h0 : graph354.Reachable (0 : V354) 0 := .refl _
  have h1 : graph354.Reachable (1 : V354) 0 :=
    (show graph354.Adj 1 0 by decide).reachable.trans h0
  have h2 : graph354.Reachable (2 : V354) 0 :=
    (show graph354.Adj 2 1 by decide).reachable.trans h1
  have h3 : graph354.Reachable (3 : V354) 0 :=
    (show graph354.Adj 3 2 by decide).reachable.trans h2
  have h9 : graph354.Reachable (9 : V354) 0 :=
    (show graph354.Adj 9 2 by decide).reachable.trans h2
  have h4 : graph354.Reachable (4 : V354) 0 :=
    (show graph354.Adj 4 3 by decide).reachable.trans h3
  have h5 : graph354.Reachable (5 : V354) 0 :=
    (show graph354.Adj 5 4 by decide).reachable.trans h4
  have h34 : graph354.Reachable (34 : V354) 0 :=
    (show graph354.Adj 34 4 by decide).reachable.trans h4
  have h6 : graph354.Reachable (6 : V354) 0 :=
    (show graph354.Adj 6 5 by decide).reachable.trans h5
  have h19 : graph354.Reachable (19 : V354) 0 :=
    (show graph354.Adj 19 34 by decide).reachable.trans h34
  have h35 : graph354.Reachable (35 : V354) 0 :=
    (show graph354.Adj 35 34 by decide).reachable.trans h34
  have h7 : graph354.Reachable (7 : V354) 0 :=
    (show graph354.Adj 7 6 by decide).reachable.trans h6
  have h10 : graph354.Reachable (10 : V354) 0 :=
    (show graph354.Adj 10 6 by decide).reachable.trans h6
  have h22 : graph354.Reachable (22 : V354) 0 :=
    (show graph354.Adj 22 19 by decide).reachable.trans h19
  have h23 : graph354.Reachable (23 : V354) 0 :=
    (show graph354.Adj 23 19 by decide).reachable.trans h19
  have h8 : graph354.Reachable (8 : V354) 0 :=
    (show graph354.Adj 8 7 by decide).reachable.trans h7
  have h20 : graph354.Reachable (20 : V354) 0 :=
    (show graph354.Adj 20 22 by decide).reachable.trans h22
  have h24 : graph354.Reachable (24 : V354) 0 :=
    (show graph354.Adj 24 22 by decide).reachable.trans h22
  have h21 : graph354.Reachable (21 : V354) 0 :=
    (show graph354.Adj 21 23 by decide).reachable.trans h23
  have h25 : graph354.Reachable (25 : V354) 0 :=
    (show graph354.Adj 25 23 by decide).reachable.trans h23
  have h17 : graph354.Reachable (17 : V354) 0 :=
    (show graph354.Adj 17 20 by decide).reachable.trans h20
  have h28 : graph354.Reachable (28 : V354) 0 :=
    (show graph354.Adj 28 24 by decide).reachable.trans h24
  have h18 : graph354.Reachable (18 : V354) 0 :=
    (show graph354.Adj 18 21 by decide).reachable.trans h21
  have h29 : graph354.Reachable (29 : V354) 0 :=
    (show graph354.Adj 29 25 by decide).reachable.trans h25
  have h13 : graph354.Reachable (13 : V354) 0 :=
    (show graph354.Adj 13 17 by decide).reachable.trans h17
  have h15 : graph354.Reachable (15 : V354) 0 :=
    (show graph354.Adj 15 17 by decide).reachable.trans h17
  have h27 : graph354.Reachable (27 : V354) 0 :=
    (show graph354.Adj 27 28 by decide).reachable.trans h28
  have h31 : graph354.Reachable (31 : V354) 0 :=
    (show graph354.Adj 31 28 by decide).reachable.trans h28
  have h14 : graph354.Reachable (14 : V354) 0 :=
    (show graph354.Adj 14 18 by decide).reachable.trans h18
  have h16 : graph354.Reachable (16 : V354) 0 :=
    (show graph354.Adj 16 18 by decide).reachable.trans h18
  have h26 : graph354.Reachable (26 : V354) 0 :=
    (show graph354.Adj 26 29 by decide).reachable.trans h29
  have h30 : graph354.Reachable (30 : V354) 0 :=
    (show graph354.Adj 30 29 by decide).reachable.trans h29
  have h11 : graph354.Reachable (11 : V354) 0 :=
    (show graph354.Adj 11 13 by decide).reachable.trans h13
  have h33 : graph354.Reachable (33 : V354) 0 :=
    (show graph354.Adj 33 31 by decide).reachable.trans h31
  have h12 : graph354.Reachable (12 : V354) 0 :=
    (show graph354.Adj 12 14 by decide).reachable.trans h14
  have h32 : graph354.Reachable (32 : V354) 0 :=
    (show graph354.Adj 32 30 by decide).reachable.trans h30
  fin_cases v <;> assumption

theorem graph354_connected : graph354.Connected :=
  graph354.connected_iff_exists_forall_reachable.mpr
    ⟨0, fun v => (graph354_reachable_root v).symm⟩

theorem graph354_isTree : graph354.IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨graph354_connected, by
      have hc : Nat.card graph354.edgeSet = 35 := by
        rw [Nat.card_eq_fintype_card]
        rw [← SimpleGraph.edgeFinset_card]
        exact graph354_edges
      rw [hc]
      simp only [Nat.card_fin]⟩

#print axioms graph354_isTree

def d2Set354 : Set V354 := {v | graph354.degree v = 2}
def openN354 : Set V354 := {v | ∃ u ∈ d2Set354, graph354.Adj u v}

instance : DecidablePred (· ∈ d2Set354) := fun v => by
  unfold d2Set354
  infer_instance

instance : DecidablePred (· ∈ openN354) := fun v => by
  unfold openN354
  infer_instance

theorem openN354_iff (v : V354) : v ∈ openN354 ↔ y354.contains v.val = true := by
  fin_cases v <;> decide

theorem openN354_card : Nat.card {v : V354 // v ∈ openN354} = 15 := by
  have h : openN354 = {v : V354 | y354.contains v.val = true} := by
    ext v
    exact openN354_iff v
  rw [h]
  rw [Nat.card_eq_fintype_card]
  decide

theorem openN354_no_edges (u v : V354)
    (hu : u ∈ openN354) (hv : v ∈ openN354) : ¬ graph354.Adj u v := by
  rw [openN354_iff] at hu hv
  have hcert := certificate_open_neighborhood_isolated
  have hu' : u.val ∈ y354 := by simpa using hu
  have hv' : v.val ∈ y354 := by simpa using hv
  have hrow := (List.all_eq_true.mp hcert) u.val hu'
  have hcell := (List.all_eq_true.mp hrow) v.val hv'
  have hnot : adj354 u.val v.val = false := by simpa using hcell
  intro hadj
  have := (graph354_adj_iff u v).mp hadj
  simp [hnot] at this

theorem induced_openN354_bot : graph354.induce openN354 = ⊥ := by
  ext u v
  constructor
  · intro h
    exact False.elim (openN354_no_edges u.val v.val u.property v.property h)
  · intro h
    exact False.elim (by simpa using h)

theorem openN354_components :
    Nat.card (graph354.induce openN354).ConnectedComponent = 15 := by
  have hacyc : (graph354.induce openN354).IsAcyclic := by
    rw [induced_openN354_bot]
    exact SimpleGraph.isAcyclic_bot
  have h := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [induced_openN354_bot] at h
  simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, zero_add] at h
  rw [induced_openN354_bot]
  exact h.trans openN354_card

def GraphTDS354 (d : V354 → Bool) : Prop :=
  ∀ v : V354, ∃ u : V354, graph354.Adj v u ∧ d u = true

def witnessD354 (v : V354) : Bool := D354.contains v.val

theorem witnessD354_tds : GraphTDS354 witnessD354 := by
  intro v
  fin_cases v <;> decide

theorem witnessD354_size :
    ((List.finRange 36).filter witnessD354).length = 14 := by decide

#print axioms openN354_components
#print axioms witnessD354_tds
