import Lean

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/- Finite fact certificate for the explicit 36-vertex WOWII 354 witness.
   A separate mathematical argument or tree library theorem identifies a
   connected 36-vertex 35-edge graph as a tree. Connectivity and the exact
   center set are checked below by finite reachability certificates. -/

def edges354 : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(2,9),(3,4),(4,5),(4,34),
   (5,6),(6,7),(6,10),(7,8),(11,13),(12,14),
   (13,17),(14,18),(15,17),(16,18),(17,20),(18,21),
   (19,22),(19,23),(19,34),(20,22),(21,23),
   (22,24),(23,25),(24,28),(25,29),(26,29),
   (27,28),(28,31),(29,30),(30,32),(31,33),(34,35)]

def adj354 (u v : Nat) : Bool :=
  edges354.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

def degree354 (u : Nat) : Nat :=
  ((List.range 36).filter (fun v => adj354 u v)).length

def d2_354 : List Nat := (List.range 36).filter (fun v => degree354 v == 2)
def y354 : List Nat :=
  (List.range 36).filter (fun v => d2_354.any (fun u => adj354 u v))

def totalDominating354 (d : List Nat) : Bool :=
  (List.range 36).all (fun v => d.any (fun u => adj354 u v))

def openPacking354 (p : List Nat) : Bool :=
  (List.range 36).all (fun v =>
    ((p.filter (fun u => adj354 u v)).length <= 1))

def D354 : List Nat := [1,2,6,7,13,14,17,18,19,28,29,30,31,34]
def P354 : List Nat := [0,1,7,8,11,12,13,14,26,27,32,33,34,35]

def expand354 (s : List Nat) : List Nat :=
  (List.range 36).filter (fun v => s.contains v || s.any (fun u => adj354 u v))

def within354 (source radius : Nat) : List Nat :=
  (List.range radius).foldl (fun s _ => expand354 s) [source]

theorem certificate_edge_count : edges354.length = 35 := by decide
theorem certificate_d2 :
    d2_354 = [1,3,5,7,13,14,20,21,24,25,30,31] := by decide
theorem certificate_open_neighborhood :
    y354 = [0,2,4,6,8,11,12,17,18,22,23,28,29,32,33] := by decide
theorem certificate_open_neighborhood_isolated :
    y354.all (fun u => y354.all (fun v => !adj354 u v)) = true := by decide
theorem certificate_tds : totalDominating354 D354 = true := by decide
theorem certificate_packing : openPacking354 P354 = true := by decide
theorem certificate_witness_sizes : D354.length = 14 ∧ P354.length = 14 := by decide
theorem certificate_numeric_failure : ¬ (14 : Nat) ≥ 15 := by decide
theorem certificate_centers :
    (within354 19 6).length = 36 ∧
    (within354 34 6).length = 36 ∧
    ((List.range 36).filter (fun u => u != 19 && u != 34)).all
      (fun u => (within354 u 6).length < 36) = true := by decide

theorem certificate_connected : (within354 0 11).length = 36 := by decide

#print axioms certificate_edge_count
#print axioms certificate_d2
#print axioms certificate_open_neighborhood
#print axioms certificate_open_neighborhood_isolated
#print axioms certificate_tds
#print axioms certificate_packing
#print axioms certificate_witness_sizes
#print axioms certificate_numeric_failure
#print axioms certificate_centers
#print axioms certificate_connected
