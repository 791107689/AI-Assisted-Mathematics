import Counterexample354_36

namespace ChainSeed354

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Recover the 34-vertex seed by undoing the subdivision and leaf addition. -/
def edges := (4, 19) :: edges354.filter (fun e => e.2 < 34)

def vertices := List.range 34
def adj (x y : Nat) : Bool :=
  edges.any (fun e => (e.1 == x && e.2 == y) || (e.2 == x && e.1 == y))
def deg (x : Nat) := (vertices.filter (adj x)).length
def d2 := vertices.filter (fun x => deg x == 2)
def y := vertices.filter (fun x => d2.any (adj x))
def d : List Nat := [1,2,6,7,13,14,17,18,19,28,29,30,31]
def p : List Nat := [0,1,4,7,8,11,12,13,14,26,27,32,33]

theorem root_and_neighborhood :
    deg 19 = 3 ∧ y.length = 15 ∧ y.contains 19 = false ∧
    y.all (fun a => y.all (fun b => !(adj a b))) = true := by decide

theorem seed_witnesses :
    d.length = 13 ∧ p.length = 13 ∧ d.Nodup ∧ p.Nodup ∧
    (19 ∈ d) ∧ (19 ∉ p) ∧
    vertices.filter (fun v => !(d.any (adj v))) = [19] ∧
    vertices.all (fun v => (p.filter (adj v)).length ≤ 1) = true := by decide

def ball (radius : Nat) : List Nat :=
  (List.range radius).foldl (fun reached _ =>
    vertices.filter (fun v => reached.contains v || reached.any (adj v))) [19]

theorem root_radius :
    edges.length = 33 ∧ (ball 5).length = 34 ∧ (ball 4).length < 34 := by decide

#print axioms root_and_neighborhood
#print axioms seed_witnesses
#print axioms root_radius

end ChainSeed354
