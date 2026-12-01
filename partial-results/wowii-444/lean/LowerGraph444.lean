import Lower444

namespace LowerGraph444

inductive CoreV (m : ℕ) where
  | p : Fin m → CoreV m
  | q : Fin m → CoreV m
  | z0 : Fin (m - 1) → CoreV m
  | z1 : Fin (m - 1) → CoreV m
  | z2 : Fin (m - 1) → CoreV m
  deriving DecidableEq, Fintype

def coreAdj {m : ℕ} : CoreV m → CoreV m → Prop
  | .p _, .q _ | .q _, .p _ => True
  | .p p, .z0 _ | .z0 _, .p p => p.val = 0
  | .q q, .z0 _ | .z0 _, .q q => q.val = 0
  | .p _, .z1 _ | .z1 _, .p _ => True
  | .q q, .z1 _ | .z1 _, .q q => q.val = 0
  | .p _, .z2 _ | .z2 _, .p _ => True
  | .q _, .z2 _ | .z2 _, .q _ => True
  | _, _ => False

theorem coreAdj_symm {m : ℕ} (a b : CoreV m) :
    coreAdj a b → coreAdj b a := by
  cases a <;> cases b <;> simp_all [coreAdj]

theorem coreAdj_irrefl {m : ℕ} (a : CoreV m) : ¬ coreAdj a a := by
  cases a <;> simp [coreAdj]

def CoreGraph (m : ℕ) : SimpleGraph (CoreV m) where
  Adj := coreAdj
  symm := ⟨by intro a b h; exact coreAdj_symm a b h⟩
  loopless := ⟨by intro a; exact coreAdj_irrefl a⟩

def sees {m : ℕ} (a : Fin m × Fin m × Fin m) : CoreV m → Prop
  | .p _ | .q _ => True
  | .z0 z => z.val < a.1.val
  | .z1 z => z.val < a.2.1.val
  | .z2 z => z.val < a.2.2.val

abbrev V (m : ℕ) := CoreV m ⊕ Unit

def fullAdj {m : ℕ} (a : Fin m × Fin m × Fin m) : V m → V m → Prop
  | .inl x, .inl y => coreAdj x y
  | .inl x, .inr _ => sees a x
  | .inr _, .inl x => sees a x
  | .inr _, .inr _ => False

theorem fullAdj_symm {m : ℕ} (a : Fin m × Fin m × Fin m)
    (x y : V m) : fullAdj a x y → fullAdj a y x := by
  cases x <;> cases y <;> simp_all [fullAdj, coreAdj_symm]

theorem fullAdj_irrefl {m : ℕ} (a : Fin m × Fin m × Fin m)
    (x : V m) : ¬ fullAdj a x x := by
  cases x <;> simp [fullAdj, coreAdj_irrefl]

def G {m : ℕ} (a : Fin m × Fin m × Fin m) : SimpleGraph (V m) where
  Adj := fullAdj a
  symm := ⟨by intro x y h; exact fullAdj_symm a x y h⟩
  loopless := ⟨by intro x; exact fullAdj_irrefl a x⟩

def IsP {m : ℕ} : CoreV m → Prop
  | .p _ => True
  | _ => False

def IsQ {m : ℕ} : CoreV m → Prop
  | .q _ => True
  | _ => False

def IsZ {m : ℕ} : CoreV m → Prop
  | .z0 _ | .z1 _ | .z2 _ => True
  | _ => False

theorem triangle_has_P {m : ℕ} (x y z : CoreV m)
    (hxy : coreAdj x y) (hyz : coreAdj y z) (hzx : coreAdj z x) :
    IsP x ∨ IsP y ∨ IsP z := by
  cases x <;> cases y <;> cases z <;>
    simp_all [IsP, coreAdj]

theorem triangle_has_Q {m : ℕ} (x y z : CoreV m)
    (hxy : coreAdj x y) (hyz : coreAdj y z) (hzx : coreAdj z x) :
    IsQ x ∨ IsQ y ∨ IsQ z := by
  cases x <;> cases y <;> cases z <;>
    simp_all [IsQ, coreAdj]

theorem triangle_has_Z {m : ℕ} (x y z : CoreV m)
    (hxy : coreAdj x y) (hyz : coreAdj y z) (hzx : coreAdj z x) :
    IsZ x ∨ IsZ y ∨ IsZ z := by
  cases x <;> cases y <;> cases z <;>
    simp_all [IsZ, coreAdj]

def HasOneOfEach {m : ℕ} (x y z : CoreV m) : Prop :=
  (IsP x ∧ IsQ y ∧ IsZ z) ∨
  (IsP x ∧ IsZ y ∧ IsQ z) ∨
  (IsQ x ∧ IsP y ∧ IsZ z) ∨
  (IsQ x ∧ IsZ y ∧ IsP z) ∨
  (IsZ x ∧ IsP y ∧ IsQ z) ∨
  (IsZ x ∧ IsQ y ∧ IsP z)

theorem triangle_types {m : ℕ} (x y z : CoreV m)
    (hxy : coreAdj x y) (hyz : coreAdj y z) (hzx : coreAdj z x) :
    HasOneOfEach x y z := by
  cases x <;> cases y <;> cases z <;>
    simp_all [HasOneOfEach, IsP, IsQ, IsZ, coreAdj]

def OrderedK4 {m : ℕ} (a : Fin m × Fin m × Fin m)
    (p q z : CoreV m) : Prop :=
  (G a).Adj (.inr ()) (.inl p) ∧
  (G a).Adj (.inr ()) (.inl q) ∧
  (G a).Adj (.inr ()) (.inl z) ∧
  (G a).Adj (.inl p) (.inl q) ∧
  (G a).Adj (.inl p) (.inl z) ∧
  (G a).Adj (.inl q) (.inl z)

theorem z0_fourClique_iff {m : ℕ} (a : Fin m × Fin m × Fin m)
    (p q : Fin m) (z : Fin (m - 1)) :
    OrderedK4 a (.p p) (.q q) (.z0 z) ↔
      p.val = 0 ∧ q.val = 0 ∧ z.val < a.1.val := by
  simp [OrderedK4, G, fullAdj, coreAdj, sees, and_comm, and_left_comm]

theorem z1_fourClique_iff {m : ℕ} (a : Fin m × Fin m × Fin m)
    (p q : Fin m) (z : Fin (m - 1)) :
    OrderedK4 a (.p p) (.q q) (.z1 z) ↔
      q.val = 0 ∧ z.val < a.2.1.val := by
  simp [OrderedK4, G, fullAdj, coreAdj, sees, and_comm]

theorem z2_fourClique_iff {m : ℕ} (a : Fin m × Fin m × Fin m)
    (p q : Fin m) (z : Fin (m - 1)) :
    OrderedK4 a (.p p) (.q q) (.z2 z) ↔ z.val < a.2.2.val := by
  simp [OrderedK4, G, fullAdj, coreAdj, sees]

theorem routed_fourClique_types {m : ℕ} (a : Fin m × Fin m × Fin m)
    (x y z : CoreV m) (h : OrderedK4 a x y z) :
    HasOneOfEach x y z := by
  rcases h with ⟨_, _, _, hxy, hxz, hyz⟩
  change coreAdj x y at hxy
  change coreAdj x z at hxz
  change coreAdj y z at hyz
  exact triangle_types x y z hxy hyz (coreAdj_symm x z hxz)

#print axioms LowerGraph444.G
#print axioms LowerGraph444.triangle_has_P
#print axioms LowerGraph444.triangle_has_Q
#print axioms LowerGraph444.triangle_has_Z
#print axioms LowerGraph444.z0_fourClique_iff
#print axioms LowerGraph444.z1_fourClique_iff
#print axioms LowerGraph444.z2_fourClique_iff
#print axioms LowerGraph444.routed_fourClique_types

end LowerGraph444
