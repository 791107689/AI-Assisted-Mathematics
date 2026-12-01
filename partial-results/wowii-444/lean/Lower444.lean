import Mathlib

/-!
An exact coding of the K₄s through one external vertex in the proposed
three-weight WOWII 444 construction.  In the core graph, a triangle has
exactly one Z vertex and one P and one Q vertex.  For an external vertex
seeing prefixes of lengths i,j,k in Z₀,Z₁,Z₂, respectively, the triangle
codes are `Fin i`, `Fin j × Fin m`, and `Fin k × Fin m × Fin m`.
The graph-theoretic bijection from actual K₄s to these codes is documented
in README.md; this file verifies their cardinalities and mask injectivity.
-/

namespace Lower444

def TriangleCode (m i j k : ℕ) : Type :=
  Fin i ⊕ (Fin j × Fin m) ⊕ (Fin k × Fin m × Fin m)

instance (m i j k : ℕ) : Fintype (TriangleCode m i j k) := by
  unfold TriangleCode
  infer_instance

theorem card_triangleCode (m i j k : ℕ) :
    Fintype.card (TriangleCode m i j k) = i + m * j + m * m * k := by
  simp [TriangleCode, Fintype.card_sum, Fintype.card_prod]
  ring

def score (m : ℕ) (a : Fin m × Fin m × Fin m) : ℕ :=
  a.1.val + m * (a.2.1.val + m * a.2.2.val)

theorem score_eq_card (m : ℕ) (a : Fin m × Fin m × Fin m) :
    score m a = Fintype.card
      (TriangleCode m a.1.val a.2.1.val a.2.2.val) := by
  rw [card_triangleCode]
  unfold score
  ring

theorem score_injective (m : ℕ) : Function.Injective (score m) := by
  intro a b h
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a.1.isLt
  have h₁ : a.1.val = b.1.val := by
    have hmod := congrArg (fun x : ℕ => x % m) h
    simpa [score, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt a.1.isLt,
      Nat.mod_eq_of_lt b.1.isLt] using hmod
  have hrest : a.2.1.val + m * a.2.2.val =
      b.2.1.val + m * b.2.2.val := by
    simp only [score, h₁] at h
    have hh := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hm hh
  have h₂ : a.2.1.val = b.2.1.val := by
    have hmod := congrArg (fun x : ℕ => x % m) hrest
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt a.2.1.isLt,
      Nat.mod_eq_of_lt b.2.1.isLt] using hmod
  have h₃ : a.2.2.val = b.2.2.val := by
    rw [h₂] at hrest
    have hh := Nat.add_left_cancel hrest
    exact Nat.eq_of_mul_eq_mul_left hm hh
  apply Prod.ext
  · exact Fin.ext h₁
  · apply Prod.ext
    · exact Fin.ext h₂
    · exact Fin.ext h₃

theorem card_distinct_scores (m : ℕ) :
    (Finset.univ.image (score m)).card = m ^ 3 := by
  rw [Finset.card_image_of_injective _ (score_injective m)]
  simp [pow_succ, mul_comm]

#print axioms Lower444.card_triangleCode
#print axioms Lower444.score_eq_card
#print axioms Lower444.score_injective
#print axioms Lower444.card_distinct_scores

end Lower444
