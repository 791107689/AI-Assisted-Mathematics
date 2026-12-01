import Center354

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def centerEmbed354 (i : Fin 2) : {v : V354 // v ∈ graph354.center} :=
  if i = 0 then ⟨19, graph354_centers_19_34.1⟩
  else ⟨34, graph354_centers_19_34.2⟩

theorem centerEmbed354_injective : Function.Injective centerEmbed354 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [centerEmbed354] at *

theorem graph354_center_card_ge_two :
    2 ≤ Nat.card {v : V354 // v ∈ graph354.center} := by
  simpa only [Nat.card_fin] using
    (Nat.card_le_card_of_injective centerEmbed354 centerEmbed354_injective)

noncomputable def gammaT354 : Nat :=
  sInf {k : Nat | ∃ d : V354 → Bool,
    GraphTDS354 d ∧ ((List.finRange 36).filter d).length = k}

theorem gammaT354_le_fourteen : gammaT354 ≤ 14 := by
  apply Nat.sInf_le
  exact ⟨witnessD354, witnessD354_tds, witnessD354_size⟩

theorem full_refutation354 :
    graph354.IsTree ∧
    ¬ (2 * gammaT354 ≥
      Nat.card {v : V354 // v ∈ graph354.center} *
      Nat.card (graph354.induce openN354).ConnectedComponent) := by
  refine ⟨graph354_isTree, ?_⟩
  intro h
  rw [openN354_components] at h
  have hc := graph354_center_card_ge_two
  have hg := gammaT354_le_fourteen
  omega

#print axioms full_refutation354
