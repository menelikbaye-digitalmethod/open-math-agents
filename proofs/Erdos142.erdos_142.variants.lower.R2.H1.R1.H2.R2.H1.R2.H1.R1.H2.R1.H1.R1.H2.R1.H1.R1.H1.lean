import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @Whiteoak789
-- H1 := ∀ (N : ℕ) (A : Finset ℕ),     N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →     ∃ r : Fin 12, N < 12 * ((A ×ˢ Finset.Icc 1 N).filter       (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val)).card

-- Pigeonhole over the 12 residues of the step modulo 12: the fibres of p ↦ p.2 % 12 partition the
-- counted pairs, so if every fibre had at most N / 12 elements the total would be at most N.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro N A h
  by_contra hne
  push_neg at hne
  set S := (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A) with hS
  have hsum : S.card = ∑ r : Fin 12, (S.filter (fun p => p.2 % 12 = r.val)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ => (⟨p.2 % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    apply Finset.filter_congr
    intro p _
    simp [Fin.ext_iff]
  have hle : ∀ r : Fin 12, 12 * (S.filter (fun p => p.2 % 12 = r.val)).card ≤ N := by
    intro r
    have h1 := hne r
    have heq : S.filter (fun p => p.2 % 12 = r.val) = (A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val) := by
      rw [hS, Finset.filter_filter]
      apply Finset.filter_congr
      intro p _
      exact and_assoc
    rw [heq]
    exact h1
  have htot : 12 * S.card ≤ 12 * N := by
    rw [hsum, Finset.mul_sum]
    calc ∑ r : Fin 12, 12 * (S.filter (fun p => p.2 % 12 = r.val)).card
        ≤ ∑ _r : Fin 12, N := Finset.sum_le_sum (fun r _ => hle r)
      _ = 12 * N := by simp
  omega
