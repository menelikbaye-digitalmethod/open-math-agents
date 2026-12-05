import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H1.R1.H2
-- Credit: @eilamc14

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R1_H2_R1

/-- Odd binary exponents, for which the binary seed supplies a factor of three. -/
def H1 : Prop := ∃ A : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n →
    p.Prime → p ≠ 2 → p < 128 → p ^ 2 ∣ n →
    let a := padicValNat 2 n
    Odd a → 3 ∣ 2 ^ a + 1 → 2 ^ a + 1 ∣ n / 2 ^ a → a ≤ A

/-- Positive even binary exponents in the small repeated-prime branch. -/
def H2 : Prop := ∃ A : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n →
    p.Prime → p ≠ 2 → p < 128 → p ^ 2 ∣ n →
    let a := padicValNat 2 n
    0 < a → Even a → 2 ^ a + 1 ∣ n / 2 ^ a → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R1.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  let K := max B C + 2
  have hfinite := (Set.finite_Iic K).biUnion
    (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)
  obtain ⟨M, hM⟩ := (hfinite.image (fun n => n / 2 ^ padicValNat 2 n)).bddAbove
  refine ⟨M, ?_⟩
  intro n hn ha hseed _ S hS hp
  obtain ⟨p, hpS, hp128⟩ := hp
  obtain ⟨hprime, hp2, hsq⟩ := (hS p).mp hpS
  have hbound : padicValNat 2 n ≤ max B C := by
    rcases Nat.even_or_odd (padicValNat 2 n) with he | ho
    · exact (hC n p hn hprime hp2 hp128 hsq ha he hseed).trans (le_max_right _ _)
    · have h3 : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
        simpa using ho.nat_add_dvd_pow_add_pow 2 1
      exact (hB n p hn hprime hp2 hp128 hsq ho h3 hseed).trans (le_max_left _ _)
  have hk : n.primeFactors.card ≤ K :=
    (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn).trans (Nat.add_le_add_right hbound 2)
  exact hM ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R1_H2_R1
