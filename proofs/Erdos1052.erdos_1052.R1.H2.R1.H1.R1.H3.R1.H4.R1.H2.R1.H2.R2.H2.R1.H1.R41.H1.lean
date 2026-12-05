import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41

/-! The imported lower bound and exponent parity give the constraints for numbers prime to three. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none pmod_one pmod_two_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41.H1 := by
  intro n hn h3
  let S := n.primeFactors.filter fun p => p ≠ 2 ∧ p ^ 2 ∣ n
  have hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    intro p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hrest⟩
      exact ⟨Nat.prime_of_mem_primeFactors hp, hrest⟩
    · rintro ⟨hp, hp2, hsq⟩
      have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩, hp2, hsq⟩
  obtain ⟨ha, _, _, he, _⟩ := branch_none hn hS h3
  refine ⟨Nat.even_iff.mpr ha, (by decide : 50 ≤ 125).trans (lower_bound hn hS h3), ?_⟩
  intro p hp _
  have h0 : p % 3 ≠ 0 := fun h =>
    h3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp))
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
  · exact pmod_one h
  · exact pmod_two_even h (he p hp h)
