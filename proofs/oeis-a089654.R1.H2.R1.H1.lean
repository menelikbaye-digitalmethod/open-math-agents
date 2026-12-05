import OMAReductions.R_oeis_a089654_R1_H2_R1
-- Step oeis-a089654.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089654.R1.H2.R1
-- Credit: @muhuuh

/-!
A finite check. `15 ∣ 2n + 1` means `n = 15j + 7` and `2n + 1 = 30j + 15`. For each of the 59
values `1 ≤ j < 137` in the classes 3, 5, 6 modulo 7 other than `j = 1, 2` (n = 22, 37), some row
`30j + 15 - 2^k` with `k < 12` has a proper divisor below 64 (kernel-checked table search).
-/

namespace OMA.P_oeis_a089654_R1_H2_R1_H1

theorem table : ∀ j ∈ Finset.range 137, 1 ≤ j →
    ((30 * j + 15) % 7 = 3 ∨ (30 * j + 15) % 7 = 5 ∨ (30 * j + 15) % 7 = 6) →
    j = 1 ∨ j = 2 ∨ ∃ k ∈ Finset.range 12, ∃ c ∈ Finset.range 64, 1 ≤ k ∧ 2 ^ k < 30 * j + 15 ∧ 1 < c ∧
      c < 30 * j + 15 - 2 ^ k ∧ (30 * j + 15 - 2 ^ k) % c = 0 := by
  decide +kernel

end OMA.P_oeis_a089654_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R1.H1 := by
  intro n hn hle hrow h15 h7
  have hjlt : n / 15 < 137 := by omega
  have hj1 : 1 ≤ n / 15 := by omega
  have h7' : (30 * (n / 15) + 15) % 7 = 3 ∨ (30 * (n / 15) + 15) % 7 = 5 ∨
      (30 * (n / 15) + 15) % 7 = 6 := by omega
  have hN : 2 * n + 1 = 30 * (n / 15) + 15 := by omega
  rcases OMA.P_oeis_a089654_R1_H2_R1_H1.table (n / 15) (Finset.mem_range.mpr hjlt) hj1 h7' with h | h | h
  · left
    omega
  · right
    omega
  · exfalso
    obtain ⟨k, -, c, -, hk1, hlt, hc1, hcm, hdiv⟩ := h
    have hp := hrow k hk1 (by rw [hN]; exact hlt)
    rw [hN] at hp
    exact OMA.R_oeis_a089654_R1_H2_R1.np' hdiv hc1 hcm hp
