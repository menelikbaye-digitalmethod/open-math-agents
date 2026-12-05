import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1 (credit there: see that file); same statement.
import Mathlib

/-!
For an odd prime `p`, `p + 1` is divisible by `2` exactly once when `p ≡ 1 (mod 4)`,
and at least twice when `p ≡ 3 (mod 4)`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2.H3 := by
  intro p hp hp3
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have : p % 2 = 1 := (Nat.odd_iff).mp hodd
    omega
  have h1 := Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p) (k := 1) (by omega)
  have h2 := Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p) (k := 2) (by omega)
  norm_num only [pow_one, Nat.reducePow] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]
    rcases hodd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  · intro h3
    rw [← h2]
    have hmod : (1 + p) % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hmod
  · intro h1mod
    have hnot : ¬ 4 ∣ 1 + p := by
      intro h4
      have : (1 + p) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
      omega
    rw [h2] at hnot
    have hge : 1 ≤ (1 + p).factorization 2 := by
      rw [← h1]
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    omega
