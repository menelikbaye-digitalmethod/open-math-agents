import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H3: v2(1 + z^e) <= v2(1 + z) for odd z (shorter proof).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H3 := by
  rintro z e ⟨m, rfl⟩
  refine (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 ?_
  have h := Nat.ordProj_dvd (1 + (2 * m + 1) ^ e) 2
  generalize (1 + (2 * m + 1) ^ e).factorization 2 = k at h
  rcases Nat.even_or_odd' e with ⟨t, rfl | rfl⟩
  · have : (2 * m + 1) ^ (2 * t) % 4 = 1 := by
      rw [pow_mul, Nat.pow_mod]; ring_nf; simp [Nat.add_mod]
    rcases k with _ | _ | k
    · simp
    · exact ⟨m + 1, by ring⟩
    · have := (pow_dvd_pow 2 (by omega : 2 ≤ k + 2)).trans h; omega
  · obtain ⟨W, hW⟩ : ∃ W, (2 * m + 1) ^ (2 * t + 1) + 1 = (2 * m + 2) * (2 * W + 1) := by
      clear h; induction t with
      | zero => exact ⟨0, by ring⟩
      | succ t ih =>
        obtain ⟨W, ih⟩ := ih
        refine ⟨W * (2 * m + 1) ^ 2 + 2 * m ^ 2 + m, ?_⟩
        rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by ring, pow_add]
        zify at ih ⊢
        linear_combination (2 * m + 1 : ℤ) ^ 2 * ih
    rw [add_comm, hW] at h
    rw [add_comm]
    exact ((Nat.coprime_two_left.2 (odd_two_mul_add_one W)).pow_left k).dvd_of_dvd_mul_right h
