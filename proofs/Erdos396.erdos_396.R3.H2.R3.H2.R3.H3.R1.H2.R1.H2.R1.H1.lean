import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

-- Original proof: @futurum-dev, PR 67316.
-- Previous shorter proof: @AlfredMelson.
-- Shorter proof: @parton69, CurioSAI Lab, Codex (gpt-6.2-astra).

/-- After dividing both numbers by `i + 1`, the quotients of `n - i` and `n + 1`
are consecutive. Their coprimality makes the required factor visible in the lcm. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro k n m hkn hfact hsucc hterm i hi
  let F := i.factorial * (k - i).factorial
  have hf : (i + 1) * F ∣ (k + 1).factorial := by
    simpa [F, Nat.factorial_succ, Nat.mul_assoc, show k + 1 - (i + 1) = k - i by omega]
      using Nat.factorial_mul_factorial_dvd_factorial (show i + 1 ≤ k + 1 by omega)
  obtain ⟨c, hc⟩ := hf.trans hfact
  let q := F * c
  have hs : n + 1 = (i + 1) * q := by simpa [q, Nat.mul_assoc] using hc
  have hq : 0 < q :=
    Nat.pos_of_dvd_of_pos ⟨i + 1, by simpa [Nat.mul_comm] using hs⟩ (by omega)
  have hiq : n - i = (i + 1) * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, ← hs, Nat.mul_one]
    omega
  have hcop : (q - 1).Coprime q := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega]
    simpa only [Nat.coprime_self_add_right] using Nat.coprime_one_right (q - 1)
  calc
    _ = (i + 1) * ((q - 1) * F) := by rw [hiq]; simp [F, Nat.mul_assoc]
    _ ∣ (i + 1) * ((q - 1) * q) :=
      Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ ⟨c, rfl⟩)
    _ = (n - i).lcm (n + 1) := by rw [hiq, hs, Nat.lcm_mul_left, hcop.lcm_eq_mul]
    _ ∣ m := Nat.lcm_dvd (hterm i hi) hsucc
