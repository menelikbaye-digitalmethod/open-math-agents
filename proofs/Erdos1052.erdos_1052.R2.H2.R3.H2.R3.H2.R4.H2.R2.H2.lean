import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2

/-! Each step increases the residue modulo 31 by one. Within 32 steps a prime
term must equal 31, forcing its successor to equal 1. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2.H2 := by
  intro c _ _
  refine ⟨32, ?_⟩
  intro a S b u _ _ _ hS _ _ g hg hstep
  have hprime (j : ℕ) (hj : j ≤ 32) : (g j).Prime :=
    (hS _ (hg j hj).1).1
  have hres (j : ℕ) (hj : j ≤ 32) : g j ≡ g 0 % 31 + j [MOD 31] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      have hedge := hstep j (by omega)
      calc
        g (j + 1) ≡ 32 * g (j + 1) [MOD 31] := by
          simpa only [one_mul] using
            (show Nat.ModEq 31 1 32 by decide).mul_right (g (j + 1))
        _ = g j + 1 := hedge.symm.trans (Nat.add_comm _ _)
        _ ≡ g 0 % 31 + j + 1 [MOD 31] := (ih (by omega)).add_right 1
        _ = g 0 % 31 + (j + 1) := Nat.add_assoc _ _ _
  let j := 31 - g 0 % 31
  have hj : j < 32 := by dsimp [j]; omega
  have hsum : g 0 % 31 + j = 31 := by dsimp [j]; omega
  have hmod := hres j (by omega)
  rw [hsum] at hmod
  have hdvd : 31 ∣ g j := Nat.modEq_zero_iff_dvd.mp hmod
  have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 31)
    (hprime j (by omega))).mp hdvd
  have hedge := hstep j hj
  have hnext := (hprime (j + 1) (by omega)).two_le
  omega
