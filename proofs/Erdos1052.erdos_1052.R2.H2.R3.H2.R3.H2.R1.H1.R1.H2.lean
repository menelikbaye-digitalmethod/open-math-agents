import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R1

/-! In a run of jumps with multiplier 32 the residues advance by one modulo 31.
A run of 31 edges must visit the prime 31 and then the nonprime 1. -/

private theorem no_prime_run (g : ℕ → ℕ) (prime : ∀ i ≤ 31, (g i).Prime)
    (edge : ∀ i < 31, 1 + g i = 32 * g (i + 1)) : False := by
  have multiplier : 32 ≡ 1 [MOD 31] := by decide
  have residues (i : ℕ) (hi : i ≤ 31) : g i ≡ g 0 + i [MOD 31] := by
    induction i with
    | zero => exact Nat.ModEq.refl _
    | succ i ih =>
      have oneStep : g (i+1) ≡ g i + 1 [MOD 31] := by
        rw [Nat.add_comm (g i) 1, edge i (by omega)]
        simpa only [one_mul] using (multiplier.mul_right (g (i+1))).symm
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
        oneStep.trans ((ih (by omega)).add_right 1)
  let j := (31 - g 0 % 31) % 31
  have hj : j < 31 := Nat.mod_lt _ (by decide)
  have hres := residues j hj.le
  have divides : 31 ∣ g j := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    change g j % 31 = (g 0 + j) % 31 at hres
    rw [hres]
    dsimp [j]
    omega
  have atPrime : g j = 31 := ((prime j hj.le).dvd_iff_eq (by decide : 31 ≠ 1)).mp divides
  have next := edge j hj
  rw [atPrime] at next
  have lower := (prime (j+1) (by omega)).two_le
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R1.H2 := by
  intro c _ _
  refine ⟨31, ?_⟩
  intro a S b u _ _ _ support _ g members edges
  exact no_prime_run g (fun i hi => (support _ (members i hi).1).1) edges
