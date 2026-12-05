import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p n hp hcarry
  obtain ⟨j, hj1, hj⟩ := hcarry
  by_contra hcon
  push_neg at hcon
  obtain ⟨h0, hr⟩ := hcon
  have key : ∀ m : ℕ, 2 * (n % p ^ m) < p ^ m := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Nat.mod_one]; norm_num
    | succ m ih =>
      have hd : 2 * (n / p ^ m % p) < p := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          simpa using h0
        · exact hr m hm
      have hmm : n % (p ^ m * p) = n % p ^ m + p ^ m * (n / p ^ m % p) := Nat.mod_mul
      rw [pow_succ, hmm]
      have h1 : p ^ m * (2 * (n / p ^ m % p)) ≤ p ^ m * (p - 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : p ^ m * (p - 1) + p ^ m = p ^ m * p := by
        have : 1 ≤ p := hp.one_lt.le
        calc p ^ m * (p - 1) + p ^ m = p ^ m * (p - 1 + 1) := by ring
          _ = p ^ m * p := by rw [Nat.sub_add_cancel this]
      have h3 : 2 * (n % p ^ m + p ^ m * (n / p ^ m % p)) =
          2 * (n % p ^ m) + p ^ m * (2 * (n / p ^ m % p)) := by ring
      rw [h3]
      omega
  exact absurd hj (not_le.mpr (key j))

