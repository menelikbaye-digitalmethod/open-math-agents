import OMAReductions.R_oeis_a060264_R1

open OMA.S_oeis_a060264

theorem OMA.solution : OMA.R_oeis_a060264_R1.H2 := by
  intro n hn p ⟨hp, hinj⟩
  have hgt : 2 * n + 1 ≤ p := by
    by_contra hle
    rcases hp.eq_two_or_odd with rfl | hodd
    · have h13 : (1 : ℕ) = 3 := hinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by decide)
      omega
    · set i := (p - 1) / 2
      set j := (p + 1) / 2
      have hi1 : 1 ≤ i := by have := hp.two_le; omega
      have hin : i ≤ n := by omega
      have hj1 : 1 ≤ j := by omega
      have hjn : j ≤ n := by omega
      have hij_sum : i + j = p := by omega
      have hsq : j ^ 2 % p = i ^ 2 % p := by
        have hdiff : j ^ 2 = i ^ 2 + p * (j - i) := by
          have : i ≤ j := by omega
          zify [this]
          have hs : (i : ℤ) + (j : ℤ) = (p : ℤ) := by exact_mod_cast hij_sum
          nlinarith
        rw [hdiff, Nat.add_mul_mod_self_left]
      have heq := hinj ⟨hj1, hjn⟩ ⟨hi1, hin⟩ hsq
      omega
  exact Nat.find_min' (Nat.exists_infinite_primes (2 * n + 1)) ⟨hgt, hp⟩
