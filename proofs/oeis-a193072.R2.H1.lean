import OMAReductions.R_oeis_a193072_R2

-- Credit: @4399-png
open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  intro n hn
  obtain ⟨_, hnum, hlarge, hcomp⟩ := hn
  constructor
  · by_contra! h
    interval_cases n <;> simp_all
  · intro hpow
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    -- The divisor sum of a prime power is 1 modulo its prime.
    have hc : (sigma 1 ((p ^ k) ^ 2)).Coprime ((p ^ k) ^ 2) := by
      rw [← pow_mul]
      apply Nat.Coprime.pow_right
      rw [sigma_one_apply_prime_pow hp, geom_sum_succ]
      simp
    exact hcomp (by simpa only [hc.gcd_eq_one, Nat.div_one] using hnum)
