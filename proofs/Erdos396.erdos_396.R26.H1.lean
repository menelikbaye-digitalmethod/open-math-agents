import OMAReductions.R_Erdos396_erdos_396_R26

/-! Kummer's carry count and Legendre's digit-sum formula give the identities in H1. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R26.H1 := by
  intro k n hkn
  have hd : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr hkn).ne'
  have hc := Nat.centralBinom_ne_zero n
  have hdesc (p : ℕ) :
      (n - (k + 1)).factorial.factorization p + (n.descFactorial (k + 1)).factorization p =
        n.factorial.factorization p := by
    simpa only [Nat.factorization_mul (Nat.factorial_ne_zero _) hd, Finsupp.add_apply] using
      congrArg (fun m : ℕ => m.factorization p) (Nat.factorial_mul_descFactorial hkn)
  have hprod : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have hdigits (p : ℕ) (hp : p.Prime) :
      (p - 1) * n.centralBinom.factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum ∧
      (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
        (k + 1) + (p.digits (n - (k + 1))).sum := by
    have hleg (m : ℕ) :
        (p - 1) * m.factorial.factorization p + (p.digits m).sum = m := by
      rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le p m)]
    have hcentral :
        n.centralBinom.factorization p + n.factorial.factorization p + n.factorial.factorization p =
          (2 * n).factorial.factorization p := by
      simpa only [Nat.factorization_mul (mul_ne_zero hc n.factorial_ne_zero) n.factorial_ne_zero,
        Nat.factorization_mul hc n.factorial_ne_zero, Finsupp.add_apply] using
        congrArg (fun m : ℕ => m.factorization p) hprod
    have hn := hleg n
    constructor
    · have htwo := hleg (2 * n)
      rw [← hcentral, Nat.mul_add, Nat.mul_add] at htwo
      omega
    · have hrest := hleg (n - (k + 1))
      rw [← hdesc p, Nat.mul_add] at hn
      omega
  constructor
  · intro p hp
    refine ⟨?_, ?_, hdigits p hp⟩
    · simpa only [Nat.centralBinom, two_mul] using
        Nat.factorization_choose' (n := n) (k := n) hp (Nat.lt_succ_self (Nat.log p (n + n)))
    · have hnlog : Nat.log p n < Nat.log p (2 * n) + 1 :=
        Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
      have hrestlog := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le n (k + 1))) hnlog
      have hdiv (i : ℕ) : (n - (k + 1)) / p ^ i ≤ n / p ^ i :=
        Nat.div_le_div_right (Nat.sub_le n (k + 1))
      rw [Finset.sum_tsub_distrib _ (fun i _ => hdiv i),
        ← Nat.factorization_factorial hp hnlog, ← Nat.factorization_factorial hp hrestlog,
        ← hdesc p, Nat.add_sub_cancel_left]
  · rw [← Nat.factorization_le_iff_dvd hd hc]
    constructor
    · intro h p hp
      obtain ⟨hcentral, hfall⟩ := hdigits p hp
      have hmul := Nat.mul_le_mul_left (p - 1) (h p)
      omega
    · intro h p
      by_cases hp : p.Prime
      · obtain ⟨hcentral, hfall⟩ := hdigits p hp
        have hsum := h p hp
        exact Nat.le_of_mul_le_mul_left (by omega) (Nat.sub_pos_of_lt hp.one_lt)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
