import OMAReductions.R_oeis_a020700_R1

theorem OMA.solution : OMA.R_oeis_a020700_R1.H2 := by
  unfold OMA.R_oeis_a020700_R1.H2
  intro a b r s ha hb hr hs h1 h2
  have key : ∀ p n : ℕ, p.Prime → n ≠ 0 →
      (p*n).primeFactorsList.sum = p + n.primeFactorsList.sum := by
    intro p n hp hn
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hn).sum_eq, List.sum_append,
      Nat.primeFactorsList_prime hp, List.sum_singleton]
  have e1 : (3*a*r).primeFactorsList.sum = 3 + (a + r.primeFactorsList.sum) := by
    rw [Nat.mul_assoc, key 3 (a*r) Nat.prime_three (Nat.mul_ne_zero ha.ne_zero hr.ne'),
      key a r ha hr.ne']
  have e2 : (2*b*s).primeFactorsList.sum = 2 + (b + s.primeFactorsList.sum) := by
    rw [Nat.mul_assoc, key 2 (b*s) Nat.prime_two (Nat.mul_ne_zero hb.ne_zero hs.ne'),
      key b s hb hs.ne']
  rw [e1, e2]
  omega
