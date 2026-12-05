import OMAReductions.R_oeis_a110073_R1

-- Reduction oeis-a110073.R1.H2.R1 of step oeis-a110073.R1.H2
-- Credit: @michaelgsw

namespace OMA.R_oeis_a110073_R1_H2_R1

/-- A solution n is not abundant: sigma(n) = 2n - phi(phi(n)) is at most 2n. -/
private theorem not_abundant {n : ℕ}
    (h : (ArithmeticFunction.sigma 1 n : ℤ) = 2 * (n : ℤ) - (n.totient.totient : ℤ)) :
    ¬ Nat.Abundant n := by
  rw [Nat.abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply]
  omega

/-- sigma(2 * 5^(f+2)) = 3 * (1 + 5 * T): it is 3 mod 5. -/
private theorem sigma_two_five_pow (f : ℕ) : ArithmeticFunction.sigma 1 (2 * 5 ^ (f + 2)) =
    3 * (1 + 5 * ∑ k ∈ Finset.range (f + 2), 5 ^ k) := by
  have h5 : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime 2 (5 ^ (f + 2)) :=
    (Nat.coprime_pow_right_iff (by omega) _ _).mpr (by norm_num)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow h5, Finset.sum_range_succ', Finset.mul_sum]
  have : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [this, pow_zero, add_comm 1]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The case m = 1, i.e. n = 2 * 5^(f+2): the equation reads 3 * sigma(5^(f+2)) = 92 * 5^f,
which fails mod 5 because sigma(5^(f+2)) = 1 + 5 * T. -/
private theorem two_five_pow (f : ℕ) :
    (ArithmeticFunction.sigma 1 (2 * 5 ^ (f + 2)) : ℤ) ≠
      2 * ((2 * 5 ^ (f + 2) : ℕ) : ℤ) - ((2 * 5 ^ (f + 2)).totient.totient : ℤ) := by
  have h5 : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime 2 (5 ^ (f + 2)) :=
    (Nat.coprime_pow_right_iff (by omega) _ _).mpr (by norm_num)
  have hcop' : Nat.Coprime 4 (5 ^ (f + 1)) :=
    (Nat.coprime_pow_right_iff (by omega) _ _).mpr (by norm_num)
  have hsig := sigma_two_five_pow f
  have htot : (2 * 5 ^ (f + 2)).totient.totient = 8 * 5 ^ f := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ h5]
    have h2 : Nat.totient 2 = 1 := by decide
    rw [h2, show 1 * (5 ^ (f + 1) * (5 - 1)) = 4 * 5 ^ (f + 1) by ring, Nat.totient_mul hcop',
      Nat.totient_prime_pow_succ h5]
    have h4 : Nat.totient 4 = 2 := by decide
    rw [h4]
    ring
  rw [hsig, htot]
  intro h
  push_cast at h
  rcases f with _ | g
  · norm_num at h
  · rw [show g + 1 + 2 = g + 3 by ring, pow_succ, pow_succ, pow_succ] at h
    omega

/-- For a prime cofactor p, if 25 divides 5^(f+1) * (p - 1) (that is, 25 divides phi(n)), then
5 divides phi(phi(n)) and n, so the equation forces sigma(n) = 3 * (p + 1) = 0 mod 5. -/
private theorem five_dvd_succ (f p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 30030)
    (h25 : 25 ∣ 5 ^ (f + 1) * (p - 1))
    (heq : (ArithmeticFunction.sigma 1 (2 * 5 ^ (f + 2) * p) : ℤ) =
      2 * ((2 * 5 ^ (f + 2) * p : ℕ) : ℤ) - ((2 * 5 ^ (f + 2) * p).totient.totient : ℤ)) :
    5 ∣ p + 1 := by
  have h5p : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime 2 (5 ^ (f + 2)) :=
    (Nat.coprime_pow_right_iff (by omega) _ _).mpr (by norm_num)
  have hp10 : Nat.Coprime (2 * 5 ^ (f + 2)) p := by
    have h10 : Nat.Coprime 10 p := (Nat.Coprime.coprime_dvd_right (by norm_num) hc).symm
    exact Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_left (by norm_num) h10)
      (Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_left (by norm_num) h10))
  have hsig : ArithmeticFunction.sigma 1 (2 * 5 ^ (f + 2) * p) =
      3 * (1 + 5 * ∑ k ∈ Finset.range (f + 2), 5 ^ k) * (p + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hp10, sigma_two_five_pow,
      ArithmeticFunction.sigma_one_apply, hp.sum_divisors]
  have hφ : 25 ∣ (2 * 5 ^ (f + 2) * p).totient := by
    rw [Nat.totient_mul hp10, Nat.totient_mul hcop, Nat.totient_prime_pow_succ h5p,
      Nat.totient_prime hp]
    obtain ⟨k, hk⟩ := h25
    exact ⟨Nat.totient 2 * 4 * k, by
      rw [show (5 - 1 : ℕ) = 4 from rfl, ← mul_assoc 25, mul_comm 25, mul_assoc _ 25, ← hk]
      ring⟩
  obtain ⟨t, ht⟩ := (show 5 ∣ Nat.totient 25 by decide).trans (Nat.totient_dvd_of_dvd hφ)
  rw [hsig, ht] at heq
  have h' := congrArg (fun x : ℤ => (x : ZMod 5)) heq
  push_cast at h'
  have z : (5 : ZMod 5) = 0 := rfl
  simp only [z, zero_pow (show f + 2 ≠ 0 by omega), zero_mul, mul_zero, add_zero,
    sub_zero, mul_one] at h'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  generalize (p : ZMod 5) = x at h' ⊢
  revert x h'
  decide

/-- The prime cofactor case with b = 2: n = 50p with p a prime other than 2, 3, 5, 7, 11, 13
and p ≢ 1 (mod 5). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Nat.Coprime p 30030 → ¬ 5 ∣ p - 1 →
    (ArithmeticFunction.sigma 1 (50 * p) : ℤ) ≠
      2 * ((50 * p : ℕ) : ℤ) - ((50 * p).totient.totient : ℤ)

/-- The prime cofactor case with b ≥ 3: n = 2 * 5^b * p with p a prime other than
2, 3, 5, 7, 11, 13 and p ≡ 4 (mod 5). -/
def H2 : Prop := ∀ b p : ℕ, 3 ≤ b → p.Prime → Nat.Coprime p 30030 → 5 ∣ p + 1 →
    (ArithmeticFunction.sigma 1 (2 * 5 ^ b * p) : ℤ) ≠
      2 * ((2 * 5 ^ b * p : ℕ) : ℤ) - ((2 * 5 ^ b * p).totient.totient : ℤ)

/-- The composite cofactor case: n = 2 * 5^b * m with b ≥ 2 and m > 1 composite, coprime to 30030. -/
def H3 : Prop := ∀ b m : ℕ, 2 ≤ b → 1 < m → ¬ m.Prime → Nat.Coprime m 30030 →
    (ArithmeticFunction.sigma 1 (2 * 5 ^ b * m) : ℤ) ≠
      2 * ((2 * 5 ^ b * m : ℕ) : ℤ) - ((2 * 5 ^ b * m).totient.totient : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a110073_R1.H2 := by
  intro h1 h2 h3 q hq heq h5q
  have hq0 : q ≠ 0 := by omega
  have hna := not_abundant heq
  -- Abundant divisors rule out the primes 2, 3, 7, 11 and 13 in q.
  have ab : ∀ d : ℕ, Nat.Abundant d → ¬ d ∣ 10 * q := fun d hd hdvd =>
    hna (Nat.Abundant.of_dvd hd hdvd (by omega))
  have n2 : ¬ 2 ∣ q := fun h => ab 20 (by decide) (Nat.mul_dvd_mul_left 10 h)
  have n3 : ¬ 3 ∣ q := fun h => ab 30 (by decide) (Nat.mul_dvd_mul_left 10 h)
  have n7 : ¬ 7 ∣ q := fun h => ab 70 (by decide) (Nat.mul_dvd_mul_left 10 h)
  have n11 : ¬ 11 ∣ q := fun h => ab 550 (by decide)
    (Nat.mul_dvd_mul_left 10 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h5q h))
  have n13 : ¬ 13 ∣ q := fun h => ab 650 (by decide)
    (Nat.mul_dvd_mul_left 10 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h5q h))
  -- Split off the power of 5: q = 5^(f+1) * m with 5 ∤ m.
  obtain ⟨e, m, h5m, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 5 (by omega)
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := by
    rcases e with _ | f
    · rw [pow_zero, one_mul] at h5q
      exact absurd h5q h5m
    · exact ⟨f, rfl⟩
  have hmq : m ∣ 5 ^ (f + 1) * m := Dvd.intro_left _ rfl
  have cp : ∀ p : ℕ, p.Prime → ¬ p ∣ m → Nat.Coprime m p := fun p hp h =>
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
  have hcop : Nat.Coprime m 30030 := by
    rw [show (30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 by norm_num]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨cp 2 (by norm_num) fun h => n2 (h.trans hmq),
      cp 3 (by norm_num) fun h => n3 (h.trans hmq)⟩, cp 5 (by norm_num) h5m⟩,
      cp 7 (by norm_num) fun h => n7 (h.trans hmq)⟩,
      cp 11 (by norm_num) fun h => n11 (h.trans hmq)⟩,
      cp 13 (by norm_num) fun h => n13 (h.trans hmq)⟩
  rw [show 10 * (5 ^ (f + 1) * m) = 2 * 5 ^ (f + 2) * m by ring] at heq
  rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
  · omega
  · rw [mul_one] at heq
    exact two_five_pow f heq
  · by_cases hp : m.Prime
    · rcases f with _ | g
      · -- b = 2: if 5 ∣ m - 1 then 25 ∣ 5 * (m - 1), so 5 ∣ m + 1 as well, impossible.
        by_cases h5 : 5 ∣ m - 1
        · have := five_dvd_succ 0 m hp hcop (by rw [pow_one]; exact Nat.mul_dvd_mul_left 5 h5) heq
          omega
        · rw [show 2 * 5 ^ (0 + 2) * m = 50 * m by ring] at heq
          exact h1 m hp hcop h5 heq
      · -- b ≥ 3: 25 ∣ 5^(g+2), so 5 ∣ m + 1.
        have h25 : 25 ∣ 5 ^ (g + 1 + 1) * (m - 1) :=
          Dvd.dvd.mul_right ⟨5 ^ g, by ring⟩ _
        exact h2 (g + 1 + 2) m (by omega) hp hcop (five_dvd_succ (g + 1) m hp hcop h25 heq) heq
    · exact h3 (f + 2) m (by omega) hm hp hcop heq

end OMA.R_oeis_a110073_R1_H2_R1
