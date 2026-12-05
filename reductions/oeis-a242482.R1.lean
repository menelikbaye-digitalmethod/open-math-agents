import OMAStatements.S_oeis_a242482

-- Reduction oeis-a242482.R1 of A242482: Numbers n such that A242481(n) = ((n*(n+1)/2) mod n + sigma(n) mod n + antisigma(n) mod n) / n = 1.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * With T = n(n+1)/2 and s = sigma(n) (so s <= T), s mod n + (T - s) mod n is T mod n or
--   T mod n + n. For even n, T mod n = n/2, so A242481(n) is 1 or 2 and the claim holds.
--   For odd n, T mod n = 0, so A242481(n) is 0 or 1, and it is 0 exactly when n divides sigma(n).
-- * Hence the claim is equivalent to: no odd n >= 2 divides sigma(n) (no odd multiply perfect
--   number other than 1).
-- * sigma(n) = k n is impossible for k = 0, 1 (sigma(n) >= n + 1), and for every k >= 2 when n
--   has at most two distinct prime factors: sigma(p^a) (p - 1) < p^(a+1) gives
--   k (p - 1) < p, resp. k (p - 1)(q - 1) < p q, which fails for k >= 2 and odd primes p != q.
-- Left open: odd n with at least three distinct prime factors, split into k = 2 (odd perfect
-- numbers, H1) and k >= 3 (H2).

namespace OMA.R_oeis_a242482_R1

/-- No odd number with at least three distinct prime factors is perfect. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card →
  ArithmeticFunction.sigma 1 n ≠ 2 * n

/-- No odd number with at least three distinct prime factors has sigma(n) = k n with k >= 3. -/
def H2 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ n.primeFactors.card → 3 ≤ k →
  ArithmeticFunction.sigma 1 n ≠ k * n

lemma geom (c m : ℕ) : (∑ i ∈ Finset.range m, (c + 1) ^ i) * c + 1 = (c + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ, mul_add, mul_one]
    linarith [ih]

lemma sigma_pp (p a : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ a) * (p - 1) + 1 = p ^ a * p := by
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.add_sub_cancel, ← pow_succ]
  exact geom c (a + 1)

lemma succ_le_sigma (n : ℕ) (hn : 2 ≤ n) : n + 1 ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 (by omega)
  have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
  omega

lemma sigma_le_T (n : ℕ) : ArithmeticFunction.sigma 1 n ≤ n * (n + 1) / 2 := by
  rw [ArithmeticFunction.sigma_one_apply]
  calc ∑ d ∈ n.divisors, d ≤ ∑ d ∈ Finset.range (n + 1), d :=
        Finset.sum_le_sum_of_subset
          (fun d hd => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.divisor_le hd)))
    _ = n * (n + 1) / 2 := by
        rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

lemma mod_split (n s T : ℕ) (hn : 0 < n) (h : s ≤ T) :
    s % n + (T - s) % n = T % n ∨ s % n + (T - s) % n = T % n + n := by
  have e : T = s + (T - s) := by omega
  have hm := Nat.add_mod s (T - s) n
  rw [← e] at hm
  have h1 := Nat.mod_lt s hn
  have h2 := Nat.mod_lt (T - s) hn
  have h3 : s % n + (T - s) % n < n + n := by omega
  generalize s % n + (T - s) % n = r at hm h3 ⊢
  rw [hm]
  by_cases hr : r < n
  · left
    rw [Nat.mod_eq_of_lt hr]
  · right
    have hge : n ≤ r := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

lemma T_even (j : ℕ) : (j + j) * (j + j + 1) / 2 = j + (j + j) * j := by
  rw [show (j + j) * (j + j + 1) = 2 * (j + (j + j) * j) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

lemma T_odd (j : ℕ) : (2 * j + 1) * (2 * j + 1 + 1) / 2 = (2 * j + 1) * (j + 1) := by
  rw [show (2 * j + 1) * (2 * j + 1 + 1) = 2 * ((2 * j + 1) * (j + 1)) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- A prime power is never multiply perfect with ratio `k ≥ 2`. -/
lemma one_prime (p a k : ℕ) (hp : p.Prime) (hk : 2 ≤ k)
    (h : ArithmeticFunction.sigma 1 (p ^ a) = p ^ a * k) : False := by
  have e := sigma_pp p a hp
  rw [h] at e
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  have hc : 1 ≤ c := by have := hp.two_le; omega
  rw [Nat.add_sub_cancel] at e
  have hX : 0 < (c + 1) ^ a := pow_pos (by omega) a
  nlinarith [Nat.mul_le_mul_left ((c + 1) ^ a * c) hk, Nat.mul_le_mul_left ((c + 1) ^ a) hc]

/-- A product of powers of two distinct odd primes is never multiply perfect with ratio
`k ≥ 2`. -/
lemma two_primes (p q a b k : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hpq : p ≠ q) (hk : 2 ≤ k)
    (h : ArithmeticFunction.sigma 1 (p ^ a) * ArithmeticFunction.sigma 1 (q ^ b) =
      p ^ a * q ^ b * k) : False := by
  have e1 := sigma_pp p a hp
  have e2 := sigma_pp q b hq
  generalize ArithmeticFunction.sigma 1 (p ^ a) = A at e1 h
  generalize ArithmeticFunction.sigma 1 (q ^ b) = B at e2 h
  generalize p ^ a = X at e1 h
  generalize q ^ b = Y at e2 h
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e1 e2
  have h1 : A * c < X * (c + 1) := by omega
  have h2 : B * d < Y * (d + 1) := by omega
  have h3 := mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
  have h4 : A * c * (B * d) = X * Y * (k * c * d) := by
    rw [show A * c * (B * d) = A * B * (c * d) by ring, h]
    ring
  have h5 : X * (c + 1) * (Y * (d + 1)) = X * Y * ((c + 1) * (d + 1)) := by ring
  rw [h4, h5] at h3
  have h6 := lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
  have hcd : c ≠ d := fun hcd => hpq (by rw [hcd])
  have hkcd := Nat.mul_le_mul_right (c * d) hk
  rcases lt_or_gt_of_ne hcd with hlt | hlt
  · nlinarith
  · nlinarith

lemma odd_prime_of_mem (n p : ℕ) (hn : Odd n) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  rcases hpp.eq_two_or_odd with h2 | h2
  · exfalso
    rw [h2] at hdvd
    obtain ⟨i, hi⟩ := hn
    omega
  · have := hpp.two_le
    omega

/-- Under H1 and H2, no odd `n ≥ 2` divides `sigma(n)`. -/
lemma not_dvd (h1 : H1) (h2 : H2) (n : ℕ) (hodd : Odd n) (hn : 2 ≤ n) :
    ¬ n ∣ ArithmeticFunction.sigma 1 n := by
  rintro ⟨k, hk⟩
  have hsucc := succ_le_sigma n hn
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hlt : n * k ≤ n * 1 := Nat.mul_le_mul_left n (by omega)
    omega
  by_cases hc : 3 ≤ n.primeFactors.card
  · obtain rfl | hk3 : k = 2 ∨ 3 ≤ k := by omega
    · exact h1 n hodd hc (by rw [hk]; ring)
    · exact h2 n k hodd hc hk3 (by rw [hk]; ring)
  have hn0 : n ≠ 0 := by omega
  have hc0 : n.primeFactors.card ≠ 0 := by
    rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
    exact Nat.nonempty_primeFactors.2 (by omega)
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  have hsig := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hn0
  rcases (by omega : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2) with hc1 | hc2
  · obtain ⟨p, hp1⟩ := Finset.card_eq_one.mp hc1
    have hpm : p ∈ n.primeFactors := by rw [hp1]; exact Finset.mem_singleton_self p
    simp only [Finsupp.prod, Nat.support_factorization, hp1, Finset.prod_singleton]
      at hfac hsig
    refine one_prime p (n.factorization p) k (Nat.prime_of_mem_primeFactors hpm) hk2 ?_
    rw [← hsig, hk, hfac]
  · obtain ⟨p, q, hpq, hpq1⟩ := Finset.card_eq_two.mp hc2
    have hpm : p ∈ n.primeFactors := by rw [hpq1]; simp
    have hqm : q ∈ n.primeFactors := by rw [hpq1]; simp
    simp only [Finsupp.prod, Nat.support_factorization, hpq1, Finset.prod_pair hpq]
      at hfac hsig
    refine two_primes p q (n.factorization p) (n.factorization q) k
      (Nat.prime_of_mem_primeFactors hpm) (Nat.prime_of_mem_primeFactors hqm)
      (odd_prime_of_mem n p hodd hpm) (odd_prime_of_mem n q hodd hqm) hpq hk2 ?_
    rw [← hsig, hk, hfac]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242482.main := by
  intro h1 h2 n hn
  have hn0 : 0 < n := by omega
  have hsplit := mod_split n (ArithmeticFunction.sigma 1 n) (n * (n + 1) / 2) hn0
    (sigma_le_T n)
  have hA : n * (n + 1) / 2 % n + ArithmeticFunction.sigma 1 n % n
      + (n * (n + 1) / 2 - ArithmeticFunction.sigma 1 n) % n = n ∨
      n * (n + 1) / 2 % n + ArithmeticFunction.sigma 1 n % n
      + (n * (n + 1) / 2 - ArithmeticFunction.sigma 1 n) % n = 2 * n := by
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hT : n * (n + 1) / 2 % n = j := by
        subst hj
        rw [T_even, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · have hT : n * (n + 1) / 2 % n = 0 := by
        subst hj
        rw [T_odd, Nat.mul_mod_right]
      have hnd : ArithmeticFunction.sigma 1 n % n ≠ 0 := fun h0 =>
        not_dvd h1 h2 n ⟨j, hj⟩ hn (Nat.dvd_of_mod_eq_zero h0)
      omega
  have hv : OMA.S_oeis_a242482.A242481 n = 1 ∨ OMA.S_oeis_a242482.A242481 n = 2 := by
    unfold OMA.S_oeis_a242482.A242481
    rcases hA with h | h
    · left
      rw [h, Nat.div_self hn0]
    · right
      rw [h, Nat.mul_div_cancel 2 hn0]
  show (1 ≤ n ∧ OMA.S_oeis_a242482.A242481 n = 1) ↔
    ¬ (1 ≤ n ∧ OMA.S_oeis_a242482.A242481 n = 2)
  constructor
  · rintro ⟨_, ha⟩ ⟨_, hb⟩
    omega
  · intro hneg
    refine ⟨by omega, ?_⟩
    rcases hv with h | h
    · exact h
    · exact absurd ⟨by omega, h⟩ hneg

end OMA.R_oeis_a242482_R1
