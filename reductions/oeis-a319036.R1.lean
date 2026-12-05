import OMAStatements.S_oeis_a319036

/-!
# A319036: consecutive triangular numbers with `2p` divisors, reduced to twin primes `2 * 3 ^ (p - 1) ± 1`

Source: https://oeis.org/A319036

Write `d(m)` for the number of divisors of `m`, and let `p` be prime with
`d(T(k)) = d(T(k+1)) = 2p`.

* `k = 2a`: `T(k) = a (2a+1)` and `T(k+1) = (a+1) (2a+1)` are products of coprime factors, so
  `d(a) = d(a+1) = e` and `e * d(2a+1) = 2p`. Then `e = 1` and `e = 2p` are impossible, `e = 2`
  forces `a = 2` and `p = 2`, and `e = p` with `p` odd makes `a` and `a + 1` both squares.
* `k = 2a+1`: `T(k) = (2a+1) (a+1)` and `T(k+1) = (2a+3) (a+1)`, so `d(2a+1) = d(2a+3) = e` and
  `e * d(a+1) = 2p`. Again `e = 1` and `e = 2p` are impossible, and `e = p` with `p` odd makes
  `2a+1` and `2a+3` two squares that differ by 2. The remaining case is `e = 2`: `2a+1` and `2a+3`
  are twin primes and `d(a+1) = p`, so `a + 1 = q ^ (p - 1)` for a prime `q`. One of `2a+1`, `2a+2`,
  `2a+3` is a multiple of 3; apart from `a ≤ 1` this forces `q = 3`, that is
  `2a+1 = 2 * 3 ^ (p - 1) - 1` and `2a+3 = 2 * 3 ^ (p - 1) + 1`.

For `p ≡ 5 (mod 6)` the number `2 * 3 ^ (p - 1) - 1` is a multiple of 7, hence not prime. So the
conjecture follows from the absence of twin primes `2 * 3 ^ (p - 1) ± 1` for primes `p ≡ 1 (mod 6)`,
split below by the class of `p` modulo 12. (For `p = 2, 3` the twins are `5, 7` and `17, 19`.)
-/

namespace OMA.R_oeis_a319036_R1

/-- If `u x + 1 = v y` then `x` and `y` are coprime. -/
theorem cop_of {x y u v : ℕ} (h : u * x + 1 = v * y) : Nat.Coprime x y := by
  have h1 : Nat.gcd x y ∣ u * x := (Nat.gcd_dvd_left x y).mul_left u
  have h2 : Nat.gcd x y ∣ v * y := (Nat.gcd_dvd_right x y).mul_left v
  rw [← h] at h2
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

/-- A prime has exactly two divisors. -/
theorem card_prime {q : ℕ} (hq : q.Prime) : q.divisors.card = 2 := by
  rw [hq.divisors]
  exact Finset.card_pair hq.one_lt.ne

/-- A number with a prime number `p` of divisors is `q ^ (p - 1)` for a prime `q`. -/
theorem eq_prime_pow_of_card {n p : ℕ} (hp : p.Prime) (h : n.divisors.card = p) :
    ∃ q : ℕ, q.Prime ∧ n = q ^ (p - 1) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.divisors_zero, Finset.card_empty] at h
    exact hp.ne_zero h.symm
  have hn1 : n ≠ 1 := by
    intro h1
    have := (Nat.divisors_card_eq_one_iff n).mpr h1
    exact hp.ne_one (h.symm.trans this)
  have hq : (n.minFac).Prime := Nat.minFac_prime hn1
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 n.minFac hq.ne_one
  have hcop : Nat.Coprime (n.minFac ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
  have hcard : (n.minFac ^ e).divisors.card * m.divisors.card = p := by
    rw [← hcop.card_divisors_mul, ← hnm]
    exact h
  have hpow : (n.minFac ^ e).divisors.card = e + 1 := by
    rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]
  rw [hpow] at hcard
  have he : e ≠ 0 := by
    intro he0
    rw [he0, pow_zero, one_mul] at hnm
    exact hm (hnm ▸ Nat.minFac_dvd n)
  have hdvd : e + 1 ∣ p := ⟨_, hcard.symm⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · omega
  · have hm1 : m.divisors.card = 1 := by
      have h2 : (e + 1) * m.divisors.card = (e + 1) * 1 := by rw [hcard, mul_one, h1]
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    have hmone : m = 1 := (Nat.divisors_card_eq_one_iff m).mp hm1
    rw [hmone, mul_one] at hnm
    have hep : e = p - 1 := by omega
    exact ⟨n.minFac, hq, hep ▸ hnm⟩

/-- A number with exactly two divisors is prime. -/
theorem prime_of_card_two {n : ℕ} (h : n.divisors.card = 2) : n.Prime := by
  obtain ⟨q, hq, hn⟩ := eq_prime_pow_of_card Nat.prime_two h
  rw [hn]
  simpa using hq

/-- A number with an odd prime number of divisors is a square. -/
theorem sq_of_card {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : n.divisors.card = p) :
    ∃ x : ℕ, n = x * x := by
  obtain ⟨q, _, hn⟩ := eq_prime_pow_of_card hp h
  obtain ⟨t, ht⟩ : ∃ t : ℕ, p - 1 = t + t := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact ⟨p / 2, by omega⟩
  exact ⟨q ^ t, by rw [hn, ht, pow_add]⟩

/-- Consecutive squares: only `0` and `1`. -/
theorem sq_succ {x y : ℕ} (h : x * x + 1 = y * y) : x = 0 := by
  have hxy : x < y := by
    by_contra hc
    have := Nat.mul_self_le_mul_self (not_lt.mp hc)
    omega
  have h1 := Nat.mul_self_le_mul_self (show x + 1 ≤ y from hxy)
  have e : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
  omega

/-- No two squares differ by 2. -/
theorem sq_add_two {x y : ℕ} (h : x * x + 2 = y * y) : False := by
  have hxy : x < y := by
    by_contra hc
    have := Nat.mul_self_le_mul_self (not_lt.mp hc)
    omega
  have h1 := Nat.mul_self_le_mul_self (show x + 1 ≤ y from hxy)
  have e : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
  have hx : x = 0 := by omega
  subst hx
  have hy : y < 2 := by
    by_contra hc
    have := Nat.mul_self_le_mul_self (not_lt.mp hc)
    omega
  interval_cases y
  omega

/-- The four ways to write `2p` as an ordered product. -/
theorem split {e f p : ℕ} (hp : p.Prime) (h : e * f = 2 * p) :
    (e = 1 ∧ f = 2 * p) ∨ (e = 2 ∧ f = p) ∨ (e = p ∧ f = 2) ∨ (e = 2 * p ∧ f = 1) := by
  have hpos := hp.pos
  have hdvd : p ∣ e * f := ⟨2, by rw [h, mul_comm]⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · have hgf : g * f = 2 := by
      have h3 : p * (g * f) = p * 2 := by
        calc p * (g * f) = p * g * f := by ring
          _ = 2 * p := h
          _ = p * 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hpos h3
    have hg : g ∣ 2 := ⟨f, hgf.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hg with rfl | rfl
    · right; right; left
      exact ⟨mul_one _, by omega⟩
    · right; right; right
      exact ⟨mul_comm _ _, by omega⟩
  · have hge : e * g = 2 := by
      have h3 : p * (e * g) = p * 2 := by
        calc p * (e * g) = e * (p * g) := by ring
          _ = 2 * p := h
          _ = p * 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hpos h3
    have hg : e ∣ 2 := ⟨g, hge.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hg with rfl | rfl
    · obtain rfl : g = 2 := by omega
      left
      exact ⟨rfl, mul_comm _ _⟩
    · obtain rfl : g = 1 := by omega
      right; left
      exact ⟨rfl, mul_one _⟩

/-- Two coprime factorizations sharing the factor `y`. -/
theorem common {x y z p : ℕ} (hp : p.Prime) (hxy : x.Coprime y) (hzy : z.Coprime y)
    (h1 : (x * y).divisors.card = 2 * p) (h2 : (z * y).divisors.card = 2 * p) :
    x.divisors.card = z.divisors.card ∧ x.divisors.card * y.divisors.card = 2 * p := by
  rw [hxy.card_divisors_mul] at h1
  rw [hzy.card_divisors_mul] at h2
  refine ⟨?_, h1⟩
  have hy : y.divisors.card ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    have := hp.pos
    omega
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hy) (h1.trans h2.symm)

/-- `3 ^ (p - 1) ≡ 4 (mod 7)` when `p ≡ 5 (mod 6)`. -/
theorem pow_mod_seven {p : ℕ} (h : p % 6 = 5) : 3 ^ (p - 1) % 7 = 4 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, p - 1 = 6 * t + 4 := ⟨p / 6, by omega⟩
  rw [ht, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- An odd number prime to 3 is `1` or `7` modulo 12, or `5` modulo 6. -/
theorem residue {p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    p % 12 = 1 ∨ p % 12 = 7 ∨ p % 6 = 5 := by
  have hr : p % 12 < 12 := Nat.mod_lt p (by norm_num)
  have e2 : p % 12 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
  have e3 : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by norm_num)
  have e6 : p % 12 % 6 = p % 6 := Nat.mod_mod_of_dvd p (by norm_num)
  rw [← e2] at h2
  rw [← e3] at h3
  rw [← e6]
  generalize p % 12 = r at *
  interval_cases r <;> omega

/-- No twin primes `2 * 3 ^ (p - 1) ± 1` for primes `p ≡ 1 (mod 12)`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 1 →
  (2 * 3 ^ (p - 1) - 1).Prime → ¬ (2 * 3 ^ (p - 1) + 1).Prime

/-- No twin primes `2 * 3 ^ (p - 1) ± 1` for primes `p ≡ 7 (mod 12)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 7 →
  (2 * 3 ^ (p - 1) - 1).Prime → ¬ (2 * 3 ^ (p - 1) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319036.main := by
  intro h1 h2 p hp hk
  obtain ⟨k, hk1, hk2⟩ := hk
  unfold OMA.S_oeis_a319036.T at hk1 hk2
  rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
  · -- k = 2a
    have t1 : 2 * a * (2 * a + 1) / 2 = a * (2 * a + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have t2 : (2 * a + 1) * (2 * a + 1 + 1) / 2 = (a + 1) * (2 * a + 1) := by
      have h3 : (2 * a + 1) * (2 * a + 1 + 1) = 2 * ((a + 1) * (2 * a + 1)) := by ring
      rw [h3]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [t1] at hk1
    rw [t2] at hk2
    have c1 : Nat.Coprime a (2 * a + 1) := cop_of (u := 2) (v := 1) (by ring)
    have c2 : Nat.Coprime (a + 1) (2 * a + 1) :=
      (cop_of (x := 2 * a + 1) (y := a + 1) (u := 1) (v := 2) (by ring)).symm
    obtain ⟨hez, hef⟩ := common hp c1 c2 hk1 hk2
    rcases split hp hef with ⟨he, _⟩ | ⟨he, hf⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · have a1 := (Nat.divisors_card_eq_one_iff a).mp he
      have a2 := (Nat.divisors_card_eq_one_iff (a + 1)).mp (hez ▸ he)
      omega
    · have pa : a.Prime := prime_of_card_two he
      have pb : (a + 1).Prime := prime_of_card_two (hez ▸ he)
      have ha : a = 2 := by
        rcases pa.eq_two_or_odd with h3 | h3
        · exact h3
        · rcases pb.eq_two_or_odd with h4 | h4
          · have := pa.two_le
            omega
          · omega
      subst ha
      have h5 : (2 * 2 + 1).divisors.card = 2 := card_prime (by norm_num)
      left
      omega
    · by_cases hp2 : p = 2
      · exact Or.inl hp2
      · obtain ⟨x, hx⟩ := sq_of_card hp hp2 he
        obtain ⟨y, hy⟩ := sq_of_card hp hp2 (hez ▸ he)
        have hx0 : x = 0 := sq_succ (x := x) (y := y) (by rw [← hx, ← hy])
        subst hx0
        rw [hx] at he
        rw [Nat.zero_mul, Nat.divisors_zero, Finset.card_empty] at he
        exact absurd he.symm hp.ne_zero
    · have hpos := hp.pos
      have hle := Nat.card_divisors_le_self a
      have hf1 : (2 * a + 1).divisors.card = 1 := by
        have h6 : 2 * p * (2 * a + 1).divisors.card = 2 * p * 1 := by rw [← he, hef, he, mul_one]
        exact Nat.eq_of_mul_eq_mul_left (by omega) h6
      have := (Nat.divisors_card_eq_one_iff (2 * a + 1)).mp hf1
      omega
  · -- k = 2a + 1
    have t1 : (2 * a + 1) * (2 * a + 1 + 1) / 2 = (2 * a + 1) * (a + 1) := by
      have h3 : (2 * a + 1) * (2 * a + 1 + 1) = 2 * ((2 * a + 1) * (a + 1)) := by ring
      rw [h3]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have t2 : (2 * a + 1 + 1) * (2 * a + 1 + 1 + 1) / 2 = (2 * a + 3) * (a + 1) := by
      have h3 : (2 * a + 1 + 1) * (2 * a + 1 + 1 + 1) = 2 * ((2 * a + 3) * (a + 1)) := by ring
      rw [h3]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [t1] at hk1
    rw [t2] at hk2
    have c1 : Nat.Coprime (2 * a + 1) (a + 1) := cop_of (u := 1) (v := 2) (by ring)
    have c2 : Nat.Coprime (2 * a + 3) (a + 1) :=
      (cop_of (x := a + 1) (y := 2 * a + 3) (u := 2) (v := 1) (by ring)).symm
    obtain ⟨hez, hef⟩ := common hp c1 c2 hk1 hk2
    rcases split hp hef with ⟨he, _⟩ | ⟨he, hf⟩ | ⟨he, _⟩ | ⟨he, hf⟩
    · have a1 := (Nat.divisors_card_eq_one_iff (2 * a + 1)).mp he
      have a2 := (Nat.divisors_card_eq_one_iff (2 * a + 3)).mp (hez ▸ he)
      omega
    · -- twin primes 2a+1, 2a+3 with d(a+1) = p
      have pa : (2 * a + 1).Prime := prime_of_card_two he
      have pb : (2 * a + 3).Prime := prime_of_card_two (hez ▸ he)
      obtain ⟨q, hq, hpow⟩ := eq_prime_pow_of_card hp hf
      have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · -- 3 ∣ 2a+3, so a = 0 and d(1) = p
        have hd : 3 ∣ 2 * a + 3 := by omega
        have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pb).mp hd
        have ha : a = 0 := by omega
        subst ha
        rw [Nat.zero_add, Nat.divisors_one, Finset.card_singleton] at hf
        exact absurd hf.symm hp.ne_one
      · -- 3 ∣ 2a+1, so a = 1 and d(2) = p
        have hd : 3 ∣ 2 * a + 1 := by omega
        have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pa).mp hd
        have ha : a = 1 := by omega
        subst ha
        have h5 : (1 + 1).divisors.card = 2 := card_prime Nat.prime_two
        left
        omega
      · -- 3 ∣ a+1 = q ^ (p - 1), so q = 3
        have hd : 3 ∣ q ^ (p - 1) := by
          rw [← hpow]
          omega
        have hq3 : 3 = q :=
          (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.prime_three.dvd_of_dvd_pow hd)
        subst hq3
        have e1 : 2 * 3 ^ (p - 1) - 1 = 2 * a + 1 := by
          rw [← hpow]
          omega
        have e2 : 2 * 3 ^ (p - 1) + 1 = 2 * a + 3 := by
          rw [← hpow]
          omega
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        by_cases hp3 : p = 3
        · exact Or.inr hp3
        exfalso
        have hodd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h4 | h4
          · exact absurd h4 hp2
          · exact h4
        have hmod3 : p % 3 ≠ 0 := by
          intro h4
          have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h4
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd3).symm
        have h12 : p % 12 = 1 ∨ p % 12 = 7 ∨ p % 6 = 5 := residue hodd hmod3
        rcases h12 with h4 | h4 | h4
        · exact h1 p hp h4 (e1 ▸ pa) (e2 ▸ pb)
        · exact h2 p hp h4 (e1 ▸ pa) (e2 ▸ pb)
        · -- 7 ∣ 2a+1
          have h7 := pow_mod_seven h4
          rw [← hpow] at h7
          have hd7 : 7 ∣ 2 * a + 1 := by omega
          have h8 := (Nat.prime_dvd_prime_iff_eq (by norm_num) pa).mp hd7
          omega
    · by_cases hp2 : p = 2
      · exact Or.inl hp2
      · obtain ⟨x, hx⟩ := sq_of_card hp hp2 he
        obtain ⟨y, hy⟩ := sq_of_card hp hp2 (hez ▸ he)
        exact (sq_add_two (x := x) (y := y) (by rw [← hx, ← hy])).elim
    · have ha := (Nat.divisors_card_eq_one_iff (a + 1)).mp hf
      have ha0 : a = 0 := by omega
      subst ha0
      have hpos := hp.pos
      have h5 : (2 * 0 + 1).divisors.card = 1 := by
        rw [Nat.mul_zero, Nat.zero_add, Nat.divisors_one, Finset.card_singleton]
      omega

end OMA.R_oeis_a319036_R1
