import OMAStatements.S_oeis_a131262
import Mathlib

-- Problem: A131262: a(n) = least index k such that A130654(k) = n.
-- Upstream: formal-conjectures statements/oeis-a131262.lean:0 (declaration OMA.S_oeis_a131262.main)
-- Proof idea. Write S(m) for the binary digit sum of m and v for the 2-adic valuation.
--   * von Staudt-Clausen gives v(B_{2k}) = -1 for k >= 1.
--   * Legendre gives v((2k)!) = 2k - S(2k), hence v(tanCoeff k) = S(2k) - 1 >= 0.
--   * For a nonzero rational r, v(r.num) = max (v r) 0, hence
--       A130654 k = (S(2k) - 1) - max (S(2k) - 1 - v(2k)) 0 = min (S(2k) - 1) (v(2k)).
--   * The least k >= 1 with min (S(2k) - 1) (v(2k)) = n has 2k = 2^n * (2^(n+1) - 1).

/-- Binary digit sum is at most the number of bits. -/
lemma OMA.a131262_dig_le : ∀ j m : ℕ, m < 2 ^ j → (Nat.digits 2 m).sum ≤ j := by
  intro j
  induction j with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this; simp
  | succ j ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · rw [Nat.digits_def' (by norm_num) hpos, List.sum_cons]
      rw [pow_succ] at hm
      have h1 : m / 2 < 2 ^ j := by omega
      have h2 := ih (m / 2) h1
      have h3 : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega

/-- Binary digit sum is less than the number of bits unless all bits are set. -/
lemma OMA.a131262_dig_lt : ∀ j m : ℕ, m + 1 < 2 ^ j → (Nat.digits 2 m).sum < j := by
  intro j
  induction j with
  | zero =>
    intro m hm
    simp at hm
  | succ j ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · rw [Nat.digits_def' (by norm_num) hpos, List.sum_cons]
      rw [pow_succ] at hm
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · have h1 : m / 2 < 2 ^ j := by omega
        have h2 := OMA.a131262_dig_le j (m / 2) h1
        omega
      · have h2 : m / 2 + 1 < 2 ^ j := by omega
        have h3 := ih (m / 2) h2
        omega

/-- Binary digit sum of `2^j - 1`. -/
lemma OMA.a131262_dig_ones : ∀ j : ℕ, (Nat.digits 2 (2 ^ j - 1)).sum = j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < 2 ^ j := by positivity
    have h : 2 ^ (j + 1) - 1 = 1 + 2 * (2 ^ j - 1) := by rw [pow_succ]; omega
    rw [h, Nat.digits_add 2 (by norm_num) 1 (2 ^ j - 1) (by norm_num) (Or.inl (by norm_num)),
      List.sum_cons, ih]
    omega

/-- Binary digit sum ignores trailing zeros. -/
lemma OMA.a131262_dig_shift (j m : ℕ) (hm : 0 < m) :
    (Nat.digits 2 (2 ^ j * m)).sum = (Nat.digits 2 m).sum := by
  rw [Nat.digits_base_pow_mul (by norm_num) hm]
  simp

/-- The 2-adic valuation of the numerator of a nonzero rational. -/
lemma OMA.a131262_num_val (r : ℚ) :
    (padicValInt 2 r.num : ℤ) = max (padicValRat 2 r) 0 := by
  have hdef : padicValRat 2 r = (padicValInt 2 r.num : ℤ) - (padicValNat 2 r.den : ℤ) := rfl
  by_cases h : 2 ∣ r.den
  · have hnum : ¬ ((2 : ℕ) : ℤ) ∣ r.num := by
      intro h2
      have hc := r.reduced
      have h3 : (2 : ℕ) ∣ r.num.natAbs := Int.natCast_dvd.mp h2
      have h4 := Nat.dvd_gcd h3 h
      rw [Nat.Coprime] at hc
      rw [hc] at h4
      omega
    have h0 : padicValInt 2 r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
    rw [hdef, h0]
    have h5 : ((0 : ℕ) : ℤ) - (padicValNat 2 r.den : ℤ) ≤ 0 := by omega
    rw [max_eq_right h5]
    simp
  · have h0 : padicValNat 2 r.den = 0 := padicValNat.eq_zero_of_not_dvd h
    rw [hdef, h0]
    have h5 : (0 : ℤ) ≤ (padicValInt 2 r.num : ℤ) - ((0 : ℕ) : ℤ) := by omega
    rw [max_eq_left h5]
    simp

/-- von Staudt-Clausen at the prime 2: `B_{2k}` has 2-adic valuation `-1`. -/
lemma OMA.a131262_bern (k : ℕ) (hk : 1 ≤ k) :
    bernoulli (2 * k) ≠ 0 ∧ padicValRat 2 (bernoulli (2 * k)) = -1 := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  have h2 : 2 ∈ (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two, by simp⟩
  rw [← Finset.add_sum_erase _ _ h2] at hz
  have hodd : ∃ b : ℕ, Odd b ∧ ∃ a : ℤ,
      (∑ p ∈ ((Finset.range (2 * k + 2)).filter
        (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)).erase 2, (1 : ℚ) / p) * b = a := by
    apply Finset.sum_induction _ (fun x : ℚ => ∃ b : ℕ, Odd b ∧ ∃ a : ℤ, x * b = a)
    · rintro x y ⟨b, hb, a, ha⟩ ⟨b', hb', a', ha'⟩
      refine ⟨b * b', hb.mul hb', a * b' + a' * b, ?_⟩
      push_cast
      rw [← ha, ← ha']; ring
    · exact ⟨1, odd_one, 0, by simp⟩
    · intro p hp
      rw [Finset.mem_erase, Finset.mem_filter] at hp
      obtain ⟨hne, -, hpr, -⟩ := hp
      refine ⟨p, hpr.odd_of_ne_two hne, 1, ?_⟩
      have : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      field_simp
      simp
  obtain ⟨b, hb, a, ha⟩ := hodd
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := by rintro rfl; simp at hb
    exact_mod_cast this
  have hB : bernoulli (2 * k) * (2 * b) = ((2 * z * b - b - 2 * a : ℤ) : ℚ) := by
    push_cast
    rw [← ha, hz]
    push_cast
    ring
  have hc : Odd (2 * z * b - b - 2 * a : ℤ) := by
    obtain ⟨m, hm⟩ := hb
    refine ⟨z * b - a - m - 1, ?_⟩
    rw [hm]; push_cast; ring
  have hc2 : ¬ ((2 : ℕ) : ℤ) ∣ (2 * z * b - b - 2 * a : ℤ) := by
    intro hd
    have := Int.odd_iff.mp hc
    push_cast at hd
    omega
  have hc0 : ((2 * z * b - b - 2 * a : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have : (2 * z * b - b - 2 * a : ℤ) = 0 := by exact_mod_cast h0
    rw [this] at hc2
    exact hc2 (dvd_zero _)
  have h2b0 : (((2 * b : ℕ)) : ℚ) ≠ 0 := by push_cast; positivity
  have hBeq : bernoulli (2 * k) = ((2 * z * b - b - 2 * a : ℤ) : ℚ) / ((2 * b : ℕ) : ℚ) := by
    rw [eq_div_iff h2b0, ← hB]; push_cast; ring
  have hbodd : ¬ 2 ∣ b := by
    intro hd
    have := Nat.odd_iff.mp hb
    omega
  have hb0' : b ≠ 0 := by rintro rfl; simp at hb
  refine ⟨?_, ?_⟩
  · rw [hBeq]; exact div_ne_zero hc0 h2b0
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [hBeq, padicValRat.div hc0 h2b0, padicValRat.of_int, padicValRat.of_nat,
      padicValInt.eq_zero_of_not_dvd hc2, padicValNat.mul (by norm_num) hb0',
      padicValNat_self, padicValNat.eq_zero_of_not_dvd hbodd]
    norm_num

/-- 2-adic valuation of the tangent coefficient. -/
lemma OMA.a131262_tan (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_oeis_a131262.tanCoeff k ≠ 0 ∧ 1 ≤ (Nat.digits 2 (2 * k)).sum ∧
      padicValRat 2 (OMA.S_oeis_a131262.tanCoeff k) = ((Nat.digits 2 (2 * k)).sum : ℤ) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hB0, hBv⟩ := OMA.a131262_bern k hk
  have hS1 : (2 - 1) * padicValNat 2 (2 * k).factorial = 2 * k - (Nat.digits 2 (2 * k)).sum :=
    sub_one_mul_padicValNat_factorial (2 * k)
  have hS2 : (2 - 1) * padicValNat 2 (2 * k).factorial < 2 * k :=
    sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 2) (n := 2 * k) (by omega)
  have hS3 := Nat.digit_sum_le 2 (2 * k)
  have hfact : (padicValNat 2 (2 * k).factorial : ℤ) = 2 * k - ((Nat.digits 2 (2 * k)).sum : ℤ) := by
    omega
  have hSpos : 1 ≤ (Nat.digits 2 (2 * k)).sum := by omega
  have hm1 : ((-1 : ℚ)) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2p : ((2 : ℚ)) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hoddZ : ¬ ((2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ (2 * k) - 1) := by
    intro hd
    have h1 : ((2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * k) := by
      push_cast
      exact dvd_pow_self 2 (by omega)
    have h3 := (Int.dvd_sub h1 hd)
    simp at h3
  have hMeq : ((2 : ℚ)) ^ (2 * k) - 1 = (((2 : ℤ) ^ (2 * k) - 1 : ℤ) : ℚ) := by push_cast; ring
  have hM0 : ((2 : ℚ)) ^ (2 * k) - 1 ≠ 0 := by
    rw [hMeq]
    intro h0
    have : ((2 : ℤ) ^ (2 * k) - 1 : ℤ) = 0 := by exact_mod_cast h0
    rw [this] at hoddZ
    exact hoddZ (dvd_zero _)
  have hMv : padicValRat 2 (((2 : ℚ)) ^ (2 * k) - 1) = 0 := by
    rw [hMeq, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hoddZ]
    simp
  have hF0 : (((2 * k).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hm1v : padicValRat 2 (((-1 : ℚ)) ^ (k - 1)) = 0 := by
    rw [padicValRat.pow, padicValRat.neg, padicValRat.one]; simp
  have h2v : padicValRat 2 (((2 : ℚ)) ^ (2 * k)) = 2 * k := by
    rw [padicValRat.pow]
    have : padicValRat 2 (2 : ℚ) = 1 := by
      have := padicValRat.self (p := 2) (by norm_num)
      simpa using this
    rw [this]; push_cast; ring
  unfold OMA.S_oeis_a131262.tanCoeff
  refine ⟨?_, hSpos, ?_⟩
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1 h2p) hM0) hB0) hF0
  · rw [padicValRat.div (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1 h2p) hM0) hB0) hF0,
      padicValRat.mul (mul_ne_zero (mul_ne_zero hm1 h2p) hM0) hB0,
      padicValRat.mul (mul_ne_zero hm1 h2p) hM0,
      padicValRat.mul hm1 h2p, hm1v, h2v, hMv, hBv, padicValRat.of_nat, hfact]
    ring

/-- Closed form of A130654 in terms of the binary digit sum and the 2-adic valuation. -/
lemma OMA.a131262_formula (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ (Nat.digits 2 (2 * k)).sum ∧
    OMA.S_oeis_a131262.A130654 k = ((Nat.digits 2 (2 * k)).sum : ℤ) - 1 -
      max (((Nat.digits 2 (2 * k)).sum : ℤ) - 1 - (padicValNat 2 (2 * k) : ℤ)) 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ht0, hS, htv⟩ := OMA.a131262_tan k hk
  refine ⟨hS, ?_⟩
  have hk0 : ((2 : ℚ) * (k : ℚ)) ≠ 0 := by
    have : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    positivity
  have hl0 : OMA.S_oeis_a131262.tanCoeff k / (2 * k) ≠ 0 := div_ne_zero ht0 hk0
  have hn1 : ((OMA.S_oeis_a131262.tanCoeff k).num : ℚ) ≠ 0 := by
    exact_mod_cast Rat.num_ne_zero.mpr ht0
  have hn2 : ((OMA.S_oeis_a131262.tanCoeff k / (2 * k)).num : ℚ) ≠ 0 := by
    exact_mod_cast Rat.num_ne_zero.mpr hl0
  have hkv : padicValRat 2 ((2 : ℚ) * (k : ℚ)) = (padicValNat 2 (2 * k) : ℤ) := by
    rw [← padicValRat.of_nat]; push_cast; rfl
  unfold OMA.S_oeis_a131262.A130654 OMA.S_oeis_a131262.logSecCoeff
  rw [padicValRat.div hn1 hn2, padicValRat.of_int, padicValRat.of_int,
    OMA.a131262_num_val, OMA.a131262_num_val, padicValRat.div ht0 hk0, htv, hkv]
  have : (0 : ℤ) ≤ ((Nat.digits 2 (2 * k)).sum : ℤ) - 1 := by omega
  rw [max_eq_left this]

theorem OMA.solution : type_of% @OMA.S_oeis_a131262.main := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- n = 0: the least index is 1
    have hval : 2 ^ (2 * 0) - 2 ^ 0 / 2 = 1 := by norm_num
    rw [hval]
    constructor
    · refine ⟨le_refl 1, ?_⟩
      obtain ⟨-, hF⟩ := OMA.a131262_formula 1 (le_refl 1)
      rw [hF]
      have h1 : (Nat.digits 2 (2 * 1)).sum = 1 := by norm_num
      have h2 : padicValNat 2 (2 * 1) = 1 := by
        rw [mul_one]; exact padicValNat_self
      rw [h1, h2]
      norm_num
    · rintro k ⟨hk, -⟩
      exact hk
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hQ : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
    have e1 : 2 ^ (2 * (m + 1)) = 4 * (2 ^ m * 2 ^ m) := by ring
    have e2 : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ]; omega
    have e3 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
    have e4 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hk0 : 2 * (2 ^ (2 * (m + 1)) - 2 ^ (m + 1) / 2) =
        2 ^ (m + 1) * (2 ^ (m + 1 + 1) - 1) := by
      rw [e1, e2, e3, e4]
      have h1 : 1 ≤ 4 * 2 ^ m := by omega
      have h2 : 2 ^ m ≤ 4 * (2 ^ m * 2 ^ m) := by omega
      zify [h1, h2]
      ring
    have hodd : ¬ 2 ∣ (2 ^ (m + 1 + 1) - 1) := by
      rw [e3]; omega
    have hpos : 0 < 2 ^ (m + 1 + 1) - 1 := by rw [e3]; omega
    constructor
    · have hk1 : 1 ≤ 2 ^ (2 * (m + 1)) - 2 ^ (m + 1) / 2 := by
        rw [e1, e2]; omega
      refine ⟨hk1, ?_⟩
      obtain ⟨-, hF⟩ := OMA.a131262_formula _ hk1
      rw [hF, hk0, OMA.a131262_dig_shift _ _ hpos, OMA.a131262_dig_ones,
        padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hodd]
      rw [max_eq_right (by omega)]
      omega
    · rintro k ⟨hk, hA⟩
      obtain ⟨hS, hF⟩ := OMA.a131262_formula k hk
      rw [hF] at hA
      have hc : m + 1 ≤ padicValNat 2 (2 * k) := by
        rcases le_total (((Nat.digits 2 (2 * k)).sum : ℤ) - 1 - (padicValNat 2 (2 * k) : ℤ)) 0
          with h | h
        · rw [max_eq_right h] at hA
          omega
        · rw [max_eq_left h] at hA
          omega
      have hS' : m + 1 + 1 ≤ (Nat.digits 2 (2 * k)).sum := by
        rcases le_total (((Nat.digits 2 (2 * k)).sum : ℤ) - 1 - (padicValNat 2 (2 * k) : ℤ)) 0
          with h | h
        · rw [max_eq_right h] at hA
          omega
        · rw [max_eq_left h] at hA
          omega
      have hdvd : 2 ^ (m + 1) ∣ 2 * k :=
        (padicValNat_dvd_iff_le (by omega)).mpr hc
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · simp at hq; omega
        · exact h
      rw [hq, OMA.a131262_dig_shift _ _ hq0] at hS'
      have hq1 : ¬ (q + 1 < 2 ^ (m + 1 + 1)) := by
        intro hlt
        have := OMA.a131262_dig_lt _ _ hlt
        omega
      have hq2 : 2 ^ (m + 1 + 1) - 1 ≤ q := by omega
      have h3 : 2 ^ (m + 1) * (2 ^ (m + 1 + 1) - 1) ≤ 2 * k := by
        rw [hq]; exact Nat.mul_le_mul_left _ hq2
      rw [← hk0] at h3
      show 2 ^ (2 * (m + 1)) - 2 ^ (m + 1) / 2 ≤ k
      omega
