import OMAStatements.S_oeis_a363657

/-! Divisor-product records, after Simon K. Jensen's Conjecture 1 in
https://www.simonjensen.com/pdf/On_an_extended_divisor_product_summatory_function.pdf. -/

namespace JensenDivisorRecords

private abbrev tau (n : ℕ) := n.divisors.card

private theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : tau (p ^ a) = a + 1 := by
  simp [tau, Nat.divisors_prime_pow hp]

private theorem tau_pow_factor {p r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) (a : ℕ) :
    tau (p ^ a * r) = (a + 1) * tau r := by
  rw [show tau (p ^ a * r) = tau (p ^ a) * tau r from
    ((hp.coprime_iff_not_dvd.mpr hr).pow_left a).card_divisors_mul, tau_prime_pow hp]

private theorem square_of_odd_tau (n : ℕ) : Odd (tau n) → ∃ s : ℕ, n = s * s := by
  induction n using Nat.recOnPrimePow with
  | zero => exact fun _ => ⟨0, rfl⟩
  | one => exact fun _ => ⟨1, rfl⟩
  | prime_pow_mul r p a hp hr _ ih =>
    intro h
    rw [tau_pow_factor hp hr, Nat.odd_mul] at h
    obtain ⟨s, hs⟩ := ih h.2
    obtain ⟨j, hj⟩ := h.1
    have ha : a = j + j := by omega
    refine ⟨p ^ j * s, ?_⟩
    rw [ha, pow_add, hs]
    ring

private theorem tau_two_factors {p r : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p)
    (h2r : ¬ 2 ∣ r) (hpr : ¬ p ∣ r) (a b : ℕ) :
    tau (2 ^ a * (p ^ b * r)) = (a + 1) * (b + 1) * tau r := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_right b
  have hn : ¬ 2 ∣ p ^ b * r :=
    Nat.prime_two.coprime_iff_not_dvd.mp (hc.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr h2r))
  rw [tau_pow_factor Nat.prime_two hn, tau_pow_factor hp hpr, Nat.mul_assoc]

private theorem dominates_of_near {n m : ℕ} (hn : 65536 ≤ n) (hm : 0 < m)
    (hnear : n ≤ 2 * m) (hcount : 16 * tau n ≤ 15 * tau m) :
    n ^ tau n ≤ m ^ tau m := by
  have step₁ : 65536 * n ^ 15 ≤ n ^ 16 := by
    calc
      _ ≤ n * n ^ 15 := Nat.mul_le_mul_right _ hn
      _ = _ := by ring
  have step₂ := Nat.pow_le_pow_left hnear 16
  rw [mul_pow] at step₂
  norm_num1 at step₂
  have hb : n ^ 15 ≤ m ^ 16 := by omega
  have h : (n ^ tau n) ^ 15 ≤ (m ^ tau m) ^ 15 := by
    calc
      _ = (n ^ 15) ^ tau n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (m ^ 16) ^ tau n := Nat.pow_le_pow_left hb _
      _ = m ^ (16 * tau n) := (pow_mul _ _ _).symm
      _ ≤ m ^ (15 * tau m) := Nat.pow_le_pow_right hm hcount
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_left (by decide : 15 ≠ 0)).mp h

private theorem replace_by_two {p r a b j : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p)
    (h2r : ¬ 2 ∣ r) (hpr : ¬ p ∣ r) (hr : 0 < r)
    (hlo : 2 ^ j < p) (hhi : p ≤ 2 * 2 ^ j)
    (hn : 65536 ≤ 2 ^ a * (p ^ (b + 1) * r))
    (hgain : 16 * ((a + 1) * (b + 2)) ≤ 15 * ((a + j + 1) * (b + 1))) :
    ∃ m : ℕ, 0 < m ∧ m < 2 ^ a * (p ^ (b + 1) * r) ∧
      (2 ^ a * (p ^ (b + 1) * r)) ^ tau (2 ^ a * (p ^ (b + 1) * r)) ≤ m ^ tau m := by
  let c := 2 ^ a * (p ^ b * r)
  let m := 2 ^ (a + j) * (p ^ b * r)
  have hpos := hp.pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hn' : 2 ^ a * (p ^ (b + 1) * r) = c * p := by dsimp [c]; rw [pow_succ]; ring
  have hm' : m = c * 2 ^ j := by dsimp [m, c]; rw [pow_add]; ring
  refine ⟨m, hm, ?_, dominates_of_near hn hm ?_ ?_⟩
  · rw [hm', hn']; exact Nat.mul_lt_mul_of_pos_left hlo hc
  · rw [hm', hn']; calc
      _ ≤ c * (2 * 2 ^ j) := Nat.mul_le_mul_left _ hhi
      _ = _ := by ring
  · dsimp [m]
    rw [tau_two_factors hp hodd h2r hpr, tau_two_factors hp hodd h2r hpr]
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (tau r) hgain

private theorem replace_by_new_prime {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd : ¬ 2 ∣ p) (h2r : ¬ 2 ∣ r) (hpr : ¬ p ∣ r) (hr : 0 < r)
    (hlo : p < q) (hhi : q < 2 * p) (hqN : ¬ q ∣ 2 ^ (a + 1) * (p ^ (b + 1) * r))
    (hn : 65536 ≤ 2 ^ (a + 1) * (p ^ (b + 1) * r))
    (hgain : 16 * ((a + 2) * (b + 2)) ≤ 15 * (2 * ((a + 1) * (b + 1)))) :
    ∃ m : ℕ, 0 < m ∧ m < 2 ^ (a + 1) * (p ^ (b + 1) * r) ∧
      (2 ^ (a + 1) * (p ^ (b + 1) * r)) ^ tau (2 ^ (a + 1) * (p ^ (b + 1) * r)) ≤
        m ^ tau m := by
  let c := 2 ^ a * (p ^ b * r)
  have hp' := hp.pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hN : 2 ^ (a + 1) * (p ^ (b + 1) * r) = c * (2 * p) := by
    dsimp [c]; simp only [pow_succ]; ring
  have hqc : ¬ q ∣ c := fun h => hqN (hN ▸ dvd_mul_of_dvd_left h _)
  have hcount : tau (q * c) = 2 * tau c := by
    simpa using tau_pow_factor hq hqc 1
  have hm := Nat.mul_pos hq.pos hc
  refine ⟨q * c, hm, ?_, dominates_of_near hn hm ?_ ?_⟩
  · rw [hN, Nat.mul_comm q c]; exact Nat.mul_lt_mul_of_pos_left hhi hc
  · rw [hN]; calc
      _ ≤ c * (2 * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlo.le)
      _ = _ := by ring
  · rw [hcount, tau_two_factors hp hodd h2r hpr]
    dsimp [c]
    rw [tau_two_factors hp hodd h2r hpr]
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (tau r) hgain

private theorem mixed_gain {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 3 ≤ a ∨ 3 ≤ b) :
    16 * ((a + 2) * (b + 2)) ≤ 15 * (2 * ((a + 1) * (b + 1))) := by
  rcases h with h | h
  · have i : 4 * (a + 2) ≤ 5 * (a + 1) := by omega
    have j : 2 * (b + 2) ≤ 3 * (b + 1) := by omega
    nlinarith only [Nat.mul_le_mul i j]
  · have i : 2 * (a + 2) ≤ 3 * (a + 1) := by omega
    have j : 4 * (b + 2) ≤ 5 * (b + 1) := by omega
    nlinarith only [Nat.mul_le_mul i j]

private theorem dyadic_below {p : ℕ} (hp : 3 ≤ p) (ho : ¬ 2 ∣ p) :
    ∃ j : ℕ, 1 ≤ j ∧ (5 ≤ p → 2 ≤ j) ∧ 2 ^ j < p ∧ p ≤ 2 * 2 ^ j := by
  let j := Nat.log 2 p
  have low : 2 ^ j ≤ p := Nat.pow_log_le_self 2 (by omega)
  have high : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hj : 1 ≤ j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he] at high
    norm_num at high
    omega
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · intro h5
    by_contra! h
    have he : j = 1 := by omega
    rw [he] at high
    norm_num at high
    omega
  · refine lt_of_le_of_ne low ?_
    intro he
    exact ho (he ▸ dvd_pow_self 2 (by omega : j ≠ 0))
  · rw [pow_succ] at high
    omega

private theorem pure_two {a : ℕ} (hn : 65536 ≤ 2 ^ a) :
    ∃ m : ℕ, 0 < m ∧ m < 2 ^ a ∧ (2 ^ a) ^ tau (2 ^ a) ≤ m ^ tau m := by
  have ha : 4 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at hn
  let b := a - 2
  have hab : a = b + 2 := by dsimp [b]; omega
  have hpow : 2 ^ a = 4 * 2 ^ b := by rw [hab, pow_add]; ring
  have hb : 0 < 2 ^ b := by positivity
  have hm : 0 < 3 * 2 ^ b := by positivity
  refine ⟨3 * 2 ^ b, hm, ?_, dominates_of_near hn hm ?_ ?_⟩
  · omega
  · omega
  · have hcop := (show Nat.Coprime 3 2 by decide).pow_right b
    rw [show tau (3 * 2 ^ b) = tau 3 * tau (2 ^ b) from hcop.card_divisors_mul,
      tau_prime_pow Nat.prime_two, tau_prime_pow Nat.prime_two]
    have three : tau 3 = 2 := by simpa using tau_prime_pow (by decide : Nat.Prime 3) 1
    rw [three]
    omega

private theorem large_case {n : ℕ} (hn : 65536 ≤ n) (hnodd : Odd (tau n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n ^ tau n ≤ m ^ tau m := by
  obtain ⟨a, s, h2s, hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by decide)
  have hspos : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    simp [he] at hs
    omega
  by_cases hs1 : s = 1
  · rw [hs1, mul_one] at hs
    rw [hs] at hn ⊢
    exact pure_two hn
  have hset : s.primeFactors.Nonempty :=
    ⟨s.minFac, (Nat.minFac_prime hs1).mem_primeFactors (Nat.minFac_dvd s) hspos.ne'⟩
  let p := s.primeFactors.max' hset
  obtain ⟨hp, hps, _⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem s.primeFactors hset)
  change p.Prime at hp
  change p ∣ s at hps
  have hmax {q : ℕ} (hq : q.Prime) (hqs : q ∣ s) : q ≤ p :=
    Finset.le_max' _ _ (hq.mem_primeFactors hqs hspos.ne')
  have hodd : ¬ 2 ∣ p := fun h => h2s (h.trans hps)
  have hpne : p ≠ 2 := by rintro he; apply hodd; rw [he]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨B, r, hpr, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hspos.ne' p hp.ne_one
  have h2r : ¬ 2 ∣ r := fun h => h2s (hfac ▸ dvd_mul_of_dvd_right h _)
  have hr : 0 < r := by
    by_contra! h
    have he : r = 0 := by omega
    simp [he] at hfac
    omega
  have hnfac : n = 2 ^ a * (p ^ B * r) := hs.trans (congrArg (fun z => 2 ^ a * z) hfac)
  rw [hnfac, tau_two_factors hp hodd h2r hpr, Nat.odd_mul, Nat.odd_mul] at hnodd
  obtain ⟨u, hu⟩ := hnodd.1.1
  obtain ⟨v, hv⟩ := hnodd.1.2
  rw [hnfac] at hn ⊢
  cases B with
  | zero => simp only [pow_zero, one_mul] at hfac; exact (hpr (hfac ▸ hps)).elim
  | succ b =>
    have hb : 1 ≤ b := by omega
    obtain ⟨j, hj, hj5, hlow, hhigh⟩ := dyadic_below hp3 hodd
    cases a with
    | zero =>
      apply replace_by_two hp hodd h2r hpr hr hlow hhigh hn
      have hmul := Nat.mul_le_mul_right (b + 1) (show 30 ≤ 15 * (0 + j + 1) by omega)
      nlinarith only [hmul, hb]
    | succ a =>
      have ha : 1 ≤ a := by omega
      by_cases big : 3 ≤ a ∨ 3 ≤ b
      · obtain ⟨q, hq, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
        have hqne : q ≠ 2 := by omega
        have h2q : ¬ 2 ∣ q := fun h => hqne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
        have hstrict : q < 2 * p := lt_of_le_of_ne hqle (by
          intro he
          exact h2q (he ▸ dvd_mul_right 2 p))
        apply replace_by_new_prime hp hq hodd h2r hpr hr hpq hstrict _ hn (mixed_gain ha hb big)
        rw [← hfac]
        intro hd
        rcases hq.dvd_mul.mp hd with h | h
        · exact hqne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
        · exact hpq.not_ge (hmax hq h)
      · have ea : a = 1 := by omega
        have eb : b = 1 := by omega
        subst a; subst b
        have hp5 : 5 ≤ p := by
          by_contra! hsmall
          have h3 : p = 3 := by rcases hp.eq_two_or_odd with h | h <;> omega
          have hr1 : r = 1 := by
            by_contra hr1
            have ht := Nat.minFac_prime hr1
            have hd := Nat.minFac_dvd r
            have hle := hmax ht (hfac ▸ dvd_mul_of_dvd_right hd _)
            have hl := ht.two_le
            have hor : r.minFac = 2 ∨ r.minFac = p := by omega
            rcases hor with e | e
            · exact h2r (e ▸ hd)
            · exact hpr (e ▸ hd)
          norm_num [h3, hr1] at hn
        apply replace_by_two hp hodd h2r hpr hr hlow hhigh hn
        have := hj5 hp5
        omega

/- The table selects earlier witnesses. The kernel checks every integer comparison. -/
private def fastTau (n : ℕ) : ℕ := n.primeFactors.prod (n.factorization · + 1)

private def smallWitness (s : ℕ) : ℕ :=
  (#[0, 0, 3, 8, 12, 24, 30, 48, 60, 72, 96, 120, 120, 168, 180, 180,
    240, 240, 240, 360, 360, 420, 480, 504, 540, 600, 672, 720, 720, 840, 840, 840,
    840, 1080, 1080, 1080, 1260, 1260, 1440, 1440, 1440, 1680, 1680, 1680, 1680, 1680, 1680, 2160,
    2160, 2160, 2160, 2520, 2520, 2520, 2520, 2520, 2520, 2520, 3360, 3360, 3360, 3360, 3780, 3960,
    3960, 4200, 4320, 4320, 4620, 4680, 4680, 5040, 5040, 5040, 5040, 5040, 5040, 5040, 5040, 5040,
    5040, 5040, 5040, 5040, 5040, 5040, 5040, 7560, 7560, 7560, 7560, 7560, 7560, 7560, 7560, 7560,
    7560, 9240, 9240, 9240, 9240, 10080, 10080, 10080, 10080, 10080, 10080, 10080, 10080, 10080, 10080, 10080,
    10080, 12600, 12600, 12600, 12600, 12600, 13860, 13860, 13860, 13860, 13860, 15120, 15120, 15120, 15120, 15120,
    15120, 15120, 15120, 15120, 15120, 15120, 15120, 15120, 18480, 18480, 18480, 18480, 18480, 18480, 20160, 20160,
    20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 20160, 25200,
    25200, 25200, 25200, 25200, 25200, 25200, 25200, 27720, 27720, 27720, 27720, 27720, 27720, 27720, 30240, 30240,
    30240, 30240, 30240, 30240, 30240, 32760, 32760, 32760, 32760, 32760, 32760, 32760, 32760, 32760, 32760, 32760,
    32760, 36960, 36960, 37800, 37800, 37800, 37800, 37800, 37800, 40320, 40320, 40320, 41580, 41580, 41580, 42840,
    42840, 43680, 43680, 43680, 43680, 45360, 45360, 45360, 45360, 45360, 45360, 45360, 45360, 45360, 45360, 45360,
    45360, 50400, 50400, 50400, 50400, 50400, 50400, 50400, 50400, 50400, 50400, 50400, 55440, 55440, 55440, 55440,
    55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440, 55440] : Array ℕ)[s]?.getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_cert : ∀ s : Fin 256, let n := s.val * s.val
    let m := smallWitness s.val
    n = 0 ∨ n = 1 ∨ n = 4 ∨ n = 36 ∨
      0 < m ∧ m < n ∧ n ^ fastTau n ≤ m ^ fastTau m := by
  decide +kernel

theorem dominates_of_odd_divisor_count {n : ℕ} (hn : 0 < n)
    (h1 : n ≠ 1) (h4 : n ≠ 4) (h36 : n ≠ 36) (hodd : Odd n.divisors.card) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n ^ n.divisors.card ≤ m ^ m.divisors.card := by
  by_cases hlarge : 65536 ≤ n
  · exact large_case hlarge hodd
  obtain ⟨s, hsq⟩ := square_of_odd_tau n hodd
  have hs : s < 256 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have h := small_cert ⟨s, hs⟩
  change s * s = 0 ∨ s * s = 1 ∨ s * s = 4 ∨ s * s = 36 ∨
    0 < smallWitness s ∧ smallWitness s < s * s ∧
      (s * s) ^ fastTau (s * s) ≤ (smallWitness s) ^ fastTau (smallWitness s) at h
  rw [← hsq] at h
  rcases h with h | h | h | h | ⟨hm, hlt, hpow⟩
  · omega
  · exact (h1 h).elim
  · exact (h4 h).elim
  · exact (h36 h).elim
  · refine ⟨smallWitness s, hm, hlt, ?_⟩
    simpa only [Nat.card_divisors hn.ne', Nat.card_divisors hm.ne', fastTau] using hpow

private theorem odd_divisor_count_sq (s : ℕ) : 0 < s → Odd (tau (s * s)) := by
  induction s using Nat.recOnPrimePow with
  | zero => omega
  | one => intro _; norm_num [tau, Nat.odd_iff]
  | prime_pow_mul r p a hp hpr _ ih =>
    intro h
    have hr : 0 < r := Nat.pos_of_mul_pos_left h
    have hpr' : ¬ p ∣ r * r := fun hd => (hp.dvd_mul.mp hd).elim hpr hpr
    have hsq : p ^ a * r * (p ^ a * r) = p ^ (a + a) * (r * r) := by rw [pow_add]; ring
    rw [hsq, tau_pow_factor hp hpr', Nat.odd_mul]
    exact ⟨⟨a, by omega⟩, ih hr⟩

/-- Every positive square other than 1, 4 and 36 is dominated at an earlier index. -/
theorem square_divisor_product {s : ℕ} (hs : 0 < s) (h1 : s * s ≠ 1)
    (h4 : s * s ≠ 4) (h36 : s * s ≠ 36) :
    ∃ m : ℕ, 0 < m ∧ m < s * s ∧
      (s * s) ^ (s * s).divisors.card ≤ m ^ m.divisors.card :=
  dominates_of_odd_divisor_count (Nat.mul_pos hs hs) h1 h4 h36 (odd_divisor_count_sq s hs)

end JensenDivisorRecords


theorem OMA.solution : type_of% @OMA.S_oeis_a363657.main := by
  intro n hn e₁ e₄ e₃₆ hneg _
  have hodd : Odd n.divisors.card := by
    rcases Nat.even_or_odd n.divisors.card with he | ho
    · exact (not_lt_of_ge (he.pow_nonneg (-(n : ℤ))) hneg).elim
    · exact ho
  obtain ⟨m, hm, hlt, hdom⟩ :=
    JensenDivisorRecords.dominates_of_odd_divisor_count hn e₁ e₄ e₃₆ hodd
  refine ⟨m, hm, hlt, ?_⟩
  have hz : (n : ℤ) ^ n.divisors.card ≤ (m : ℤ) ^ m.divisors.card := by exact_mod_cast hdom
  simpa [OMA.S_oeis_a363657.signedDivisorProduct, abs_pow] using hz
