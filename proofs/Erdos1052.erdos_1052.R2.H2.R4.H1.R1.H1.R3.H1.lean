import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R3
-- Credit: @MatEE404
-- H1 := ∀ (T : ℕ →* ℕ), T 2 = 2 →     (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →     ∀ n : ℕ, Odd n →       1 + (∑ p ∈ n.primeFactors,         if p % 3 = 1 then 1 else n.factorization p) ≤       (T (2^n + 1)).factorization 3

namespace OMAStepE1052R3H1

/-- `T` does not vanish on positive integers. -/
theorem T_ne_zero (T : ℕ →* ℕ) (h2 : T 2 = 2)
    (hp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) :
    ∀ m, 0 < m → T m ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h1 : m = 1
    · subst h1; simp
    by_cases hpr : m.Prime
    · by_cases h2' : m = 2
      · subst h2'; rw [h2]; norm_num
      have h3 : 3 ≤ m := by
        have := hpr.two_le; omega
      obtain ⟨k, hk⟩ := hpr.odd_of_ne_two h2'
      rw [hp m hpr h3]
      have e : 1 + m = 2 * (k+1) := by omega
      rw [e, map_mul, h2]
      have hk1 : T (k+1) ≠ 0 := ih (k+1) (by omega) (by omega)
      exact mul_ne_zero (by omega) (mul_ne_zero (by norm_num) hk1)
    · have hm2 : 2 ≤ m := by omega
      have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt hm2).mp hpr
      have hq : 0 < m.minFac := Nat.minFac_pos m
      have hq2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
      have hdvd := Nat.minFac_dvd m
      have hlt2 : m / m.minFac < m := Nat.div_lt_self hm (by omega)
      have hpos2 : 0 < m / m.minFac := Nat.div_pos (Nat.minFac_le hm) hq
      have e : T m = T m.minFac * T (m / m.minFac) := by
        rw [← map_mul, Nat.mul_div_cancel' hdvd]
      rw [e]
      exact mul_ne_zero (ih _ hlt hq) (ih _ hlt2 hpos2)

theorem three_dvd_T3 (T : ℕ →* ℕ)
    (hp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) : 3 ∣ T 3 := by
  rw [hp 3 Nat.prime_three le_rfl]
  exact dvd_mul_right 3 _

theorem T_dvd (T : ℕ →* ℕ) {a b : ℕ} (h : a ∣ b) : T a ∣ T b := map_dvd T h

/-- An odd prime `r ≡ 2 (mod 3)` has `3 ∣ T r`. -/
theorem three_dvd_T_prime_mod_two (T : ℕ →* ℕ)
    (hp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p))
    {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hr2 : r % 3 = 2) : 3 ∣ T r := by
  rw [hp r hr hr3]
  apply dvd_mul_of_dvd_right
  exact dvd_trans (three_dvd_T3 T hp) (T_dvd T (by omega))

/-- If no prime factor is `2 mod 3` then the number is not `2 mod 3`. -/
theorem exists_prime_mod_three : ∀ m : ℕ, m % 3 = 2 → ∃ r, r.Prime ∧ r ∣ m ∧ r % 3 = 2 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; simp at h
  | one => intro h; simp at h
  | prime p hp => intro h; exact ⟨p, hp, dvd_rfl, h⟩
  | mul a b iha ihb =>
    intro h
    by_cases ha : a % 3 = 2
    · obtain ⟨r, hr, hra, hr2⟩ := iha ha
      exact ⟨r, hr, dvd_mul_of_dvd_left hra b, hr2⟩
    by_cases hb : b % 3 = 2
    · obtain ⟨r, hr, hrb, hr2⟩ := ihb hb
      exact ⟨r, hr, dvd_mul_of_dvd_right hrb a, hr2⟩
    exfalso
    rw [Nat.mul_mod] at h
    have ha' : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hb' : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hx : a % 3 <;> interval_cases hy : b % 3 <;> simp_all

theorem three_dvd_T_of_odd_mod_two (T : ℕ →* ℕ)
    (hp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p))
    {m : ℕ} (hodd : m % 2 = 1) (hm : m % 3 = 2) : 3 ∣ T m := by
  obtain ⟨r, hr, hrm, hr2⟩ := exists_prime_mod_three m hm
  have hr2' : r ≠ 2 := by
    rintro rfl
    omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  exact dvd_trans (three_dvd_T_prime_mod_two T hp hr hr3 hr2) (T_dvd T hrm)

/-- A prime `q ≡ 3 (mod 8)` has `3 ∣ T q`. -/
theorem three_dvd_T_prime_mod_eight (T : ℕ →* ℕ)
    (hp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p))
    {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) : 3 ∣ T q := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h | h | h
  · have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    have : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp this).symm
    subst this
    exact three_dvd_T3 T hp
  · rw [hp q hq hq3]
    apply dvd_mul_of_dvd_right
    have e : 1 + q = 4 * ((1 + q) / 4) := by omega
    have hk : 3 ∣ T ((1 + q) / 4) :=
      three_dvd_T_of_odd_mod_two T hp (by omega) (by omega)
    rw [e, map_mul]
    exact dvd_mul_of_dvd_right hk _
  · exact three_dvd_T_prime_mod_two T hp hq hq3 h

/-- Product of numbers all of whose prime factors are `1 mod 8`. -/
theorem mod_eight_of_prime_factors : ∀ m : ℕ, m ≠ 0 →
    (∀ r, r.Prime → r ∣ m → r % 8 = 1) → m % 8 = 1 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; simp at h
  | one => intro _ _; rfl
  | prime p hp => intro _ h; exact h p hp dvd_rfl
  | mul a b iha ihb =>
    intro h0 h
    have ha0 : a ≠ 0 := by rintro rfl; simp at h0
    have hb0 : b ≠ 0 := by rintro rfl; simp at h0
    have ha := iha ha0 (fun r hr hra => h r hr (dvd_mul_of_dvd_left hra b))
    have hb := ihb hb0 (fun r hr hrb => h r hr (dvd_mul_of_dvd_right hrb a))
    rw [Nat.mul_mod, ha, hb]

/-- Prime divisors of `2^p + 1`, `p` odd, are `1` or `3 mod 8`. -/
theorem prime_dvd_mod_eight {p r : ℕ} (hpodd : Odd p) (hr : r.Prime) (hr2 : r ≠ 2)
    (hdvd : r ∣ 2 ^ p + 1) : r % 8 = 1 ∨ r % 8 = 3 := by
  have := Fact.mk hr
  rw [← ZMod.exists_sq_eq_neg_two_iff hr2]
  have h : ((2 ^ p + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h
  have h' : (2 : ZMod r) ^ p = -1 := by linear_combination h
  obtain ⟨k, hk⟩ := hpodd
  refine ⟨2 ^ (k + 1), ?_⟩
  have : (2 : ZMod r) ^ (k+1) * 2 ^ (k+1) = 2 * 2 ^ p := by
    rw [← pow_add, hk, ← pow_succ']; ring_nf
  rw [this, h']
  ring

/-- Coprime exponents: a common prime divisor of `2^a+1` and `2^b+1` divides `3`. -/
theorem prime_dvd_three_of_coprime {a b q : ℕ} (hq : q.Prime) (hab : Nat.Coprime a b)
    (ha : q ∣ 2 ^ a + 1) (hb : q ∣ 2 ^ b + 1) : q ∣ 3 := by
  have := Fact.mk hq
  have h1 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have h2 : ((2 ^ b + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
  push_cast at h1 h2
  have h1' : (2 : ZMod q) ^ a = -1 := by linear_combination h1
  have h2' : (2 : ZMod q) ^ b = -1 := by linear_combination h2
  have e1 : ((4 : ZMod q)) ^ a = 1 := by
    rw [show (4 : ZMod q) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, h1']; norm_num
  have e2 : ((4 : ZMod q)) ^ b = 1 := by
    rw [show (4 : ZMod q) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, h2']; norm_num
  have e : (4 : ZMod q) ^ (Nat.gcd a b) = 1 := pow_gcd_eq_one.mpr ⟨e1, e2⟩
  rw [hab.gcd_eq_one, pow_one] at e
  have : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast; linear_combination e
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

/-- For `p` prime, `p ≡ 1 mod 3`: a prime `q ≡ 3 mod 8`, `q ≠ 3`, divides `2^p + 1`. -/
theorem exists_q (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ q, q.Prime ∧ q % 8 = 3 ∧ q ≠ 3 ∧ q ∣ 2 ^ p + 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp3
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp5 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h3 : 3 ∣ 2 ^ p + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hpodd
    simpa using this
  obtain ⟨M, hM⟩ := h3
  have h8 : (2 ^ p + 1) % 8 = 1 := by
    have : 2 ^ p = 8 * 2 ^ (p - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
    omega
  have h9 : (2 ^ p + 1) % 9 = 3 := by
    have hk : p = 6 * (p / 6) + 1 := by
      rcases hpodd with ⟨k, hk⟩; omega
    have : 2 ^ p % 9 = 2 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    omega
  have hM8 : M % 8 = 3 := by omega
  have hM3 : ¬ 3 ∣ M := by omega
  have hM0 : M ≠ 0 := by omega
  by_contra hcon
  push Not at hcon
  have := mod_eight_of_prime_factors M hM0 (by
    intro r hr hrM
    have hrd : r ∣ 2 ^ p + 1 := hM ▸ dvd_mul_of_dvd_right hrM 3
    have hr2 : r ≠ 2 := by
      rintro rfl; omega
    rcases prime_dvd_mod_eight hpodd hr hr2 hrd with h | h
    · exact h
    · exfalso
      have hr3 : r ≠ 3 := by rintro rfl; exact hM3 hrM
      exact hcon r hr h hr3 hrd)
  omega


theorem G_mul (m p : ℕ) (hm : m ≠ 0) (hp : p.Prime) :
    (∑ q ∈ (m*p).primeFactors, if q % 3 = 1 then 1 else (m*p).factorization q) ≤
    (∑ q ∈ m.primeFactors, if q % 3 = 1 then 1 else m.factorization q) +
      (if p ∣ m ∧ p % 3 = 1 then 0 else 1) := by
  have hfac : (m*p).factorization = m.factorization + Finsupp.single p 1 := by
    rw [Nat.factorization_mul hm hp.ne_zero, hp.factorization]
  have hpf : (m*p).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hm hp.ne_zero, hp.primeFactors, Finset.union_comm,
      ← Finset.insert_eq]
  rw [hpf, hfac]
  by_cases hpm : p ∣ m
  · have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
    rw [Finset.insert_eq_of_mem hmem]
    calc _ ≤ ∑ q ∈ m.primeFactors, ((if q % 3 = 1 then 1 else m.factorization q) +
            if p = q then (if p % 3 = 1 then 0 else 1) else 0) := by
          apply Finset.sum_le_sum
          intro q _
          simp only [Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> subst_vars <;> omega
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hmem]
          simp [hpm]
  · have hnm : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
    rw [Finset.sum_insert hnm]
    have hz : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
    have hrest : (∑ q ∈ m.primeFactors,
        if q % 3 = 1 then 1 else (m.factorization + Finsupp.single p 1 : ℕ →₀ ℕ) q) =
        ∑ q ∈ m.primeFactors, (if q % 3 = 1 then 1 else m.factorization q) := by
      apply Finset.sum_congr rfl
      intro q hq
      have : q ≠ p := fun h => hnm (h ▸ hq)
      simp [Finsupp.single_apply, Ne.symm this]
    rw [hrest]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, hz, hpm, false_and, if_false]
    split_ifs <;> omega

theorem Q_mod_three (m p Q : ℕ) (hm : Odd m) (hp : Odd p)
    (hQ : 2 ^ (p * m) + 1 = (2 ^ m + 1) * Q) : Q % 3 = p % 3 := by
  have hS : (∑ i ∈ Finset.range p, ((2:ℤ)^m)^i * (-1)^(p-1-i)) * ((2:ℤ)^m - (-1)) =
      ((2:ℤ)^m)^p - (-1)^p := geom_sum₂_mul _ _ p
  rw [hp.neg_one_pow] at hS
  have hQz : (Q : ℤ) = ∑ i ∈ Finset.range p, ((2:ℤ)^m)^i * (-1)^(p-1-i) := by
    have hc : ((2:ℤ)^m + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hc
    calc ((2:ℤ)^m + 1) * (Q:ℤ) = 2^(p*m) + 1 := by exact_mod_cast hQ.symm
      _ = (∑ i ∈ Finset.range p, ((2:ℤ)^m)^i * (-1)^(p-1-i)) * ((2:ℤ)^m - (-1)) := by
          rw [hS, ← pow_mul, mul_comm m p]; ring
      _ = _ := by ring
  have h3 : ((Q : ℤ) : ZMod 3) = (p : ZMod 3) := by
    rw [hQz]
    push_cast
    have h2 : ((2:ZMod 3))^m = -1 := by
      rw [show (2 : ZMod 3) = -1 by decide]; exact hm.neg_one_pow
    rw [h2]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 3))]
    · simp
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [← pow_add, show i + (p-1-i) = p - 1 by omega]
      obtain ⟨k, hk⟩ := hp
      rw [show p - 1 = 2*k by omega, pow_mul]; norm_num
  rw [Int.cast_natCast] at h3
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3

theorem main_ineq (T : ℕ →* ℕ) (h2 : T 2 = 2)
    (hp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) :
    ∀ n : ℕ, Odd n → 1 + (∑ p ∈ n.primeFactors,
        if p % 3 = 1 then 1 else n.factorization p) ≤ (T (2^n + 1)).factorization 3 := by
  have hTne := T_ne_zero T h2 hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases h1 : n = 1
  · subst h1
    simp only [Nat.primeFactors_one, Finset.sum_empty, add_zero, pow_one]
    exact (Nat.prime_three.dvd_iff_one_le_factorization (hTne 3 (by norm_num))).mp
      (three_dvd_T3 T hp)
  obtain ⟨p, hpp, hpn⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨m, hm⟩ := hpn
  have hmodd : Odd m := (Nat.odd_mul.mp (hm ▸ hn)).2
  have hpodd : Odd p := (Nat.odd_mul.mp (hm ▸ hn)).1
  have hm0 : 0 < m := by obtain ⟨k, hk⟩ := hmodd; omega
  have hmn : m < n := by rw [hm]; have := hpp.two_le; nlinarith
  have ihm := ih m hmn hmodd
  obtain ⟨Q, hQ⟩ : 2 ^ m + 1 ∣ 2 ^ n + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (2^m) 1 hpodd
    rw [one_pow, ← pow_mul, mul_comm m p, ← hm] at this
    exact this
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · simp [h] at hQ
    · exact h
  have hF : (T (2^n+1)).factorization 3 =
      (T (2^m+1)).factorization 3 + (T Q).factorization 3 := by
    rw [hQ, map_mul, Nat.factorization_mul (hTne _ (by positivity)) (hTne _ hQ0)]; rfl
  have hG : (∑ q ∈ n.primeFactors, if q % 3 = 1 then 1 else n.factorization q) ≤
      (∑ q ∈ m.primeFactors, if q % 3 = 1 then 1 else m.factorization q) +
      (if p ∣ m ∧ p % 3 = 1 then 0 else 1) := by
    rw [hm, mul_comm p m]; exact G_mul m p (by omega) hpp
  have key : (if p ∣ m ∧ p % 3 = 1 then 0 else 1) ≤ (T Q).factorization 3 := by
    split_ifs with hc
    · exact Nat.zero_le _
    · rw [← Nat.prime_three.dvd_iff_one_le_factorization (hTne Q hQ0)]
      by_cases hp3 : p % 3 = 1
      · have hpm : ¬ p ∣ m := fun h => hc ⟨h, hp3⟩
        obtain ⟨q, hq, hq8, hq3, hqd⟩ := exists_q p hpp hp3
        have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm
        have hqn : q ∣ 2^n+1 := by
          have := Odd.nat_add_dvd_pow_add_pow (2^p) 1 hmodd
          rw [one_pow, ← pow_mul, ← hm] at this
          exact dvd_trans hqd this
        have hqm : ¬ q ∣ 2^m+1 := by
          intro h
          have h3 := prime_dvd_three_of_coprime hq hcop hqd h
          exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
        rw [hQ] at hqn
        have hqQ : q ∣ Q := (hq.dvd_mul.mp hqn).resolve_left hqm
        exact dvd_trans (three_dvd_T_prime_mod_eight T hp hq hq8) (T_dvd T hqQ)
      · have hQ3 : Q % 3 = p % 3 := Q_mod_three m p Q hmodd hpodd (by rw [← hm]; exact hQ)
        rcases (by omega : p % 3 = 0 ∨ p % 3 = 2) with h0 | h0
        · have : 3 ∣ Q := by omega
          exact dvd_trans (three_dvd_T3 T hp) (T_dvd T this)
        · have hn2 : (2 ^ n + 1) % 2 = 1 := by
            have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
            omega
          have hodd : Odd ((2^m+1) * Q) := hQ ▸ Nat.odd_iff.mpr hn2
          have hQodd := Nat.odd_iff.mp (Nat.odd_mul.mp hodd).2
          exact three_dvd_T_of_odd_mod_two T hp hQodd (by omega)
  rw [hF]
  omega

end OMAStepE1052R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R3.H1 := by
  intro T h2 hp n hn
  exact OMAStepE1052R3H1.main_ineq T h2 hp n hn
