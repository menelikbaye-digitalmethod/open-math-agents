import OMAStatements.S_oeis_a287945

open Polynomial Finset
open scoped ArithmeticFunction.Moebius

namespace OMA.S_oeis_a287945_Proof

/-! ### Part 1: Primes and `orderOf` helpers -/

private lemma pr_ge_17 {n : ℕ} (hn : 6 < n) :
    (OMA.S_oeis_a287945.pr n).Prime ∧ 17 ≤ OMA.S_oeis_a287945.pr n := by
  unfold OMA.S_oeis_a287945.pr
  refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1), ?_⟩
  have h17 : Nat.nth Nat.Prime 6 = 17 := by
    have hc : Nat.count Nat.Prime 17 = 6 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide : Nat.Prime 17)
  rw [← h17]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

private lemma of_dvd_two_pow_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ 2 ^ (p - 1) - 1) (hsub : p - 1 ∣ q - 1) (hne : q ≠ p) :
    q ∣ 2 ^ p - 2 ∧ p - 1 ∣ q - 1 ∧ p < q := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpow : 2 ^ p - 2 = 2 * (2 ^ (p - 1) - 1) := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  refine ⟨hpow ▸ dvd_mul_of_dvd_right hdvd 2, hsub, ?_⟩
  have hle : p - 1 ≤ q - 1 := Nat.le_of_dvd (by omega) hsub
  omega

private lemma prime_of_orderOf_two {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hord : orderOf (2 : ZMod q) = m) :
    q ≠ 2 ∧ q ∣ 2 ^ m - 1 ∧ m ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    have : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [this, orderOf_zero] at hord
    omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hd
    have := hq.two_le
    omega
  have hpow : (2 : ZMod q) ^ m = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  have hdvd : q ∣ 2 ^ m - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
  have hfermat : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsub : m ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hfermat
  exact ⟨hq2, hdvd, hsub⟩

private lemma orderOf_two_eq_of {q m : ℕ} (hm : 0 < m)
    (hpow : (2 : ZMod q) ^ m = 1)
    (hproper : ∀ d ∈ m.properDivisors, (2 : ZMod q) ^ d ≠ 1) :
    orderOf (2 : ZMod q) = m := by
  have hdvd : orderOf (2 : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf (2 : ZMod q) ≤ m := Nat.le_of_dvd hm hdvd
  by_contra hne
  have hlt : orderOf (2 : ZMod q) < m := lt_of_le_of_ne hle hne
  have hmem : orderOf (2 : ZMod q) ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  exact hproper _ hmem (pow_orderOf_eq_one _)

/-! ### Part 2: Totient lower bounds and small totient classification -/

private lemma totient_sq_prime_pow_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
  rw [Nat.totient_prime_pow hp hk]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 : p ≤ (p - 1) ^ 2 := by
    zify [show 1 ≤ p by omega]
    nlinarith
  have h2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by omega) _
  calc p ^ k = p ^ (k - 1) * p := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1
    _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring

private lemma totient_sq_ge_of_odd : ∀ u : ℕ, Odd u → u ≤ (Nat.totient u) ^ 2 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    by_cases hu1 : u = 1
    · subst hu1; norm_num
    have hu0 : u ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hu)
    have hgt : 1 < u := by omega
    set p := u.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ u := Nat.minFac_dvd u
    have hp2 : p ≠ 2 := by
      intro h; rw [h] at hpdvd
      exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hpdvd)
    set k := u.factorization p
    have hk : 1 ≤ k := Nat.Prime.dvd_iff_one_le_factorization hp hu0 |>.mp hpdvd
    have hpk_dvd : p ^ k ∣ u := Nat.ordProj_dvd u p
    set v := u / p ^ k
    have huv : p ^ k * v = u := Nat.mul_div_cancel' hpk_dvd
    have hcop : Nat.Coprime (p ^ k) v := by
      rw [Nat.coprime_pow_left_iff (by omega)]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hu0)
    have hv_odd : Odd v := hu.of_dvd_nat ⟨p ^ k, by linarith⟩
    have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    have hv_lt : v < u := by
      have hv0 : 0 < v := Nat.pos_of_ne_zero (fun hv => by rw [hv] at huv; simp at huv; omega)
      nlinarith
    have ihv : v ≤ (Nat.totient v) ^ 2 := ih v hv_lt hv_odd
    have ihp : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := totient_sq_prime_pow_odd hp hp2 hk
    calc u = p ^ k * v := huv.symm
      _ ≤ (Nat.totient (p ^ k)) ^ 2 * (Nat.totient v) ^ 2 := Nat.mul_le_mul ihp ihv
      _ = (Nat.totient (p ^ k) * Nat.totient v) ^ 2 := by ring
      _ = (Nat.totient u) ^ 2 := by rw [← Nat.totient_mul hcop, huv]

private lemma two_mul_totient_sq_ge (m : ℕ) (hm : 1 ≤ m) :
    m ≤ 2 * (Nat.totient m) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  set k := m.factorization 2
  have h2k_dvd : 2 ^ k ∣ m := Nat.ordProj_dvd m 2
  set u := m / 2 ^ k
  have hmu : 2 ^ k * u = m := Nat.mul_div_cancel' h2k_dvd
  have hnot2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
  have ihu : u ≤ (Nat.totient u) ^ 2 := totient_sq_ge_of_odd u hu_odd
  by_cases hk : k = 0
  · have hmu' : u = m := by simpa [hk] using hmu
    rw [← hmu']
    nlinarith
  · have hk1 : 1 ≤ k := by omega
    have hcop : Nat.Coprime (2 ^ k) u := by
      rw [Nat.coprime_pow_left_iff (by omega)]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
    have h2k : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
      rw [Nat.totient_prime_pow Nat.prime_two hk1]
      simp only [Nat.reduceSub, mul_one]
      have : 2 * (2 ^ (k - 1)) ^ 2 = 2 ^ (2 * k - 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1; omega
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc m = 2 ^ k * u := hmu.symm
      _ ≤ (2 * (Nat.totient (2 ^ k)) ^ 2) * (Nat.totient u) ^ 2 := Nat.mul_le_mul h2k ihu
      _ = 2 * (Nat.totient (2 ^ k) * Nat.totient u) ^ 2 := by ring
      _ = 2 * (Nat.totient m) ^ 2 := by rw [← Nat.totient_mul hcop, hmu]

private lemma totient_prime_pow_le_totient {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    Nat.totient (p ^ (m.factorization p)) ≤ Nat.totient m := by
  have hm0 : m ≠ 0 := by omega
  set k := m.factorization p
  set v := m / p ^ k
  have hmv : p ^ k * v = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun hv => by rw [hv] at hmv; simp at hmv; omega)
  by_cases hk : k = 0
  · rw [hk, pow_zero, Nat.totient_one]
    exact Nat.totient_pos.mpr hm
  · have hcop : Nat.Coprime (p ^ k) v := by
      rw [Nat.coprime_pow_left_iff (by omega)]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm0)
    rw [← hmv, Nat.totient_mul hcop]
    exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hv0)

private lemma prime_sub_one_le_totient {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpdvd : p ∣ m) :
    p - 1 ≤ Nat.totient m := by
  have hk : 1 ≤ m.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hpdvd
  have h1 := totient_prime_pow_le_totient hm hp
  rw [Nat.totient_prime_pow hp hk] at h1
  have hpos : 1 ≤ p ^ (m.factorization p - 1) := Nat.one_le_pow _ _ hp.pos
  nlinarith

private lemma small_totient_classification {m : ℕ} (hm : 7 ≤ m) (hphi : Nat.totient m ≤ 10) :
    m ∈ ({7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 24, 30} : Finset ℕ) := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  have hpf : ∀ p ∈ m.primeFactors, p ∈ ({2, 3, 5, 7, 11} : Finset ℕ) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hle : p - 1 ≤ 10 := le_trans (prime_sub_one_le_totient hmpos hprime hdvd) hphi
    have hp11 : p ≤ 11 := by omega
    interval_cases p <;> first | exact absurd hprime (by decide) | decide
  set a := m.factorization 2
  set b := m.factorization 3
  set c := m.factorization 5
  set d := m.factorization 7
  set e := m.factorization 11
  have hm_eq : m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod] at hprod
    have hsupp : m.factorization.support ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
      intro p hp
      rw [Nat.support_factorization] at hp
      exact hpf p hp
    have h2 : ∏ p ∈ m.factorization.support, p ^ m.factorization p =
        ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p ^ m.factorization p :=
      Finset.prod_subset hsupp (fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero])
    rw [h2] at hprod
    simpa [a, b, c, d, e, mul_assoc] using hprod.symm
  have ha : a ≤ 4 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hmpos Nat.prime_two
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 1 ≤ a)] at h1
    have h2 : 2 ^ 4 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb : b ≤ 2 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hmpos Nat.prime_three
    rw [Nat.totient_prime_pow Nat.prime_three (by omega : 1 ≤ b)] at h1
    have h2 : 3 ^ 2 ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc : c ≤ 1 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hmpos (by decide : Nat.Prime 5)
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega : 1 ≤ c)] at h1
    have h2 : 5 ^ 1 ≤ 5 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd : d ≤ 1 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hmpos (by decide : Nat.Prime 7)
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 7) (by omega : 1 ≤ d)] at h1
    have h2 : 7 ^ 1 ≤ 7 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have he : e ≤ 1 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hmpos (by decide : Nat.Prime 11)
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 11) (by omega : 1 ≤ e)] at h1
    have h2 : 11 ^ 1 ≤ 11 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hphi_eq : Nat.totient m =
      (Nat.totient (2 ^ a)) * (Nat.totient (3 ^ b)) * (Nat.totient (5 ^ c)) *
      (Nat.totient (7 ^ d)) * (Nat.totient (11 ^ e)) := by
    rw [hm_eq]
    have hcop1 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) (11 ^ e) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_) <;>
        exact Nat.Coprime.pow_left _ (by decide)
    have hcop2 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) <;>
        exact Nat.Coprime.pow_left _ (by decide)
    have hcop3 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left ?_ ?_) <;>
        exact Nat.Coprime.pow_left _ (by decide)
    have hcop4 : Nat.Coprime (2 ^ a) (3 ^ b) :=
      Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
    rw [Nat.totient_mul hcop1, Nat.totient_mul hcop2, Nat.totient_mul hcop3, Nat.totient_mul hcop4]
  have htp : ∀ p k : ℕ, p.Prime → Nat.totient (p ^ k) = if k = 0 then 1 else p ^ (k - 1) * (p - 1) := by
    intro p k hp
    split_ifs with h
    · simp [h]
    · exact Nat.totient_prime_pow hp (by omega)
  rw [htp 2 a Nat.prime_two, htp 3 b Nat.prime_three, htp 5 c (by decide),
      htp 7 d (by decide), htp 11 e (by decide)] at hphi_eq
  rw [hm_eq] at hm ⊢
  rw [hphi_eq] at hphi
  have hdec : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 3, ∀ c ∈ Finset.range 2,
      ∀ d ∈ Finset.range 2, ∀ e ∈ Finset.range 2,
      7 ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e →
      (if a = 0 then 1 else 2 ^ (a - 1) * 1) *
      (if b = 0 then 1 else 3 ^ (b - 1) * 2) *
      (if c = 0 then 1 else 5 ^ (c - 1) * 4) *
      (if d = 0 then 1 else 7 ^ (d - 1) * 6) *
      (if e = 0 then 1 else 11 ^ (e - 1) * 10) ≤ 10 →
      2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e ∈
        ({7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 24, 30} : Finset ℕ) := by decide
  exact hdec a (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr (by omega))
    c (Finset.mem_range.mpr (by omega)) d (Finset.mem_range.mpr (by omega))
    e (Finset.mem_range.mpr (by omega)) hm hphi

private lemma small_odd_totient_classification {u : ℕ} (hu : Odd u) (h7 : 7 ≤ u)
    (hphi : Nat.totient u ≤ 13) :
    u ∈ ({7, 9, 11, 13, 15, 21} : Finset ℕ) := by
  have hu0 : u ≠ 0 := by omega
  have hupos : 0 < u := by omega
  have hpf : ∀ p ∈ u.primeFactors, p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ u := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h; rw [h] at hdvd
      exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hdvd)
    have hle : p - 1 ≤ 13 := le_trans (prime_sub_one_le_totient hupos hprime hdvd) hphi
    have hp14 : p ≤ 14 := by omega
    interval_cases p <;> first | exact absurd hprime (by decide) | exact absurd rfl hp2 | decide
  set b := u.factorization 3
  set c := u.factorization 5
  set d := u.factorization 7
  set e := u.factorization 11
  set f := u.factorization 13
  have hu_eq : u = 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f := by
    have hprod := Nat.prod_factorization_pow_eq_self hu0
    rw [Finsupp.prod] at hprod
    have hsupp : u.factorization.support ⊆ ({3, 5, 7, 11, 13} : Finset ℕ) := by
      intro p hp
      rw [Nat.support_factorization] at hp
      exact hpf p hp
    have h2 : ∏ p ∈ u.factorization.support, p ^ u.factorization p =
        ∏ p ∈ ({3, 5, 7, 11, 13} : Finset ℕ), p ^ u.factorization p :=
      Finset.prod_subset hsupp (fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero])
    rw [h2] at hprod
    simpa [b, c, d, e, f, mul_assoc] using hprod.symm
  have hb : b ≤ 2 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hupos Nat.prime_three
    rw [Nat.totient_prime_pow Nat.prime_three (by omega : 1 ≤ b)] at h1
    have h2 : 3 ^ 2 ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc : c ≤ 1 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hupos (by decide : Nat.Prime 5)
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega : 1 ≤ c)] at h1
    have h2 : 5 ^ 1 ≤ 5 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd : d ≤ 1 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hupos (by decide : Nat.Prime 7)
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 7) (by omega : 1 ≤ d)] at h1
    have h2 : 7 ^ 1 ≤ 7 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have he : e ≤ 1 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hupos (by decide : Nat.Prime 11)
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 11) (by omega : 1 ≤ e)] at h1
    have h2 : 11 ^ 1 ≤ 11 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hf : f ≤ 1 := by
    by_contra h; push Not at h
    have h1 := totient_prime_pow_le_totient hupos (by decide : Nat.Prime 13)
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 13) (by omega : 1 ≤ f)] at h1
    have h2 : 13 ^ 1 ≤ 13 ^ (f - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hphi_eq : Nat.totient u =
      (Nat.totient (3 ^ b)) * (Nat.totient (5 ^ c)) * (Nat.totient (7 ^ d)) *
      (Nat.totient (11 ^ e)) * (Nat.totient (13 ^ f)) := by
    rw [hu_eq]
    have hcop1 : Nat.Coprime (3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) (13 ^ f) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_) <;>
        exact Nat.Coprime.pow_left _ (by decide)
    have hcop2 : Nat.Coprime (3 ^ b * 5 ^ c * 7 ^ d) (11 ^ e) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) <;>
        exact Nat.Coprime.pow_left _ (by decide)
    have hcop3 : Nat.Coprime (3 ^ b * 5 ^ c) (7 ^ d) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.mul_left ?_ ?_) <;>
        exact Nat.Coprime.pow_left _ (by decide)
    have hcop4 : Nat.Coprime (3 ^ b) (5 ^ c) :=
      Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
    rw [Nat.totient_mul hcop1, Nat.totient_mul hcop2, Nat.totient_mul hcop3, Nat.totient_mul hcop4]
  have htp : ∀ p k : ℕ, p.Prime → Nat.totient (p ^ k) = if k = 0 then 1 else p ^ (k - 1) * (p - 1) := by
    intro p k hp
    split_ifs with h
    · simp [h]
    · exact Nat.totient_prime_pow hp (by omega)
  rw [htp 3 b Nat.prime_three, htp 5 c (by decide), htp 7 d (by decide),
      htp 11 e (by decide), htp 13 f (by decide)] at hphi_eq
  rw [hu_eq] at h7 ⊢
  rw [hphi_eq] at hphi
  have hdec : ∀ b ∈ Finset.range 3, ∀ c ∈ Finset.range 2, ∀ d ∈ Finset.range 2,
      ∀ e ∈ Finset.range 2, ∀ f ∈ Finset.range 2,
      7 ≤ 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f →
      (if b = 0 then 1 else 3 ^ (b - 1) * 2) *
      (if c = 0 then 1 else 5 ^ (c - 1) * 4) *
      (if d = 0 then 1 else 7 ^ (d - 1) * 6) *
      (if e = 0 then 1 else 11 ^ (e - 1) * 10) *
      (if f = 0 then 1 else 13 ^ (f - 1) * 12) ≤ 13 →
      3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f ∈ ({7, 9, 11, 13, 15, 21} : Finset ℕ) := by decide
  exact hdec b (Finset.mem_range.mpr (by omega)) c (Finset.mem_range.mpr (by omega))
    d (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega))
    f (Finset.mem_range.mpr (by omega)) h7 hphi

/-! ### Part 3: Non-primitive prime divisor bound for `Φ_m(2)` -/

private noncomputable def phi2 (m : ℕ) : ℕ :=
  (Polynomial.eval 2 (Polynomial.cyclotomic m ℤ)).natAbs

private lemma int_natAbs_prod (s : Finset ℕ) (f : ℕ → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma prod_phi2_eq (m : ℕ) (hm : 1 ≤ m) :
    ∏ d ∈ m.divisors, phi2 d = 2 ^ m - 1 := by
  have hpoly := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < m) ℤ
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hpoly
  rw [Polynomial.eval_prod] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at heval
  have habs := congrArg Int.natAbs heval
  rw [int_natAbs_prod] at habs
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hsub : ((2 : ℤ) ^ m - 1).natAbs = 2 ^ m - 1 := by
    have : (2 : ℤ) ^ m - 1 = ((2 ^ m - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [this, Int.natAbs_natCast]
  simpa [phi2, hsub] using habs

private lemma phi2_dvd_two_pow_sub_one (m : ℕ) (hm : 1 ≤ m) :
    phi2 m ∣ 2 ^ m - 1 := by
  rw [← prod_phi2_eq m hm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩)

private lemma odd_phi2 (m : ℕ) (hm : 1 ≤ m) : Odd (phi2 m) := by
  have h2 : Even (2 ^ m) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hodd : Odd (2 ^ m - 1) := by
    obtain ⟨k, hk⟩ := h2
    have hk1 : 1 ≤ k := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
      omega
    exact ⟨k - 1, by omega⟩
  exact hodd.of_dvd_nat (phi2_dvd_two_pow_sub_one m hm)

private lemma nonprim_prime_dvd_and_not_sq {m r : ℕ} (hm : 2 ≤ m) (hr : r.Prime)
    (hrdvd : r ∣ phi2 m) (hne : orderOf (2 : ZMod r) ≠ m) :
    r ∣ m ∧ ¬ (r ^ 2 ∣ phi2 m) := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd_r : Odd r := (odd_phi2 m (by omega)).of_dvd_nat hrdvd
  have hr2 : r ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd_r
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have hle : r ≤ 2 := Nat.le_of_dvd (by omega) hd
    have := hr.two_le
    omega
  have hr_pow : r ∣ 2 ^ m - 1 := dvd_trans hrdvd (phi2_dvd_two_pow_sub_one m (by omega))
  have h2pow : (2 : ZMod r) ^ m = 1 := by
    have h0 : ((2 ^ m - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_pow
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  set d := orderOf (2 : ZMod r)
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one h2pow
  have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdm; omega
  have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdm) hne
  have heval_phi : Polynomial.eval (2 : ZMod r) (Polynomial.cyclotomic m (ZMod r)) = 0 := by
    rw [← Polynomial.map_cyclotomic_int m (ZMod r),
        show (2 : ZMod r) = Int.castRingHom (ZMod r) 2 by simp,
        Polynomial.eval_map_apply]
    simp only [Int.coe_castRingHom]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hrdvd
  have hrm : r ∣ m := by
    have hprod_m := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < m) (ZMod r)
    have hprod_d := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < d) (ZMod r)
    have hsub : d.divisors ⊆ m.divisors.erase m := by
      intro e he
      rw [Finset.mem_erase, Nat.mem_divisors]
      have ⟨hed, _⟩ := Nat.mem_divisors.mp he
      have hele : e ≤ d := Nat.le_of_dvd (by omega) hed
      exact ⟨by omega, dvd_trans hed hdm, by omega⟩
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩
    have hdiv_poly : (X ^ d - 1) * Polynomial.cyclotomic m (ZMod r) ∣ X ^ m - 1 := by
      rw [← hprod_m, ← hprod_d, ← Finset.mul_prod_erase _ _ hm_mem, mul_comm]
      exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have hdvd1 : X - C (2 : ZMod r) ∣ X ^ d - 1 := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [pow_orderOf_eq_one, d]
    have hdvd2 : X - C (2 : ZMod r) ∣ Polynomial.cyclotomic m (ZMod r) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      exact heval_phi
    have hsq : (X - C (2 : ZMod r)) ^ 2 ∣ X ^ m - 1 := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hdvd1 hdvd2) hdiv_poly
    obtain ⟨Q, hQ⟩ := hsq
    have hderiv := congrArg Polynomial.derivative hQ
    have hL : Polynomial.derivative (X ^ m - 1 : (ZMod r)[X]) = C (m : ZMod r) * X ^ (m - 1) := by
      simp [Polynomial.derivative_X_pow]
    have hR : Polynomial.eval (2 : ZMod r) (Polynomial.derivative ((X - C (2 : ZMod r)) ^ 2 * Q)) = 0 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp [sq]
    rw [hL] at hderiv
    have hev := congrArg (Polynomial.eval (2 : ZMod r)) hderiv
    rw [hR] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev
    have hm_zero : (m : ZMod r) = 0 := by
      rcases mul_eq_zero.mp hev with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ h2ne)
    exact (ZMod.natCast_eq_zero_iff m r).mp hm_zero
  refine ⟨hrm, ?_⟩
  -- Part 2: ¬ (r ^ 2 ∣ phi2 m)
  set k := m / r
  have hmrk : r * k = m := Nat.mul_div_cancel' hrm
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by rw [hk0] at hmrk; simp at hmrk; omega)
  have hklt : k < m := by
    have := hr.two_le
    nlinarith
  have hphi_dvd_geom : phi2 m ∣ ∑ j ∈ Finset.range r, (2 ^ k) ^ j := by
    have hprod_m := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < m) ℤ
    have hprod_k := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hkpos ℤ
    have hsub : k.divisors ⊆ m.divisors.erase m := by
      intro e he
      rw [Finset.mem_erase, Nat.mem_divisors]
      have ⟨hek, _⟩ := Nat.mem_divisors.mp he
      have hele : e ≤ k := Nat.le_of_dvd hkpos hek
      exact ⟨by omega, dvd_trans hek ⟨r, by linarith⟩, by omega⟩
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩
    have hdiv_poly : (X ^ k - 1) * Polynomial.cyclotomic m ℤ ∣ X ^ m - 1 := by
      rw [← hprod_m, ← hprod_k, ← Finset.mul_prod_erase _ _ hm_mem, mul_comm]
      exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have hgeom : (X ^ k - 1 : ℤ[X]) * (∑ j ∈ Finset.range r, (X ^ k) ^ j) = X ^ m - 1 := by
      rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm k r, hmrk]
    rw [← hgeom] at hdiv_poly
    have hxk_ne : (X ^ k - 1 : ℤ[X]) ≠ 0 := by
      intro h
      have he := congrArg (Polynomial.eval (2 : ℤ)) h
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_zero] at he
      have : (1 : ℤ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
      omega
    have hdiv_cyc : Polynomial.cyclotomic m ℤ ∣ ∑ j ∈ Finset.range r, (X ^ k) ^ j :=
      (mul_dvd_mul_iff_left hxk_ne).mp hdiv_poly
    obtain ⟨R, hR⟩ := hdiv_cyc
    have hev := congrArg (Polynomial.eval (2 : ℤ)) hR
    rw [Polynomial.eval_mul, Polynomial.eval_finsetSum] at hev
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hev
    have hnat : ((∑ j ∈ Finset.range r, (2 ^ k) ^ j : ℕ) : ℤ) =
        ∑ j ∈ Finset.range r, ((2 : ℤ) ^ k) ^ j := by
      push_cast; rfl
    rw [← hnat] at hev
    have habs := congrArg Int.natAbs hev
    rw [Int.natAbs_natCast, Int.natAbs_mul] at habs
    exact ⟨(Polynomial.eval 2 R).natAbs, habs⟩
  set A := 2 ^ k
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hr_sum : r ∣ ∑ j ∈ Finset.range r, A ^ j := dvd_trans hrdvd hphi_dvd_geom
  have hr_A : r ∣ A - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hA1, Nat.cast_one, sub_eq_zero]
    have hsum0 : ∑ j ∈ Finset.range r, (A : ZMod r) ^ j = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_sum
      simpa using h0
    have hpowA : (A : ZMod r) ^ r - 1 = 0 := by
      rw [← geom_sum_mul, hsum0, zero_mul]
    rw [ZMod.pow_card] at hpowA
    exact sub_eq_zero.mp hpowA
  set t := (A - 1) / r
  have hA_eq : A = 1 + t * r := by
    have : r * t = A - 1 := Nat.mul_div_cancel' hr_A
    rw [mul_comm t r, this]
    omega
  -- Compute ∑_{j < r} A^j mod r^2 in ZMod (r^2)
  have hpow_mod : ∀ j : ℕ, ((A ^ j : ℕ) : ZMod (r ^ 2)) = 1 + (j : ZMod (r ^ 2)) * (t : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show A ^ (j + 1) = A ^ j * A from pow_succ A j, Nat.cast_mul, ih, hA_eq]
      push_cast
      have hr2_zero : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
        rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
      calc (1 + (j : ZMod (r ^ 2)) * ↑t * ↑r) * (1 + ↑t * ↑r)
          = 1 + ((j : ZMod (r ^ 2)) + 1) * ↑t * ↑r +
              (j : ZMod (r ^ 2)) * ↑t * ↑t * ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) := by ring
        _ = 1 + ((j : ZMod (r ^ 2)) + 1) * ↑t * ↑r := by rw [hr2_zero]; ring
  have hsum_mod : ((∑ j ∈ Finset.range r, A ^ j : ℕ) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    rw [Nat.cast_sum]
    simp_rw [hpow_mod]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsumj : (∑ j ∈ Finset.range r, (j : ZMod (r ^ 2)) * ↑t * ↑r) = 0 := by
      have h1 : (∑ j ∈ Finset.range r, (j : ZMod (r ^ 2)) * ↑t * ↑r) =
          ((∑ j ∈ Finset.range r, j : ℕ) : ZMod (r ^ 2)) * ↑t * ↑r := by
        rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      rw [h1, Finset.sum_range_id]
      obtain ⟨s, hs⟩ := hodd_r
      have hdiv2 : r * (r - 1) / 2 = r * s := by
        rw [show r - 1 = 2 * s by omega, mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv2]
      push_cast
      have hr2_zero : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
        rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
      calc (r : ZMod (r ^ 2)) * ↑s * ↑t * ↑r = (s : ZMod (r ^ 2)) * ↑t * ((r : ZMod (r ^ 2)) * ↑r) := by ring
        _ = 0 := by rw [hr2_zero, mul_zero]
    rw [hsumj, add_zero]
  intro hr2_dvd
  have hr2_sum : r ^ 2 ∣ ∑ j ∈ Finset.range r, A ^ j := dvd_trans hr2_dvd hphi_dvd_geom
  have hzero : ((∑ j ∈ Finset.range r, A ^ j : ℕ) : ZMod (r ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hr2_sum
  rw [hsum_mod] at hzero
  have hr2_r : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp hzero
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd hr.pos hr2_r
  have := hr.two_le
  nlinarith

private lemma exists_prim_prime_of_not_dvd {m D : ℕ} (hm : 2 ≤ m) (hD_dvd : D ∣ phi2 m)
    (hD_pos : 0 < D) (hnot : ¬ (D ∣ m)) :
    ∃ q, q.Prime ∧ q ∣ D ∧ orderOf (2 : ZMod q) = m := by
  by_contra hall
  push Not at hall
  apply hnot
  rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
  intro p
  by_cases hp0 : D.factorization p = 0
  · rw [hp0]; exact Nat.zero_le _
  · have hpmem : p ∈ D.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hp0
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpdvd : p ∣ D := Nat.dvd_of_mem_primeFactors hpmem
    have hne : orderOf (2 : ZMod p) ≠ m := hall p hp hpdvd
    have ⟨hpm, hnsq⟩ := nonprim_prime_dvd_and_not_sq hm hp (dvd_trans hpdvd hD_dvd) hne
    have hm1 : 1 ≤ m.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hpm
    have hnsqD : ¬ (p ^ 2 ∣ D) := fun h => hnsq (dvd_trans h hD_dvd)
    have hDlt : D.factorization p < 2 := by
      by_contra hge; push Not at hge
      exact hnsqD ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hge)
    omega

/-! ### Part 4: Möbius product lower bound for `‖eval z (cyclotomic m ℂ)‖` -/

private lemma one_sub_sum_le_prod {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i hi => (hfs i hi).1)
    have h1 : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left (ih hfs) (by linarith)
    nlinarith

private lemma one_sub_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    1 - x ≤ (1 + x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by linarith)]
  nlinarith

private lemma sum_moebius_mul_eq_totient {m : ℕ} (hm : 0 < m) :
    ∑ x ∈ m.divisorsAntidiagonal, μ x.fst * (x.snd : ℤ) = (Nat.totient m : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun k => (Nat.totient k : ℤ)) (g := fun k => (k : ℤ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n) m hm
  exact h

private lemma moebius_values (k : ℕ) : μ k = 0 ∨ μ k = 1 ∨ μ k = -1 := by
  by_cases h : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors k) with h1 | h1
    · right; left; exact h1
    · right; right; exact h1
  · left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree h

private lemma cyclotomic_norm_lower_bound {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖z‖ ^ Nat.totient m * ∏ d ∈ m.divisors, (1 - ‖z‖ ^ (-(d : ℤ))) ≤
      ‖Polynomial.eval z (Polynomial.cyclotomic m ℂ)‖ := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hzne : ‖z‖ ≠ 0 := ne_of_gt hzpos
  have hg_pos : ∀ n : ℕ, 0 < n → 0 < ‖z ^ n - 1‖ := by
    intro n hn
    have h1 : 1 < ‖z ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ hz (by omega)
    have h2 : ‖z ^ n‖ - ‖(1 : ℂ)‖ ≤ ‖z ^ n - 1‖ := norm_sub_norm_le _ _
    simp only [norm_one] at h2
    linarith
  have hprod : ∀ n > 0, ∏ i ∈ n.divisors, ‖Polynomial.eval z (Polynomial.cyclotomic i ℂ)‖ = ‖z ^ n - 1‖ := by
    intro n hn
    have hp := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℂ
    have he := congrArg (Polynomial.eval z) hp
    rw [Polynomial.eval_prod] at he
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at he
    rw [← norm_prod, he]
  have hf_ne : ∀ n : ℕ, 0 < n → ‖Polynomial.eval z (Polynomial.cyclotomic n ℂ)‖ ≠ 0 := by
    intro n hn h0
    have h1 := hprod n hn
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
    rw [Finset.prod_eq_zero hmem h0] at h1
    linarith [hg_pos n hn]
  have hmob := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    hf_ne (fun n hn => ne_of_gt (hg_pos n hn))).mp hprod m hm
  rw [← hmob]
  have hterm : ∀ x ∈ m.divisorsAntidiagonal,
      0 ≤ ‖z‖ ^ (μ x.fst * (x.snd : ℤ)) * (1 - ‖z‖ ^ (-(x.snd : ℤ))) ∧
      ‖z‖ ^ (μ x.fst * (x.snd : ℤ)) * (1 - ‖z‖ ^ (-(x.snd : ℤ))) ≤ ‖z ^ x.snd - 1‖ ^ μ x.fst := by
    intro x hx
    have hdpos : 0 < x.snd := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hrpow_gt : 1 < ‖z‖ ^ x.snd := one_lt_pow₀ hz (by omega)
    have hinv_lt : ‖z‖ ^ (-(x.snd : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ hrpow_gt
    have hinv_pos : 0 < ‖z‖ ^ (-(x.snd : ℤ)) := by positivity
    have h1sub_pos : 0 < 1 - ‖z‖ ^ (-(x.snd : ℤ)) := by linarith
    refine ⟨mul_nonneg (by positivity) (le_of_lt h1sub_pos), ?_⟩
    rcases moebius_values x.fst with h0 | h1 | hm1
    · rw [h0]; simp
    · rw [h1]
      simp only [one_mul, zpow_natCast, zpow_one]
      have hmul : ‖z‖ ^ x.snd * (1 - ‖z‖ ^ (-(x.snd : ℤ))) = ‖z‖ ^ x.snd - 1 := by
        rw [mul_sub, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      rw [hmul]
      have htri : ‖z ^ x.snd‖ - ‖(1 : ℂ)‖ ≤ ‖z ^ x.snd - 1‖ := norm_sub_norm_le _ _
      simpa [norm_pow] using htri
    · rw [hm1]
      simp only [neg_one_mul, zpow_neg_one]
      have htri : ‖z ^ x.snd - 1‖ ≤ ‖z‖ ^ x.snd * (1 + ‖z‖ ^ (-(x.snd : ℤ))) := by
        have h1 : ‖z ^ x.snd - 1‖ ≤ ‖z ^ x.snd‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        have h2 : ‖z‖ ^ x.snd * (1 + ‖z‖ ^ (-(x.snd : ℤ))) = ‖z‖ ^ x.snd + 1 := by
          rw [mul_add, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
        rw [h2]
        simpa [norm_pow] using h1
      have hinv1 : (‖z‖ ^ x.snd * (1 + ‖z‖ ^ (-(x.snd : ℤ))))⁻¹ ≤ ‖z ^ x.snd - 1‖⁻¹ :=
        inv_anti₀ (hg_pos x.snd hdpos) htri
      have hinv2 : 1 - ‖z‖ ^ (-(x.snd : ℤ)) ≤ (1 + ‖z‖ ^ (-(x.snd : ℤ)))⁻¹ :=
        one_sub_le_inv_one_add (le_of_lt hinv_pos)
      calc ‖z‖ ^ (-(x.snd : ℤ)) * (1 - ‖z‖ ^ (-(x.snd : ℤ)))
          ≤ ‖z‖ ^ (-(x.snd : ℤ)) * (1 + ‖z‖ ^ (-(x.snd : ℤ)))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv2 (le_of_lt hinv_pos)
        _ = (‖z‖ ^ x.snd * (1 + ‖z‖ ^ (-(x.snd : ℤ))))⁻¹ := by
            rw [mul_inv, zpow_neg, zpow_natCast]
        _ ≤ ‖z ^ x.snd - 1‖⁻¹ := hinv1
  have hle := Finset.prod_le_prod (fun x hx => (hterm x hx).1) (fun x hx => (hterm x hx).2)
  rw [Finset.prod_mul_distrib] at hle
  have hfirst : ∏ x ∈ m.divisorsAntidiagonal, ‖z‖ ^ (μ x.fst * (x.snd : ℤ)) = ‖z‖ ^ Nat.totient m := by
    have hzpow_prod : ∀ s : Finset (ℕ × ℕ), ∀ f : ℕ × ℕ → ℤ,
        ∏ x ∈ s, ‖z‖ ^ (f x) = ‖z‖ ^ (∑ x ∈ s, f x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hzne]
    rw [hzpow_prod, sum_moebius_mul_eq_totient hm, zpow_natCast]
  have hsecond : ∏ x ∈ m.divisorsAntidiagonal, (1 - ‖z‖ ^ (-(x.snd : ℤ))) =
      ∏ d ∈ m.divisors, (1 - ‖z‖ ^ (-(d : ℤ))) := by
    rw [Nat.prod_divisorsAntidiagonal' (f := fun _ d => 1 - ‖z‖ ^ (-(d : ℤ)))]
  rw [hfirst, hsecond] at hle
  exact hle

/-! ### Part 4a: Specialization `z = 2` and Zsigmondy for base 2 -/

private lemma geom_half_sum_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 3 N, (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 / 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N < 2
    · have h1 : Finset.Icc 3 (N + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [h1]; norm_num
    · have h3 : 3 ≤ N + 1 := by omega
      have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 3)) = 1 / 4 - (1 / 2 : ℝ) ^ (n + 2) := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]
          ring
      have hbi : ∑ d ∈ Finset.Icc 3 (N + 1), (2 : ℝ) ^ (-(d : ℤ)) =
          ∑ k ∈ Finset.range (N - 1), (1 / 2 : ℝ) ^ (k + 3) := by
        symm
        apply Finset.sum_bij (fun k _ => k + 3)
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro d hd; simp only [Finset.mem_Icc] at hd
          exact ⟨d - 3, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro k _
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [hbi, hsum]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - 1 + 2) := by positivity
      linarith

private lemma phi2_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    (9 / 32 : ℝ) * (2 : ℝ) ^ Nat.totient m ≤ (phi2 m : ℝ) := by
  have hlb := cyclotomic_norm_lower_bound (by omega : 0 < m) (z := (2 : ℂ)) (by norm_num)
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnorm_phi : ‖Polynomial.eval (2 : ℂ) (Polynomial.cyclotomic m ℂ)‖ = (phi2 m : ℝ) := by
    rw [← Polynomial.map_cyclotomic_int m ℂ,
        show (2 : ℂ) = Int.castRingHom ℂ 2 by simp,
        Polynomial.eval_map_apply]
    simp only [Int.coe_castRingHom, Complex.norm_intCast, phi2]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hnorm2, hnorm_phi] at hlb
  have hprod_ge : (9 / 32 : ℝ) ≤ ∏ d ∈ m.divisors, (1 - (2 : ℝ) ^ (-(d : ℤ))) := by
    set N := max m 2
    have hsub : m.divisors ⊆ Finset.Icc 1 N := by
      intro d hd
      have ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
      simp only [Finset.mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hd, le_trans (Nat.le_of_dvd (by omega) hdm) (le_max_left m 2)⟩
    have hle1 : ∏ d ∈ Finset.Icc 1 N, (1 - (2 : ℝ) ^ (-(d : ℤ))) ≤
        ∏ d ∈ m.divisors, (1 - (2 : ℝ) ^ (-(d : ℤ))) := by
      have hfactor : ∀ d ∈ Finset.Icc 1 N, 0 ≤ 1 - (2 : ℝ) ^ (-(d : ℤ)) ∧ 1 - (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hp : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 / 2 := by
          rw [zpow_neg, zpow_natCast, one_div]
          exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 2 ^ 1 ≤ 2 ^ d from Nat.pow_le_pow_right (by omega) hd.1))
        have hpos : 0 < (2 : ℝ) ^ (-(d : ℤ)) := by positivity
        exact ⟨by linarith, by linarith⟩
      rw [← Finset.prod_sdiff hsub]
      have h0 : 0 ≤ ∏ d ∈ m.divisors, (1 - (2 : ℝ) ^ (-(d : ℤ))) :=
        Finset.prod_nonneg (fun d hd => (hfactor d (hsub hd)).1)
      have h1 : ∏ d ∈ Finset.Icc 1 N \ m.divisors, (1 - (2 : ℝ) ^ (-(d : ℤ))) ≤ 1 :=
        Finset.prod_le_one (fun d hd => (hfactor d (Finset.mem_sdiff.mp hd).1).1)
          (fun d hd => (hfactor d (Finset.mem_sdiff.mp hd).1).2)
      nlinarith
    have hsplit : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)] at hle1
    have htail : (3 / 4 : ℝ) ≤ ∏ d ∈ Finset.Icc 3 N, (1 - (2 : ℝ) ^ (-(d : ℤ))) := by
      have h1 := one_sub_sum_le_prod (s := Finset.Icc 3 N) (f := fun d => (2 : ℝ) ^ (-(d : ℤ))) (by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        refine ⟨by positivity, ?_⟩
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow d 2 (by omega)))
      linarith [geom_half_sum_le N]
    rw [← mul_assoc] at hle1
    have h12 : (1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ))) * (1 - (2 : ℝ) ^ (-((2 : ℕ) : ℤ))) = 3 / 8 := by norm_num
    rw [h12] at hle1
    linarith
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ Nat.totient m by positivity]

private lemma exp_gt_64_sq {t : ℕ} (ht : 11 ≤ t) : 64 * t ^ 2 < 9 * 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    rw [pow_succ 2 k]
    nlinarith

private lemma zsigmondy_two {m : ℕ} (hm : 7 ≤ m) :
    ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = m := by
  by_cases hphi : 11 ≤ Nat.totient m
  · have hbound := phi2_lower_bound m (by omega)
    have htot := two_mul_totient_sq_ge m (by omega)
    have hexp := exp_gt_64_sq hphi
    have hlt : m < phi2 m := by
      have h1 : (m : ℝ) < (phi2 m : ℝ) := by
        have htot_r : (m : ℝ) ≤ 2 * (Nat.totient m : ℝ) ^ 2 := by exact_mod_cast htot
        have hexp_r : (64 : ℝ) * (Nat.totient m : ℝ) ^ 2 < 9 * (2 : ℝ) ^ Nat.totient m := by exact_mod_cast hexp
        linarith
      exact_mod_cast h1
    have hpos : 0 < phi2 m := by omega
    have hnot : ¬ (phi2 m ∣ m) := fun h => by
      have := Nat.le_of_dvd (by omega) h; omega
    obtain ⟨q, hq, _, hord⟩ := exists_prim_prime_of_not_dvd (by omega) (dvd_refl _) hpos hnot
    exact ⟨q, hq, hord⟩
  · have hmem := small_totient_classification hm (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨127, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨17, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨73, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨11, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨23, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨13, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨43, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨151, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨257, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨19, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨41, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨683, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨241, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩
    · exact ⟨331, by norm_num, orderOf_two_eq_of (by omega) (by decide) (by decide)⟩

/-! ### Part 4b: Specialization `z = ±(1 + I)` for odd `u` -/

private lemma geom_sqrt2_odd_sum_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (Real.sqrt 2) ^ (-(2 * k + 1 : ℤ)) ≤ 36 / 100 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 72 / 100 := by
    have : (1 : ℝ) ≤ (72 / 100) * Real.sqrt 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ ((72 / 100 : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, hsq]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rw [inv_le_iff_one_le_mul₀ hsq_pos]
    linarith
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
    intro n
    cases n with
    | zero => norm_num
    | succ n =>
      have hval : ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j = 2 - (1 / 2 : ℝ) ^ n := by
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      rw [hval]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
  by_cases hN : N < 2
  · have : Finset.Icc 2 N = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this]; norm_num
  · have hbi : ∑ k ∈ Finset.Icc 2 N, (Real.sqrt 2) ^ (-(2 * k + 1 : ℤ)) =
        (1 / 4) * (Real.sqrt 2)⁻¹ * ∑ j ∈ Finset.range (N - 1), (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_bij (fun j _ => j + 2)
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - 2, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro j _
        have hexp : -(2 * ((j + 2 : ℕ) : ℤ) + 1) = -((2 * (j + 2) + 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_neg, zpow_natCast, pow_succ, pow_mul, hsq, pow_add]
        simp only [one_div, inv_pow, mul_inv]
        norm_num
        ring
    rw [hbi]
    have h1 := hsum (N - 1)
    nlinarith [inv_pos.mpr hsq_pos]

private lemma cyclotomic_norm_sq_lower_bound_sqrt2 {u : ℕ} (hu : Odd u)
    {z : ℂ} (hnorm : ‖z‖ = Real.sqrt 2) :
    (1 / 75 : ℝ) * (2 : ℝ) ^ Nat.totient u ≤ ‖Polynomial.eval z (Polynomial.cyclotomic u ℂ)‖ ^ 2 := by
  have hu_pos : 0 < u := by obtain ⟨k, hk⟩ := hu; omega
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_pos : 0 < Real.sqrt 2 := by linarith
  have hlb := cyclotomic_norm_lower_bound hu_pos (z := z) (by linarith)
  rw [hnorm] at hlb
  have hprod_ge : (29 / 100 : ℝ) * (64 / 100) * (64 / 100) ≤
      ∏ d ∈ u.divisors, (1 - (Real.sqrt 2) ^ (-(d : ℤ))) := by
    set N := max u 2
    set S := (Finset.range (N + 1)).image (fun k => 2 * k + 1)
    have hsub : u.divisors ⊆ S := by
      intro d hd
      have ⟨hdu, _⟩ := Nat.mem_divisors.mp hd
      have hd_odd : Odd d := hu.of_dvd_nat hdu
      obtain ⟨k, hk⟩ := hd_odd
      have hdle : d ≤ u := Nat.le_of_dvd hu_pos hdu
      exact Finset.mem_image.mpr ⟨k, by simp only [Finset.mem_range]; omega, by omega⟩
    have hfactor : ∀ d ∈ S, 0 ≤ 1 - (Real.sqrt 2) ^ (-(d : ℤ)) ∧ 1 - (Real.sqrt 2) ^ (-(d : ℤ)) ≤ 1 := by
      intro d hd
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      have hge1 : 1 ≤ (Real.sqrt 2) ^ (2 * k + 1) := one_le_pow₀ (le_of_lt hsq_gt)
      have hle1 : (Real.sqrt 2) ^ (-((2 * k + 1 : ℕ) : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ hge1
      have hpos : 0 < (Real.sqrt 2) ^ (-((2 * k + 1 : ℕ) : ℤ)) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hle1 : ∏ d ∈ S, (1 - (Real.sqrt 2) ^ (-(d : ℤ))) ≤
        ∏ d ∈ u.divisors, (1 - (Real.sqrt 2) ^ (-(d : ℤ))) := by
      rw [← Finset.prod_sdiff hsub]
      have h0 : 0 ≤ ∏ d ∈ u.divisors, (1 - (Real.sqrt 2) ^ (-(d : ℤ))) :=
        Finset.prod_nonneg (fun d hd => (hfactor d (hsub hd)).1)
      have h1 : ∏ d ∈ S \ u.divisors, (1 - (Real.sqrt 2) ^ (-(d : ℤ))) ≤ 1 :=
        Finset.prod_le_one (fun d hd => (hfactor d (Finset.mem_sdiff.mp hd).1).1)
          (fun d hd => (hfactor d (Finset.mem_sdiff.mp hd).1).2)
      nlinarith
    have hprod_S : ∏ d ∈ S, (1 - (Real.sqrt 2) ^ (-(d : ℤ))) =
        ∏ k ∈ Finset.range (N + 1), (1 - (Real.sqrt 2) ^ (-(2 * k + 1 : ℤ))) := by
      rw [Finset.prod_image (fun a _ b _ h => by omega)]
      apply Finset.prod_congr rfl
      intro k _
      push_cast; rfl
    rw [hprod_S] at hle1
    have hsplit : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)] at hle1
    have h0_ge : (29 / 100 : ℝ) ≤ 1 - (Real.sqrt 2) ^ (-(2 * (0 : ℕ) + 1 : ℤ)) := by
      have : (Real.sqrt 2) ^ (-(2 * (0 : ℕ) + 1 : ℤ)) = (Real.sqrt 2)⁻¹ := by
        simp [zpow_neg]
      rw [this]
      have : (Real.sqrt 2)⁻¹ ≤ 71 / 100 := by
        rw [inv_le_iff_one_le_mul₀ hsq_pos]
        have : (1 : ℝ) ^ 2 ≤ ((71 / 100 : ℝ) * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, hsq]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have h1_ge : (64 / 100 : ℝ) ≤ 1 - (Real.sqrt 2) ^ (-(2 * (1 : ℕ) + 1 : ℤ)) := by
      have hcube : (Real.sqrt 2) ^ (-(2 * (1 : ℕ) + 1 : ℤ)) = (2 * Real.sqrt 2)⁻¹ := by
        rw [show -(2 * (1 : ℕ) + 1 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        congr 1
        calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hsq]
      rw [hcube]
      have : (2 * Real.sqrt 2)⁻¹ ≤ 36 / 100 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have : (1 : ℝ) ^ 2 ≤ ((36 / 100 : ℝ) * (2 * Real.sqrt 2)) ^ 2 := by
          rw [mul_pow, mul_pow, hsq]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have htail_ge : (64 / 100 : ℝ) ≤ ∏ k ∈ Finset.Icc 2 N, (1 - (Real.sqrt 2) ^ (-(2 * k + 1 : ℤ))) := by
      have h1 := one_sub_sum_le_prod (s := Finset.Icc 2 N)
        (f := fun k => (Real.sqrt 2) ^ (-(2 * k + 1 : ℤ))) (by
          intro k hk
          refine ⟨by positivity, ?_⟩
          rw [show -(2 * k + 1 : ℤ) = -((2 * k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_lt hsq_gt)))
      linarith [geom_sqrt2_odd_sum_le N]
    have hbc : (64 / 100 : ℝ) * (64 / 100) ≤
        (1 - (Real.sqrt 2) ^ (-(2 * (1 : ℕ) + 1 : ℤ))) *
        ∏ k ∈ Finset.Icc 2 N, (1 - (Real.sqrt 2) ^ (-(2 * k + 1 : ℤ))) :=
      mul_le_mul h1_ge htail_ge (by norm_num) (le_trans (by norm_num) h1_ge)
    have habc : (29 / 100 : ℝ) * ((64 / 100) * (64 / 100)) ≤
        (1 - (Real.sqrt 2) ^ (-(2 * (0 : ℕ) + 1 : ℤ))) *
        ((1 - (Real.sqrt 2) ^ (-(2 * (1 : ℕ) + 1 : ℤ))) *
        ∏ k ∈ Finset.Icc 2 N, (1 - (Real.sqrt 2) ^ (-(2 * k + 1 : ℤ)))) :=
      mul_le_mul h0_ge hbc (by norm_num) (le_trans (by norm_num) h0_ge)
    exact le_trans (by rw [mul_assoc]; exact habc) hle1
  have hmul : (Real.sqrt 2) ^ Nat.totient u * ((29 / 100 : ℝ) * (64 / 100) * (64 / 100)) ≤
      ‖Polynomial.eval z (Polynomial.cyclotomic u ℂ)‖ := by
    have h1 := mul_le_mul_of_nonneg_left hprod_ge (by positivity : (0 : ℝ) ≤ (Real.sqrt 2) ^ Nat.totient u)
    linarith
  have hsq_le : ((Real.sqrt 2) ^ Nat.totient u * ((29 / 100 : ℝ) * (64 / 100) * (64 / 100))) ^ 2 ≤
      ‖Polynomial.eval z (Polynomial.cyclotomic u ℂ)‖ ^ 2 := by
    have hnn : 0 ≤ (Real.sqrt 2) ^ Nat.totient u * ((29 / 100 : ℝ) * (64 / 100) * (64 / 100)) := by positivity
    nlinarith
  have hpow2 : ((Real.sqrt 2) ^ Nat.totient u) ^ 2 = (2 : ℝ) ^ Nat.totient u := by
    rw [← pow_mul, mul_comm, pow_mul, hsq]
  have hconst : (1 / 75 : ℝ) ≤ ((29 / 100 : ℝ) * (64 / 100) * (64 / 100)) ^ 2 := by norm_num
  rw [mul_pow, hpow2] at hsq_le
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ Nat.totient u by positivity]

/-! ### Part 5: Aurifeuillian factorization in `GaussianInt` -/

private def giToComplex : GaussianInt →+* ℂ :=
  Zsqrtd.lift ⟨Complex.I, by simp⟩

private lemma giToComplex_apply (w : GaussianInt) :
    giToComplex w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := rfl

private lemma norm_sq_giToComplex (w : GaussianInt) :
    ‖giToComplex w‖ ^ 2 = (w.norm.natAbs : ℝ) := by
  rw [giToComplex_apply]
  have hnorm_sq : ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ ^ 2 = (w.re : ℝ) ^ 2 + (w.im : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [hnorm_sq]
  have hnn : 0 ≤ w.norm := GaussianInt.norm_nonneg w
  have hcast : (w.norm.natAbs : ℝ) = (w.norm : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
  rw [hcast, Zsqrtd.norm_def]
  push_cast
  ring

private def α : GaussianInt := ⟨1, 1⟩

private noncomputable def aurifA (u : ℕ) : ℕ :=
  (Polynomial.aeval α (Polynomial.cyclotomic u ℤ)).norm.natAbs

private noncomputable def aurifB (u : ℕ) : ℕ :=
  (Polynomial.aeval (-α) (Polynomial.cyclotomic u ℤ)).norm.natAbs

private lemma aurifA_cast (u : ℕ) :
    (aurifA u : ℝ) = ‖Polynomial.eval (1 + Complex.I) (Polynomial.cyclotomic u ℂ)‖ ^ 2 := by
  unfold aurifA
  rw [← norm_sq_giToComplex]
  congr 2
  rw [← Polynomial.map_cyclotomic_int u ℂ, Polynomial.eval_map, Polynomial.aeval_def]
  rw [Polynomial.hom_eval₂]
  have h1 : giToComplex.comp (algebraMap ℤ GaussianInt) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have h2 : giToComplex α = 1 + Complex.I := by simp [giToComplex_apply, α]
  rw [h1, h2]

private lemma aurifB_cast (u : ℕ) :
    (aurifB u : ℝ) = ‖Polynomial.eval (-(1 + Complex.I)) (Polynomial.cyclotomic u ℂ)‖ ^ 2 := by
  unfold aurifB
  rw [← norm_sq_giToComplex]
  congr 2
  rw [← Polynomial.map_cyclotomic_int u ℂ, Polynomial.eval_map, Polynomial.aeval_def]
  rw [Polynomial.hom_eval₂]
  have h1 : giToComplex.comp (algebraMap ℤ GaussianInt) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have h2 : giToComplex (-α) = -(1 + Complex.I) := by simp [giToComplex_apply, α]; ring
  rw [h1, h2]

private lemma norm_natAbs_prod (s : Finset ℕ) (f : ℕ → GaussianInt) :
    (∏ i ∈ s, f i).norm.natAbs = ∏ i ∈ s, (f i).norm.natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Zsqrtd.norm_mul, Int.natAbs_mul, ih]

private lemma prod_aurifA {u : ℕ} (hu : 0 < u) :
    ∏ d ∈ u.divisors, aurifA d = (α ^ u - 1).norm.natAbs := by
  have hp := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hu ℤ
  have he := congrArg (Polynomial.aeval α) hp
  rw [map_prod] at he
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at he
  have hn := congrArg (fun w : GaussianInt => w.norm.natAbs) he
  rw [norm_natAbs_prod] at hn
  exact hn

private lemma prod_aurifB {u : ℕ} (hu : Odd u) :
    ∏ d ∈ u.divisors, aurifB d = (α ^ u + 1).norm.natAbs := by
  have hupos : 0 < u := by obtain ⟨k, hk⟩ := hu; omega
  have hp := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hupos ℤ
  have he := congrArg (Polynomial.aeval (-α)) hp
  rw [map_prod] at he
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at he
  rw [hu.neg_pow] at he
  have hneg : -α ^ u - 1 = -(α ^ u + 1) := by ring
  rw [hneg] at he
  have hn := congrArg (fun w : GaussianInt => w.norm.natAbs) he
  rw [norm_natAbs_prod, Zsqrtd.norm_neg] at hn
  exact hn

private lemma alpha_sq : α ^ 2 = ⟨0, 2⟩ := by
  ext <;> simp [α, sq]

private lemma alpha_pow_four : α ^ 4 = ⟨-4, 0⟩ := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, alpha_sq]
  ext <;> simp

private lemma alpha_odd_re_im (k : ℕ) :
    (α ^ (2 * k + 1)).re.natAbs = 2 ^ k ∧ (α ^ (2 * k + 1)).im.natAbs = 2 ^ k := by
  induction k with
  | zero => simp [α]
  | succ k ih =>
    have hpow : α ^ (2 * (k + 1) + 1) = α ^ 2 * α ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, alpha_sq]
    have hre : ((⟨0, 2⟩ : GaussianInt) * α ^ (2 * k + 1)).re = -2 * (α ^ (2 * k + 1)).im := by
      simp
    have him : ((⟨0, 2⟩ : GaussianInt) * α ^ (2 * k + 1)).im = 2 * (α ^ (2 * k + 1)).re := by
      simp
    rw [hre, him, Int.natAbs_mul, Int.natAbs_mul, ih.1, ih.2]
    norm_num [pow_succ, mul_comm]

private lemma alpha_norm_prod_eq {u : ℕ} (hu : Odd u) :
    (α ^ u - 1).norm.natAbs * (α ^ u + 1).norm.natAbs = 2 ^ (2 * u) + 1 := by
  obtain ⟨k, rfl⟩ := hu
  rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul]
  have hmul : (α ^ (2 * k + 1) - 1) * (α ^ (2 * k + 1) + 1) = α ^ (4 * k + 2) - 1 := by
    have : α ^ (2 * k + 1) * α ^ (2 * k + 1) = α ^ (4 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    linear_combination this
  rw [hmul]
  have hpow : α ^ (4 * k + 2) = ⟨0, (-4) ^ k * 2⟩ := by
    rw [pow_add, pow_mul, alpha_pow_four, alpha_sq]
    have h4 : ∀ n : ℕ, (⟨-4, 0⟩ : GaussianInt) ^ n = ⟨(-4) ^ n, 0⟩ := by
      intro n
      induction n with
      | zero => ext <;> simp
      | succ n ih => rw [pow_succ, pow_succ, ih]; ext <;> simp
    rw [h4 k]
    ext <;> simp
  rw [hpow]
  have hnorm : ((⟨0, (-4) ^ k * 2⟩ : GaussianInt) - 1).norm = 2 ^ (2 * (2 * k + 1)) + 1 := by
    have hsub : (⟨0, (-4) ^ k * 2⟩ : GaussianInt) - 1 = ⟨-1, (-4) ^ k * 2⟩ := by ext <;> simp
    rw [hsub, Zsqrtd.norm_def]
    have h16 : ((-4 : ℤ) ^ k) ^ 2 = (2 : ℤ) ^ (4 * k) := by
      rw [← pow_mul, mul_comm, pow_mul]
      have : (-4 : ℤ) ^ 2 = 2 ^ 4 := by norm_num
      rw [this, ← pow_mul, mul_comm]
    have hpow2 : (2 : ℤ) ^ (2 * (2 * k + 1)) = (2 : ℤ) ^ (4 * k) * 4 := by
      rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega, pow_add]; norm_num
    rw [hpow2]
    linear_combination 4 * h16
  rw [hnorm]
  exact_mod_cast Int.natAbs_natCast (2 ^ (2 * (2 * k + 1)) + 1)

private lemma alpha_norm_coprime {u : ℕ} (hu : Odd u) :
    Nat.Coprime (α ^ u - 1).norm.natAbs (α ^ u + 1).norm.natAbs := by
  obtain ⟨k, rfl⟩ := hu
  set g := Nat.gcd (α ^ (2 * k + 1) - 1).norm.natAbs (α ^ (2 * k + 1) + 1).norm.natAbs
  have hodd_prod : Odd ((α ^ (2 * k + 1) - 1).norm.natAbs * (α ^ (2 * k + 1) + 1).norm.natAbs) := by
    rw [alpha_norm_prod_eq ⟨k, rfl⟩]
    refine ⟨2 ^ (4 * k + 1), ?_⟩
    rw [show 2 * (2 * k + 1) = (4 * k + 1) + 1 by omega, pow_succ']
  have hg_odd : Odd g :=
    (Nat.odd_mul.mp hodd_prod).1.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hdiff : (α ^ (2 * k + 1) + 1).norm - (α ^ (2 * k + 1) - 1).norm = 4 * (α ^ (2 * k + 1)).re := by
    simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub,
      Zsqrtd.re_one, Zsqrtd.im_one]
    ring
  have hg_dvd_diff : (g : ℤ) ∣ 4 * (α ^ (2 * k + 1)).re := by
    rw [← hdiff]
    have h1 : (g : ℤ) ∣ (α ^ (2 * k + 1) - 1).norm := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have h2 : (g : ℤ) ∣ (α ^ (2 * k + 1) + 1).norm := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact dvd_sub h2 h1
  have hg_dvd_pow2 : g ∣ 2 ^ (k + 2) := by
    have hnat : g ∣ (4 * (α ^ (2 * k + 1)).re).natAbs := Int.natCast_dvd.mp hg_dvd_diff
    rw [Int.natAbs_mul, (alpha_odd_re_im k).1] at hnat
    simpa [pow_add, mul_comm] using hnat
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_pow2
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa [g, Nat.Coprime] using hj
  · exfalso
    have h2g : 2 ∣ g := by rw [hj]; exact dvd_pow_self 2 hj0
    exact (Nat.not_even_iff_odd.mpr hg_odd) (even_iff_two_dvd.mpr h2g)

private lemma prod_phi2_four_mul {u : ℕ} (hu : Odd u) :
    ∏ d ∈ u.divisors, phi2 (4 * d) = 2 ^ (2 * u) + 1 := by
  have hupos : 0 < u := by obtain ⟨k, hk⟩ := hu; omega
  have h4 := prod_phi2_eq (4 * u) (by omega)
  have h2 := prod_phi2_eq (2 * u) (by omega)
  have hdisj : Disjoint (2 * u).divisors (u.divisors.image (4 * ·)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he2
    have h4d : 4 * d ∣ 2 * u := (Nat.mem_divisors.mp he1).1
    have h2d : 2 * d ∣ u := by
      obtain ⟨c, hc⟩ := h4d
      exact ⟨c, by linarith⟩
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 d) h2d))
  have hunion : (4 * u).divisors = (2 * u).divisors ∪ u.divisors.image (4 * ·) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨he, _⟩
      by_cases h2e : e ∣ 2 * u
      · left; exact ⟨h2e, by omega⟩
      · right
        have h4div : 4 ∣ e := by
          by_contra hn4
          by_cases h2div : 2 ∣ e
          · obtain ⟨v, rfl⟩ := h2div
            have hv2 : ¬ 2 ∣ v := fun ⟨w, hw⟩ => hn4 ⟨w, by omega⟩
            have hcop : Nat.Coprime v 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hv2).symm
            have hv2u : v ∣ 2 * u := by
              obtain ⟨c, hc⟩ := he
              exact ⟨c, by linarith⟩
            have hvu : v ∣ u := hcop.dvd_of_dvd_mul_left hv2u
            exact h2e (Nat.mul_dvd_mul_left 2 hvu)
          · have hcop : Nat.Coprime e 4 :=
              ((Nat.prime_two.coprime_iff_not_dvd.mpr h2div).symm).pow_right 2
            have heu : e ∣ u := hcop.dvd_of_dvd_mul_left he
            exact h2e (dvd_trans heu (dvd_mul_left u 2))
        obtain ⟨d, rfl⟩ := h4div
        have hdu : d ∣ u := by
          obtain ⟨c, hc⟩ := he
          exact ⟨c, by linarith⟩
        exact ⟨d, ⟨hdu, by omega⟩, rfl⟩
    · rintro (⟨h2e, _⟩ | ⟨d, ⟨hdu, _⟩, rfl⟩)
      · exact ⟨dvd_trans h2e ⟨2, by ring⟩, by omega⟩
      · exact ⟨Nat.mul_dvd_mul_left 4 hdu, by omega⟩
  rw [hunion, Finset.prod_union hdisj, h2,
      Finset.prod_image (fun a _ b _ h => by omega)] at h4
  have hfact : 2 ^ (4 * u) - 1 = (2 ^ (2 * u) - 1) * (2 ^ (2 * u) + 1) := by
    have h1 : 1 ≤ 2 ^ (2 * u) := Nat.one_le_pow _ _ (by omega)
    zify [h1, show 1 ≤ 2 ^ (4 * u) from Nat.one_le_pow _ _ (by omega)]
    rw [show 4 * u = 2 * u + 2 * u by omega, pow_add]
    ring
  rw [hfact] at h4
  have hpos : 0 < 2 ^ (2 * u) - 1 := by
    have : 2 ≤ 2 ^ (2 * u) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact Nat.eq_of_mul_eq_mul_left hpos h4

private lemma aurifA_mul_aurifB_eq_phi2 :
    ∀ u : ℕ, Odd u → aurifA u * aurifB u = phi2 (4 * u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    have hupos : 0 < u := by obtain ⟨k, hk⟩ := hu; omega
    have hlhs : ∏ d ∈ u.divisors, (aurifA d * aurifB d) = 2 ^ (2 * u) + 1 := by
      rw [Finset.prod_mul_distrib, prod_aurifA hupos, prod_aurifB hu, alpha_norm_prod_eq hu]
    have hrhs : ∏ d ∈ u.divisors, phi2 (4 * d) = 2 ^ (2 * u) + 1 := prod_phi2_four_mul hu
    have hmem : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_refl u, by omega⟩
    have heq : ∏ d ∈ u.divisors, (aurifA d * aurifB d) = ∏ d ∈ u.divisors, phi2 (4 * d) := by
      rw [hlhs, hrhs]
    rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem] at heq
    have herase : ∏ d ∈ u.divisors.erase u, (aurifA d * aurifB d) =
        ∏ d ∈ u.divisors.erase u, phi2 (4 * d) := by
      apply Finset.prod_congr rfl
      intro d hd
      rw [Finset.mem_erase, Nat.mem_divisors] at hd
      have hdlt : d < u := lt_of_le_of_ne (Nat.le_of_dvd hupos hd.2.1) hd.1
      exact ih d hdlt (hu.of_dvd_nat hd.2.1)
    rw [herase] at heq
    have hpos : 0 < ∏ d ∈ u.divisors.erase u, phi2 (4 * d) := by
      apply Finset.prod_pos
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
      obtain ⟨k, hk⟩ := odd_phi2 (4 * d) (by omega)
      omega
    exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma aurifA_coprime_aurifB {u : ℕ} (hu : Odd u) :
    Nat.Coprime (aurifA u) (aurifB u) := by
  have hupos : 0 < u := by obtain ⟨k, hk⟩ := hu; omega
  have hmem : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_refl u, by omega⟩
  have hA : aurifA u ∣ (α ^ u - 1).norm.natAbs := by
    rw [← prod_aurifA hupos]; exact Finset.dvd_prod_of_mem _ hmem
  have hB : aurifB u ∣ (α ^ u + 1).norm.natAbs := by
    rw [← prod_aurifB hu]; exact Finset.dvd_prod_of_mem _ hmem
  exact (alpha_norm_coprime hu).coprime_dvd_left hA |>.coprime_dvd_right hB

private lemma exp_gt_75_sq {t : ℕ} (ht : 14 ≤ t) : 75 * t ^ 2 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    rw [pow_succ 2 k]
    nlinarith

private lemma aurif_gt_u {u : ℕ} (hu : Odd u) (hphi : 14 ≤ Nat.totient u) :
    u < aurifA u ∧ u < aurifB u := by
  have htot := totient_sq_ge_of_odd u hu
  have hexp := exp_gt_75_sq hphi
  have hnorm1 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hnorm2 : ‖-((1 : ℂ) + Complex.I)‖ = Real.sqrt 2 := by
    rw [norm_neg, hnorm1]
  have hA := cyclotomic_norm_sq_lower_bound_sqrt2 hu hnorm1
  have hB := cyclotomic_norm_sq_lower_bound_sqrt2 hu hnorm2
  rw [← aurifA_cast] at hA
  rw [← aurifB_cast] at hB
  have htot_r : (u : ℝ) ≤ (Nat.totient u : ℝ) ^ 2 := by exact_mod_cast htot
  have hexp_r : (75 : ℝ) * (Nat.totient u : ℝ) ^ 2 < (2 : ℝ) ^ Nat.totient u := by exact_mod_cast hexp
  exact ⟨by exact_mod_cast (by linarith : (u : ℝ) < (aurifA u : ℝ)),
         by exact_mod_cast (by linarith : (u : ℝ) < (aurifB u : ℝ))⟩

/-! ### Part 6: Final assembly for all primes `p ≥ 17` -/

private lemma exists_large_prime_for_prime {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 2 ∧ p - 1 ∣ q - 1 ∧ p < q := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · omega
    · exact h
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h1 | h3 | h5 | h7
  · -- Case p % 8 = 1: 2 is a square mod p, so orderOf (2 : ZMod p) < p - 1
    have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h1)
    obtain ⟨x, hx⟩ := hsq
    have hx2 : x ^ 2 = 2 := by rw [sq]; exact hx.symm
    have hx0 : x ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at hx2
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hx2.symm)
      have := Nat.le_of_dvd (by omega) hd; omega
    have hhalf : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← hx2, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx0
    have hord_ne : orderOf (2 : ZMod p) ≠ p - 1 := by
      have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hhalf
      have hle : orderOf (2 : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨q, hq, hqord⟩ := zsigmondy_two (m := p - 1) (by omega)
    have hne : q ≠ p := by intro h; subst h; exact hord_ne hqord
    have ⟨_, hdvd, hsub⟩ := prime_of_orderOf_two hq (by omega) hqord
    exact ⟨q, hq, of_dvd_two_pow_sub_one hp hq hdvd hsub hne⟩
  · -- Case p % 8 = 3 (so p % 4 = 3)
    by_cases hord : orderOf (2 : ZMod p) = p - 1
    · set u := (p - 1) / 2
      have hu_eq : 2 * u = p - 1 := by omega
      have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
      have hu7 : 7 ≤ u := by omega
      obtain ⟨q, hq, hqord⟩ := zsigmondy_two hu7
      have hne : q ≠ p := by intro h; subst h; omega
      have ⟨hq2, hdvd_u, hsub_u⟩ := prime_of_orderOf_two hq (by omega) hqord
      have hq_odd : q % 2 = 1 := by
        rcases Nat.Prime.eq_two_or_odd hq with h | h <;> omega
      have h2sub : 2 ∣ q - 1 := by omega
      have hcop : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hsub : p - 1 ∣ q - 1 := by rw [← hu_eq]; exact hcop.mul_dvd_of_dvd_of_dvd h2sub hsub_u
      have hdvd : q ∣ 2 ^ (p - 1) - 1 := by
        refine dvd_trans hdvd_u ?_
        have hfact : 2 ^ (p - 1) - 1 = (2 ^ u - 1) * (2 ^ u + 1) := by
          have h1 : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by omega)
          zify [h1, show 1 ≤ 2 ^ (p - 1) from Nat.one_le_pow _ _ (by omega)]
          rw [← hu_eq, two_mul, pow_add]
          ring
        rw [hfact]; exact dvd_mul_right _ _
      exact ⟨q, hq, of_dvd_two_pow_sub_one hp hq hdvd hsub hne⟩
    · obtain ⟨q, hq, hqord⟩ := zsigmondy_two (m := p - 1) (by omega)
      have hne : q ≠ p := by intro h; subst h; exact hord hqord
      have ⟨_, hdvd, hsub⟩ := prime_of_orderOf_two hq (by omega) hqord
      exact ⟨q, hq, of_dvd_two_pow_sub_one hp hq hdvd hsub hne⟩
  · -- Case p % 8 = 5: Aurifeuillian factorization p - 1 = 4 * u
    set u := (p - 1) / 4
    have hu_eq : 4 * u = p - 1 := by omega
    have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
    have hu7 : 7 ≤ u := by
      by_contra hlt
      have : u = 5 := by omega
      have hp21 : p = 21 := by omega
      rw [hp21] at hp
      exact absurd hp (by norm_num)
    by_cases hphi : 14 ≤ Nat.totient u
    · obtain ⟨hAgt, hBgt⟩ := aurif_gt_u hu_odd hphi
      have hAB := aurifA_mul_aurifB_eq_phi2 u hu_odd
      have hAdvd : aurifA u ∣ phi2 (4 * u) := ⟨aurifB u, hAB.symm⟩
      have hBdvd : aurifB u ∣ phi2 (4 * u) := ⟨aurifA u, by rw [mul_comm (aurifB u), hAB]⟩
      have hAodd : Odd (aurifA u) := (odd_phi2 (4 * u) (by omega)).of_dvd_nat hAdvd
      have hBodd : Odd (aurifB u) := (odd_phi2 (4 * u) (by omega)).of_dvd_nat hBdvd
      have hAnot : ¬ (aurifA u ∣ 4 * u) := by
        intro h
        have hcop : Nat.Coprime (aurifA u) 4 := by
          have : Nat.Coprime (aurifA u) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
            (fun hd => (Nat.not_even_iff_odd.mpr hAodd) (even_iff_two_dvd.mpr hd))).symm
          exact this.pow_right 2
        have hdu : aurifA u ∣ u := hcop.dvd_of_dvd_mul_left h
        have := Nat.le_of_dvd (by omega) hdu
        omega
      have hBnot : ¬ (aurifB u ∣ 4 * u) := by
        intro h
        have hcop : Nat.Coprime (aurifB u) 4 := by
          have : Nat.Coprime (aurifB u) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
            (fun hd => (Nat.not_even_iff_odd.mpr hBodd) (even_iff_two_dvd.mpr hd))).symm
          exact this.pow_right 2
        have hdu : aurifB u ∣ u := hcop.dvd_of_dvd_mul_left h
        have := Nat.le_of_dvd (by omega) hdu
        omega
      obtain ⟨q₁, hq₁, hq₁A, hq₁ord⟩ := exists_prim_prime_of_not_dvd (by omega) hAdvd (by omega) hAnot
      obtain ⟨q₂, hq₂, hq₂B, hq₂ord⟩ := exists_prim_prime_of_not_dvd (by omega) hBdvd (by omega) hBnot
      have hqne : q₁ ≠ q₂ := by
        intro heq; subst heq
        have hd : q₁ ∣ Nat.gcd (aurifA u) (aurifB u) := Nat.dvd_gcd hq₁A hq₂B
        rw [(aurifA_coprime_aurifB hu_odd).gcd_eq_one] at hd
        have := Nat.le_of_dvd (by omega) hd
        have := hq₁.two_le
        omega
      rw [hu_eq] at hq₁ord hq₂ord
      by_cases hq₁p : q₁ = p
      · have hne : q₂ ≠ p := by omega
        have ⟨_, hdvd, hsub⟩ := prime_of_orderOf_two hq₂ (by omega) hq₂ord
        exact ⟨q₂, hq₂, of_dvd_two_pow_sub_one hp hq₂ hdvd hsub hne⟩
      · have ⟨_, hdvd, hsub⟩ := prime_of_orderOf_two hq₁ (by omega) hq₁ord
        exact ⟨q₁, hq₁, of_dvd_two_pow_sub_one hp hq₁ hdvd hsub hq₁p⟩
    · have hmem := small_odd_totient_classification hu_odd hu7 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h
      · have hp29 : p = 29 := by omega
        rw [hp29]; exact ⟨113, by norm_num, by norm_num, by norm_num, by omega⟩
      · have hp37 : p = 37 := by omega
        rw [hp37]; exact ⟨109, by norm_num, by norm_num, by norm_num, by omega⟩
      · have hp45 : p = 45 := by omega
        rw [hp45] at hp; exact absurd hp (by norm_num)
      · have hp53 : p = 53 := by omega
        rw [hp53]; exact ⟨157, by norm_num, by norm_num, by norm_num, by omega⟩
      · have hp61 : p = 61 := by omega
        rw [hp61]; exact ⟨1321, by norm_num, by norm_num, by norm_num, by omega⟩
      · have hp85 : p = 85 := by omega
        rw [hp85] at hp; exact absurd hp (by norm_num)
  · -- Case p % 8 = 7 (2 is also a square mod p!)
    have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
    obtain ⟨x, hx⟩ := hsq
    have hx2 : x ^ 2 = 2 := by rw [sq]; exact hx.symm
    have hx0 : x ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at hx2
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hx2.symm)
      have := Nat.le_of_dvd (by omega) hd; omega
    have hhalf : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← hx2, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx0
    have hord_ne : orderOf (2 : ZMod p) ≠ p - 1 := by
      have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hhalf
      have hle : orderOf (2 : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨q, hq, hqord⟩ := zsigmondy_two (m := p - 1) (by omega)
    have hne : q ≠ p := by intro h; subst h; exact hord_ne hqord
    have ⟨_, hdvd, hsub⟩ := prime_of_orderOf_two hq (by omega) hqord
    exact ⟨q, hq, of_dvd_two_pow_sub_one hp hq hdvd hsub hne⟩

end OMA.S_oeis_a287945_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a287945.main := by
  intro n hn
  obtain ⟨hp, hp17⟩ := OMA.S_oeis_a287945_Proof.pr_ge_17 hn
  exact OMA.S_oeis_a287945_Proof.exists_large_prime_for_prime hp hp17
