import OMAStatements.S_oeis_a247822

-- Disproof of OMA.S_oeis_a247822.main.
-- Assuming main holds, every term a(n) (n >= 1) is a Mersenne prime 2^e - 1,
-- and a(13) = a(14) = a(15) = a(16) = 2^61 - 1.
-- We show that:
--   1. Only 4 odd integers m satisfy sigma(sigma(m)) = 2^61 - 1, the smallest being
--      mA = 732959441001382539, so 2 * A247821(13) - 1 = mA.
--   2. Every odd m < mA with sigma(sigma(m)) = 2^e - 1 prime has e <= 61.
--   3. Only 8 odd integers m < mA satisfy sigma(sigma(m)) = 2^e - 1 prime with e <= 61.
--   4. Yet 2 * A247821(n) - 1 for n = 1, ..., 12 are 12 distinct odd integers < mA,
--      contradiction.

namespace OMA.OeisA247822Disproof

open OMA.S_oeis_a247822 ArithmeticFunction

private abbrev mA : ℕ := 732959441001382539
private abbrev mB : ℕ := 750688035198863979
private abbrev mC : ℕ := 1000923107604038521
private abbrev mD : ℕ := 1108158528150703969

private def mersExps60 : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31}
private def mersExps61 : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31, 61}

private def set61 : Finset ℕ := {mA, mB, mC, mD}
private def setLt61 : Finset ℕ := {3, 2667, 3937, 57337, 172011, 253921, 677207307, 1073602561}

private lemma sigma_one_eq_sum_divisors (n : ℕ) : sigma 1 n = ∑ d ∈ n.divisors, d := by
  simp [sigma_apply]

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [sigma_one_eq_sum_divisors, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma one_lt_sigma_one {n : ℕ} (hn : 1 < n) : 1 < sigma 1 n := by
  rw [sigma_one_eq_sum_divisors]
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn' : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hne : (1 : ℕ) ≠ n := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_pair hne] at hle
  omega

private lemma sigma_one_prime_imp_prime_pow {N : ℕ} (h : (sigma 1 N).Prime) :
    ∃ q r : ℕ, q.Prime ∧ 1 ≤ r ∧ N = q ^ r := by
  have hN0 : N ≠ 0 := by
    intro h0; subst h0; simp [Nat.not_prime_zero] at h
  have hN1 : N ≠ 1 := by
    intro h1; subst h1; simp [Nat.not_prime_one] at h
  set q := N.minFac
  have hq : q.Prime := Nat.minFac_prime hN1
  have hqdvd : q ∣ N := Nat.minFac_dvd N
  set r := N.factorization q
  have hr : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd hq hN0 hqdvd
  have hqr_dvd : q ^ r ∣ N := Nat.ordProj_dvd N q
  set b := N / q ^ r
  have hNb : N = q ^ r * b := (Nat.mul_div_cancel' hqr_dvd).symm
  have hcop : Nat.Coprime (q ^ r) b := by
    apply Nat.Coprime.pow_left
    rw [hq.coprime_iff_not_dvd]
    intro hqb
    have hpow : q ^ (r + 1) ∣ N := by
      rw [hNb, pow_succ]
      exact mul_dvd_mul_left (q ^ r) hqb
    have hle : r + 1 ≤ r := by
      have := (Nat.Prime.pow_dvd_iff_le_factorization hq hN0).mp hpow
      exact this
    omega
  have hmul : sigma 1 N = sigma 1 (q ^ r) * sigma 1 b := by
    rw [hNb]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hgt : 1 < sigma 1 (q ^ r) := by
    apply one_lt_sigma_one
    calc 1 < q := hq.one_lt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ r := Nat.pow_le_pow_right hq.pos hr
  rw [hmul] at h
  rcases h.eq_one_or_self_of_dvd (sigma 1 (q ^ r)) (dvd_mul_right _ _) with h1 | hself
  · omega
  · have hsb : sigma 1 b = 1 := by
      have hpos : 0 < sigma 1 (q ^ r) := by omega
      nlinarith
    have hb0 : b ≠ 0 := by
      intro hb; rw [hb] at hsb; simp at hsb
    have hb1 : b = 1 := by
      by_contra hne
      have hbgt : 1 < b := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hb0, hne⟩
      have : 1 < sigma 1 b := one_lt_sigma_one hbgt
      omega
    exact ⟨q, r, hq, hr, by rw [hNb, hb1, mul_one]⟩

private lemma sigma_one_prod_factorization {m : ℕ} (hm : m ≠ 0) :
    sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]
  exact isMultiplicative_sigma.map_prod (fun p => p ^ m.factorization p) m.primeFactors
    fun p hp q hq hpq =>
      Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq)

private lemma sum_pow_odd_mod_two {p e : ℕ} (hp : Odd p) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpk : p ^ (k + 1) % 2 = 1 := (Nat.odd_iff.mp (hp.pow))
    rw [hpk]
    omega

private lemma geom_sum_factor_mul {p a b : ℕ} :
    ∑ i ∈ Finset.range (a * b), p ^ i =
      (∑ j ∈ Finset.range a, p ^ j) * (∑ k ∈ Finset.range b, (p ^ a) ^ k) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_add, add_comm]

private lemma odd_prime_pow_sigma_eq_two_pow {p e a : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 1 ≤ e) (h : sigma 1 (p ^ e) = 2 ^ a) : e = 1 ∧ p + 1 = 2 ^ a := by
  rw [sigma_one_prime_pow hp] at h
  have hge : 4 ≤ ∑ i ∈ Finset.range (e + 1), p ^ i := by
    have hsub : Finset.range 2 ⊆ Finset.range (e + 1) := Finset.range_mono (by omega)
    have hle := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
    have h2 : ∑ i ∈ Finset.range 2, p ^ i = 1 + p := by simp [Finset.sum_range_succ]
    rw [h2] at hle
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      have := (Nat.odd_iff.mp hodd)
      omega
    omega
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    omega
  have he_odd : e % 2 = 1 := by
    have hmod := sum_pow_odd_mod_two (e := e) hodd
    rw [h] at hmod
    have h2 : 2 ^ a % 2 = 0 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      simp [pow_succ]
    omega
  by_cases he1 : e = 1
  · subst he1
    simp [Finset.sum_range_succ] at h
    exact ⟨rfl, by omega⟩
  · exfalso
    set n := e + 1
    have hn4 : 4 ≤ n := by omega
    set u := n.factorization 2
    set v := n / 2 ^ u
    have hn0 : n ≠ 0 := by omega
    have hnu : n = 2 ^ u * v := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
    have hv_odd : Odd v := by
      rw [Nat.odd_iff]
      by_contra hv2
      have h2v : 2 ∣ v := by omega
      have hpow : 2 ^ (u + 1) ∣ n := by
        rw [hnu, pow_succ]
        exact mul_dvd_mul_left (2 ^ u) h2v
      have hle : u + 1 ≤ u := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp hpow
      omega
    have hu1 : 1 ≤ u := by
      apply Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0
      omega
    by_cases hv1 : v = 1
    · have hu2 : 2 ≤ u := by
        by_contra hu
        have : u = 1 := by omega
        rw [this, hv1] at hnu
        omega
      have h4n : 4 ∣ n := by
        rw [hnu, hv1, mul_one]
        exact pow_dvd_pow 2 hu2
      obtain ⟨t, ht⟩ := h4n
      have hfac : ∑ i ∈ Finset.range n, p ^ i =
          (∑ j ∈ Finset.range 4, p ^ j) * (∑ k ∈ Finset.range t, (p ^ 4) ^ k) := by
        rw [ht]
        exact geom_sum_factor_mul
      have h4sum : ∑ j ∈ Finset.range 4, p ^ j = (1 + p) * (1 + p ^ 2) := by
        simp [Finset.sum_range_succ]
        ring
      have hdvd : 1 + p ^ 2 ∣ 2 ^ a := by
        rw [← h, hfac, h4sum]
        exact dvd_mul_of_dvd_left (dvd_mul_left (1 + p ^ 2) (1 + p)) _
      rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
      obtain ⟨b, _, hb⟩ := hdvd
      have hmod4 : (1 + p ^ 2) % 4 = 2 := by
        obtain ⟨k, rfl⟩ := hodd
        have : 1 + (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 2 := by ring
        omega
      have hb1 : b = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : b = 0 := by omega
          subst this; omega
        · have h4b : 4 ∣ 2 ^ b := by
            have : 2 ^ 2 ∣ 2 ^ b := pow_dvd_pow 2 (by omega)
            simpa using this
          rw [← hb] at h4b
          omega
      subst hb1
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        have := (Nat.odd_iff.mp hodd)
        omega
      nlinarith
    · have hv3 : 3 ≤ v := by
        have := (Nat.odd_iff.mp hv_odd)
        have hv0 : v ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hnu; omega
        have hvgt : 1 < v := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hv0, hv1⟩
        omega
      have hfac : ∑ i ∈ Finset.range n, p ^ i =
          (∑ j ∈ Finset.range (2 ^ u), p ^ j) * (∑ k ∈ Finset.range v, (p ^ (2 ^ u)) ^ k) := by
        rw [hnu]
        exact geom_sum_factor_mul
      have hdvd : ∑ k ∈ Finset.range v, (p ^ (2 ^ u)) ^ k ∣ 2 ^ a := by
        rw [← h, hfac]
        exact dvd_mul_left _ _
      rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
      obtain ⟨b, _, hb⟩ := hdvd
      have hodd_sum : (∑ k ∈ Finset.range v, (p ^ (2 ^ u)) ^ k) % 2 = 1 := by
        have hv' : v = (v - 1) + 1 := by omega
        rw [hv', sum_pow_odd_mod_two (e := v - 1) (hodd.pow (n := 2 ^ u)), ← hv']
        exact Nat.odd_iff.mp hv_odd
      have hb0 : b = 0 := by
        by_contra hne
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have : 2 ^ (b' + 1) % 2 = 0 := by simp [pow_succ]
        omega
      subst hb0
      have hge2 : 2 ≤ ∑ k ∈ Finset.range v, (p ^ (2 ^ u)) ^ k := by
        have hsub : Finset.range 2 ⊆ Finset.range v := Finset.range_mono (by omega)
        have hle := Finset.sum_le_sum_of_subset (f := fun k => (p ^ (2 ^ u)) ^ k) hsub
        have h2 : ∑ k ∈ Finset.range 2, (p ^ (2 ^ u)) ^ k = 1 + p ^ (2 ^ u) := by
          simp [Finset.sum_range_succ]
        rw [h2] at hle
        have : 1 ≤ p ^ (2 ^ u) := Nat.one_le_pow _ _ hp.pos
        omega
      omega

private lemma odd_sigma_eq_two_pow {m S : ℕ} (hodd : Odd m) (hs : sigma 1 m = 2 ^ S) :
    ∃ A : Finset ℕ, (∀ a ∈ A, 2 ≤ a ∧ (2 ^ a - 1).Prime) ∧
      A.sum id = S ∧ m = ∏ a ∈ A, (2 ^ a - 1) := by
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hs
    have : 1 ≤ 2 ^ S := Nat.one_le_pow _ _ (by omega)
    omega
  have hprod := sigma_one_prod_factorization hm0
  have hpf : ∀ p ∈ m.primeFactors,
      m.factorization p = 1 ∧ ∃ a : ℕ, 2 ≤ a ∧ p + 1 = 2 ^ a := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    have he1 : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_prime hm0 hp_dvd
    have hdvd : sigma 1 (p ^ m.factorization p) ∣ 2 ^ S := by
      rw [← hs, hprod]
      exact Finset.dvd_prod_of_mem _ hp
    rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
    obtain ⟨a, _, ha⟩ := hdvd
    obtain ⟨he, hp1⟩ := odd_prime_pow_sigma_eq_two_pow hp_prime hp_odd he1 ha
    have ha2 : 2 ≤ a := by
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        have := (Nat.odd_iff.mp hp_odd)
        omega
      by_contra ha'
      have : a ≤ 1 := by omega
      have : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
      omega
    exact ⟨he, a, ha2, hp1⟩
  set f : ℕ → ℕ := fun p => Nat.log 2 (p + 1)
  set A : Finset ℕ := m.primeFactors.image f
  have hf_pow : ∀ p ∈ m.primeFactors, 2 ^ f p = p + 1 := by
    intro p hp
    obtain ⟨_, a, _, ha⟩ := hpf p hp
    have hlog : f p = a := by
      show Nat.log 2 (p + 1) = a
      rw [ha, Nat.log_pow (by omega)]
    rw [hlog, ha]
  have hf_inj : Set.InjOn f m.primeFactors := by
    intro p1 hp1 p2 hp2 heq
    have h1 := hf_pow p1 hp1
    have h2 := hf_pow p2 hp2
    rw [heq] at h1
    omega
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨_, a', ha2, ha'⟩ := hpf p hp
    have hlog : f p = a' := by
      show Nat.log 2 (p + 1) = a'
      rw [ha', Nat.log_pow (by omega)]
    rw [hlog]
    refine ⟨ha2, ?_⟩
    have : 2 ^ a' - 1 = p := by omega
    rw [this]
    exact Nat.prime_of_mem_primeFactors hp
  · have hsum : 2 ^ (A.sum id) = 2 ^ S := by
      rw [← hs, hprod, Finset.sum_image hf_inj]
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨he, _⟩ := hpf p hp
      rw [he, sigma_one_prime_pow (Nat.prime_of_mem_primeFactors hp) 1]
      simp [Finset.sum_range_succ]
      have := hf_pow p hp
      omega
    exact Nat.pow_right_injective (by omega : 1 < 2) hsum
  · rw [Finset.prod_image hf_inj]
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm0]
    rw [Finsupp.prod]
    have hsupp : m.factorization.support = m.primeFactors := Nat.support_factorization m
    rw [hsupp]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨he, _⟩ := hpf p hp
    have hfp := hf_pow p hp
    rw [he, pow_one]
    omega

-- Product lower bound: for any finite set A of integers >= 2, 2^(sum A) < 2 * prod (2^a - 1).
private lemma one_sub_sum_le_prod {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 - f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hih := ih hfs
    have h1 : 0 ≤ 1 - f a := by linarith
    have h2 : (1 - f a) * (1 - ∑ x ∈ s, f x) ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) :=
      mul_le_mul_of_nonneg_left hih h1
    have hsum_nonneg : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx => (hfs x hx).1
    have h3 : 0 ≤ f a * ∑ x ∈ s, f x := mul_nonneg hfa.1 hsum_nonneg
    nlinarith

private lemma sum_inv_two_pow_lt_half (M : ℕ) :
    ∑ a ∈ Finset.Icc 2 (M + 2), ((1 : ℚ) / 2) ^ a < 1 / 2 := by
  have h : ∑ a ∈ Finset.Icc 2 (M + 2), ((1 : ℚ) / 2) ^ a =
      1 / 2 - ((1 : ℚ) / 2) ^ (M + 2) := by
    induction M with
    | zero => norm_num
    | succ k ih =>
      have hIcc : Finset.Icc 2 (k + 1 + 2) = insert (k + 3) (Finset.Icc 2 (k + 2)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      ring
  rw [h]
  have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ (M + 2) := by positivity
  linarith

private lemma prod_mersenne_gt {A : Finset ℕ} (hA : ∀ a ∈ A, 2 ≤ a) :
    2 ^ (A.sum id) < 2 * ∏ a ∈ A, (2 ^ a - 1) := by
  set M := A.sup id
  have hsub : A ⊆ Finset.Icc 2 (M + 2) := by
    intro a ha
    rw [Finset.mem_Icc]
    refine ⟨hA a ha, ?_⟩
    have : a ≤ M := Finset.le_sup (f := id) ha
    omega
  have hsum_lt : ∑ a ∈ A, ((1 : ℚ) / 2) ^ a < 1 / 2 := by
    calc ∑ a ∈ A, ((1 : ℚ) / 2) ^ a
        ≤ ∑ a ∈ Finset.Icc 2 (M + 2), ((1 : ℚ) / 2) ^ a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ < 1 / 2 := sum_inv_two_pow_lt_half M
  have hprod_gt : (1 : ℚ) / 2 < ∏ a ∈ A, (1 - ((1 : ℚ) / 2) ^ a) := by
    have h1 := one_sub_sum_le_prod (S := A) (f := fun a => ((1 : ℚ) / 2) ^ a) fun a _ =>
      ⟨by positivity, by
        have : ((1 : ℚ) / 2) ^ a ≤ 1 ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
        simpa using this⟩
    linarith
  have hcast : ((2 ^ (A.sum id) : ℕ) : ℚ) < ((2 * ∏ a ∈ A, (2 ^ a - 1) : ℕ) : ℚ) := by
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (A.sum id) := by positivity
    have hmul : (2 : ℚ) ^ (A.sum id) * (1 / 2) <
        (2 : ℚ) ^ (A.sum id) * ∏ a ∈ A, (1 - ((1 : ℚ) / 2) ^ a) :=
      mul_lt_mul_of_pos_left hprod_gt hpow_pos
    have hrew : (2 : ℚ) ^ (A.sum id) * ∏ a ∈ A, (1 - ((1 : ℚ) / 2) ^ a) =
        ∏ a ∈ A, (((2 ^ a - 1 : ℕ) : ℚ)) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha => ?_
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have h2ne : (2 : ℚ) ^ a ≠ 0 := by positivity
      simp only [id]
      rw [div_pow, one_pow]
      field_simp [h2ne]
    rw [hrew] at hmul
    push_cast
    linarith
  exact_mod_cast hcast

-- Odd square bound: if Odd m and Odd (sigma 1 m), then m is a square, and if m < mA then sigma 1 m < 2^61.
private lemma odd_sigma_odd_imp_even_exp {m : ℕ} (hodd : Odd m) (hsodd : Odd (sigma 1 m)) :
    ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hodd
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hdvd : sigma 1 (p ^ m.factorization p) ∣ sigma 1 m := by
    rw [sigma_one_prod_factorization hm0]
    exact Finset.dvd_prod_of_mem _ hp
  have hsp_odd : Odd (sigma 1 (p ^ m.factorization p)) := hsodd.of_dvd_nat hdvd
  rw [sigma_one_prime_pow hp_prime] at hsp_odd
  have hmod := sum_pow_odd_mod_two (e := m.factorization p) hp_odd
  rw [(Nat.odd_iff.mp hsp_odd)] at hmod
  rw [Nat.even_iff]
  omega

private lemma odd_primes_lower_bound (L : List ℕ) (hsort : L.Pairwise (· < ·))
    (hprime : ∀ p ∈ L, p.Prime ∧ Odd p) :
    ∀ i (hi : i < L.length),
      (match i with
        | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 11 | 4 => 13
        | 5 => 17 | 6 => 19 | 7 => 23 | 8 => 29 | _ => 0) ≤ L[i] := by
  have hstep : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b → L[a] < L[b] :=
    fun a b ha hb hab => List.pairwise_iff_getElem.mp hsort a b ha hb hab
  have h0 : ∀ (h : 0 < L.length), 3 ≤ L[0] := fun h => by
    have ⟨hp, ho⟩ := hprime _ (List.getElem_mem h)
    have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have h1 : ∀ (h : 1 < L.length), 5 ≤ L[1] := fun h => by
    have := h0 (by omega); have := hstep 0 1 (by omega) h (by omega)
    have ⟨_, ho⟩ := hprime _ (List.getElem_mem h); have := Nat.odd_iff.mp ho; omega
  have h2 : ∀ (h : 2 < L.length), 7 ≤ L[2] := fun h => by
    have := h1 (by omega); have := hstep 1 2 (by omega) h (by omega)
    have ⟨_, ho⟩ := hprime _ (List.getElem_mem h); have := Nat.odd_iff.mp ho; omega
  have h3 : ∀ (h : 3 < L.length), 11 ≤ L[3] := fun h => by
    have := h2 (by omega); have := hstep 2 3 (by omega) h (by omega)
    have ⟨hp, ho⟩ := hprime _ (List.getElem_mem h)
    have hne9 : L[3] ≠ 9 := by intro h9; rw [h9] at hp; exact absurd hp (by decide)
    have := Nat.odd_iff.mp ho; omega
  have h4 : ∀ (h : 4 < L.length), 13 ≤ L[4] := fun h => by
    have := h3 (by omega); have := hstep 3 4 (by omega) h (by omega)
    have ⟨_, ho⟩ := hprime _ (List.getElem_mem h); have := Nat.odd_iff.mp ho; omega
  have h5 : ∀ (h : 5 < L.length), 17 ≤ L[5] := fun h => by
    have := h4 (by omega); have := hstep 4 5 (by omega) h (by omega)
    have ⟨hp, ho⟩ := hprime _ (List.getElem_mem h)
    have hne15 : L[5] ≠ 15 := by intro h15; rw [h15] at hp; exact absurd hp (by decide)
    have := Nat.odd_iff.mp ho; omega
  have h6 : ∀ (h : 6 < L.length), 19 ≤ L[6] := fun h => by
    have := h5 (by omega); have := hstep 5 6 (by omega) h (by omega)
    have ⟨_, ho⟩ := hprime _ (List.getElem_mem h); have := Nat.odd_iff.mp ho; omega
  have h7 : ∀ (h : 7 < L.length), 23 ≤ L[7] := fun h => by
    have := h6 (by omega); have := hstep 6 7 (by omega) h (by omega)
    have ⟨hp, ho⟩ := hprime _ (List.getElem_mem h)
    have hne21 : L[7] ≠ 21 := by intro h21; rw [h21] at hp; exact absurd hp (by decide)
    have := Nat.odd_iff.mp ho; omega
  have h8 : ∀ (h : 8 < L.length), 29 ≤ L[8] := fun h => by
    have := h7 (by omega); have := hstep 7 8 (by omega) h (by omega)
    have ⟨hp, ho⟩ := hprime _ (List.getElem_mem h)
    have hne25 : L[8] ≠ 25 := by intro h25; rw [h25] at hp; exact absurd hp (by decide)
    have hne27 : L[8] ≠ 27 := by intro h27; rw [h27] at hp; exact absurd hp (by decide)
    have := Nat.odd_iff.mp ho; omega
  intro i hi
  match i with
  | 0 => exact h0 hi
  | 1 => exact h1 hi
  | 2 => exact h2 hi
  | 3 => exact h3 hi
  | 4 => exact h4 hi
  | 5 => exact h5 hi
  | 6 => exact h6 hi
  | 7 => exact h7 hi
  | 8 => exact h8 hi
  | _ + 9 => exact Nat.zero_le _

private lemma sigma_odd_square_lt {m : ℕ} (hodd : Odd m) (hsodd : Odd (sigma 1 m)) (hm : m < mA) :
    sigma 1 m < 2 ^ 61 := by
  have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hodd
  have heven := odd_sigma_odd_imp_even_exp hodd hsodd
  -- m = s^2 for some s
  set s := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hms : m = s ^ 2 := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm0]
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    obtain ⟨k, hk⟩ := heven p hp
    omega
  have hs_lt : s < 856131000 := by
    by_contra hge
    push_neg at hge
    have : 856131000 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hge 2
    rw [← hms] at this
    dsimp [mA] at hm
    omega
  set L := m.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hL_strict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq => absurd ((List.Nodup.getElem_inj_iff hL_nodup).mp heq) (by omega)
    omega
  have hL_prime : ∀ p ∈ L, p.Prime ∧ Odd p := by
    intro p hp
    have hpm : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpm, hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)⟩
  have hlb := odd_primes_lower_bound L hL_strict hL_prime
  have hrad_le : L.prod ≤ s := by
    have h1 : L.prod = ∏ p ∈ m.primeFactors, p := by
      rw [← Multiset.prod_coe, Finset.sort_eq]
      simp [Finset.prod_val]
    rw [h1]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hpos : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm0
        (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk⟩ := heven p hp
    have hk1 : 1 ≤ m.factorization p / 2 := by omega
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m.factorization p / 2) :=
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos hk1
  have hlen_le : L.length ≤ 8 := by
    by_contra hgt
    have h9 : 9 ≤ L.length := by omega
    have htake : (L.take 9).prod ≤ L.prod := by
      have hsp := (List.take_append_drop 9 L).symm
      conv_rhs => rw [hsp, List.prod_append]
      exact Nat.le_mul_of_pos_right _ (List.prod_pos fun x hx =>
        (hL_prime x (List.mem_of_mem_drop hx)).1.pos)
    have hprod9 : 3234846615 ≤ (L.take 9).prod := by
      have hlen9 : (L.take 9).length = 9 := by simp; omega
      have hget : ∀ i (hi : i < 9), (L.take 9)[i]'(by omega) = L[i]'(by omega) := fun i hi =>
        List.getElem_take
      have h0 := hlb 0 (by omega); have h1 := hlb 1 (by omega); have h2 := hlb 2 (by omega)
      have h3 := hlb 3 (by omega); have h4 := hlb 4 (by omega); have h5 := hlb 5 (by omega)
      have h6 := hlb 6 (by omega); have h7 := hlb 7 (by omega); have h8 := hlb 8 (by omega)
      match ht : L.take 9, hlen9 with
      | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
        have e0 : a0 = L[0]'(by omega) := by simpa [ht] using hget 0 (by omega)
        have e1 : a1 = L[1]'(by omega) := by simpa [ht] using hget 1 (by omega)
        have e2 : a2 = L[2]'(by omega) := by simpa [ht] using hget 2 (by omega)
        have e3 : a3 = L[3]'(by omega) := by simpa [ht] using hget 3 (by omega)
        have e4 : a4 = L[4]'(by omega) := by simpa [ht] using hget 4 (by omega)
        have e5 : a5 = L[5]'(by omega) := by simpa [ht] using hget 5 (by omega)
        have e6 : a6 = L[6]'(by omega) := by simpa [ht] using hget 6 (by omega)
        have e7 : a7 = L[7]'(by omega) := by simpa [ht] using hget 7 (by omega)
        have e8 : a8 = L[8]'(by omega) := by simpa [ht] using hget 8 (by omega)
        simp only [List.prod_cons, List.prod_nil, mul_one]
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
        have q01 := Nat.mul_le_mul h0 h1
        have q23 := Nat.mul_le_mul h2 h3
        have q45 := Nat.mul_le_mul h4 h5
        have q67 := Nat.mul_le_mul h6 h7
        have q03 := Nat.mul_le_mul q01 q23
        have q47 := Nat.mul_le_mul q45 q67
        have q07 := Nat.mul_le_mul q03 q47
        have q08 := Nat.mul_le_mul q07 h8
        calc 3234846615 = (((3 * 5) * (7 * 11)) * ((13 * 17) * (19 * 23))) * 29 := by norm_num
          _ ≤ (((L[0]'(by omega) * L[1]'(by omega)) * (L[2]'(by omega) * L[3]'(by omega))) *
                ((L[4]'(by omega) * L[5]'(by omega)) * (L[6]'(by omega) * L[7]'(by omega)))) *
                L[8]'(by omega) := q08
          _ = L[0]'(by omega) * (L[1]'(by omega) * (L[2]'(by omega) * (L[3]'(by omega) *
                (L[4]'(by omega) * (L[5]'(by omega) * (L[6]'(by omega) * (L[7]'(by omega) *
                L[8]'(by omega)))))))) := by ring
    omega
  -- Now bound sigma 1 m / m <= prod_{p in L} (p / (p - 1)) < 31 / 10
  have hrat : (sigma 1 m : ℚ) ≤ (m : ℚ) * (L.map (fun (p : ℕ) => (p : ℚ) / ((p : ℚ) - 1))).prod := by
    have hsm : (sigma 1 m : ℚ) = ∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) : ℚ) := by
      rw [sigma_one_prod_factorization hm0]; push_cast; rfl
    have hm_prod : (m : ℚ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℚ) := by
      conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm0]
      rw [Finsupp.prod, Nat.support_factorization]; push_cast; rfl
    have hL_prod : (L.map (fun (p : ℕ) => (p : ℚ) / ((p : ℚ) - 1))).prod =
        ∏ p ∈ m.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
    rw [hsm, hm_prod, hL_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_prime_pow hp_prime]
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp_prime.two_le
      linarith
    rw [mul_div_assoc', le_div_iff₀ hp1]
    have hgeom : (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) =
        (p : ℚ) ^ (m.factorization p + 1) - 1 := by
      induction (m.factorization p) with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    push_cast
    rw [hgeom]
    rw [pow_succ]
    linarith
  have hprod_lt3 : (L.map (fun (p : ℕ) => (p : ℚ) / ((p : ℚ) - 1))).prod < 31 / 10 := by
    have hdec : ∀ a b : ℕ, 2 ≤ a → a ≤ b → (b : ℚ) / (b - 1 : ℚ) ≤ (a : ℚ) / (a - 1 : ℚ) := by
      intro a b ha hab
      have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
        have : (2 : ℚ) ≤ a := by exact_mod_cast ha
        linarith
      have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (2 : ℚ) ≤ b := by exact_mod_cast (le_trans ha hab)
        linarith
      rw [div_le_div_iff₀ hb1 ha1]
      have : (a : ℚ) ≤ b := by exact_mod_cast hab
      nlinarith
    have hstep_le : ∀ i (hi : i < L.length),
        (L[i] : ℚ) / (L[i] - 1 : ℚ) ≤
          let c := match i with
            | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 11 | 4 => 13
            | 5 => 17 | 6 => 19 | 7 => 23 | _ => 29
          (c : ℚ) / (c - 1 : ℚ) := by
      intro i hi
      have hli := hlb i hi
      match i with
      | 0 => exact hdec 3 _ (by omega) hli
      | 1 => exact hdec 5 _ (by omega) hli
      | 2 => exact hdec 7 _ (by omega) hli
      | 3 => exact hdec 11 _ (by omega) hli
      | 4 => exact hdec 13 _ (by omega) hli
      | 5 => exact hdec 17 _ (by omega) hli
      | 6 => exact hdec 19 _ (by omega) hli
      | 7 => exact hdec 23 _ (by omega) hli
      | _ + 8 => omega
    have hge1 : ∀ p ∈ L, (1 : ℚ) ≤ (p : ℚ) / (p - 1 : ℚ) := by
      intro p hp
      have h2 := (hL_prime p hp).1.two_le
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (2 : ℚ) ≤ p := by exact_mod_cast h2
        linarith
      rw [le_div_iff₀ hp1]
      linarith
    match hLm : L with
    | [] => norm_num
    | [a0] =>
      have h0 := hstep_le 0 (by simp [hLm]); simp [hLm] at h0; norm_num at h0; simp; linarith
    | [a0, a1] =>
      have h0 := hstep_le 0 (by simp [hLm]); have h1 := hstep_le 1 (by simp [hLm])
      simp [hLm] at h0 h1; norm_num at h0 h1
      have g0 := hge1 a0 (by simp [hLm]); have g1 := hge1 a1 (by simp [hLm])
      simp; nlinarith
    | [a0, a1, a2] =>
      have h0 := hstep_le 0 (by simp [hLm]); have h1 := hstep_le 1 (by simp [hLm])
      have h2 := hstep_le 2 (by simp [hLm])
      simp [hLm] at h0 h1 h2; norm_num at h0 h1 h2
      have g0 := hge1 a0 (by simp [hLm]); have g1 := hge1 a1 (by simp [hLm])
      have g2 := hge1 a2 (by simp [hLm])
      have p01 := mul_le_mul h0 h1 (by linarith) (by linarith)
      have p02 := mul_le_mul p01 h2 (by linarith) (by norm_num)
      simp
      exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) p02) (by norm_num)
    | [a0, a1, a2, a3] =>
      have h0 := hstep_le 0 (by simp [hLm]); have h1 := hstep_le 1 (by simp [hLm])
      have h2 := hstep_le 2 (by simp [hLm]); have h3 := hstep_le 3 (by simp [hLm])
      simp [hLm] at h0 h1 h2 h3; norm_num at h0 h1 h2 h3
      have g0 := hge1 a0 (by simp [hLm]); have g1 := hge1 a1 (by simp [hLm])
      have g2 := hge1 a2 (by simp [hLm]); have g3 := hge1 a3 (by simp [hLm])
      have p01 := mul_le_mul h0 h1 (by linarith) (by linarith)
      have p23 := mul_le_mul h2 h3 (by linarith) (by linarith)
      have p03 := mul_le_mul p01 p23 (by positivity) (by norm_num)
      simp
      exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) p03) (by norm_num)
    | [a0, a1, a2, a3, a4] =>
      have h0 := hstep_le 0 (by simp [hLm]); have h1 := hstep_le 1 (by simp [hLm])
      have h2 := hstep_le 2 (by simp [hLm]); have h3 := hstep_le 3 (by simp [hLm])
      have h4 := hstep_le 4 (by simp [hLm])
      simp [hLm] at h0 h1 h2 h3 h4; norm_num at h0 h1 h2 h3 h4
      have g0 := hge1 a0 (by simp [hLm]); have g1 := hge1 a1 (by simp [hLm])
      have g2 := hge1 a2 (by simp [hLm]); have g3 := hge1 a3 (by simp [hLm])
      have g4 := hge1 a4 (by simp [hLm])
      have p01 := mul_le_mul h0 h1 (by linarith) (by linarith)
      have p23 := mul_le_mul h2 h3 (by linarith) (by linarith)
      have p03 := mul_le_mul p01 p23 (by positivity) (by norm_num)
      have p04 := mul_le_mul p03 h4 (by linarith) (by norm_num)
      simp
      exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) p04) (by norm_num)
    | [a0, a1, a2, a3, a4, a5] =>
      have h0 := hstep_le 0 (by simp [hLm]); have h1 := hstep_le 1 (by simp [hLm])
      have h2 := hstep_le 2 (by simp [hLm]); have h3 := hstep_le 3 (by simp [hLm])
      have h4 := hstep_le 4 (by simp [hLm]); have h5 := hstep_le 5 (by simp [hLm])
      simp [hLm] at h0 h1 h2 h3 h4 h5; norm_num at h0 h1 h2 h3 h4 h5
      have g0 := hge1 a0 (by simp [hLm]); have g1 := hge1 a1 (by simp [hLm])
      have g2 := hge1 a2 (by simp [hLm]); have g3 := hge1 a3 (by simp [hLm])
      have g4 := hge1 a4 (by simp [hLm]); have g5 := hge1 a5 (by simp [hLm])
      have p01 := mul_le_mul h0 h1 (by linarith) (by linarith)
      have p23 := mul_le_mul h2 h3 (by linarith) (by linarith)
      have p45 := mul_le_mul h4 h5 (by linarith) (by linarith)
      have p03 := mul_le_mul p01 p23 (by positivity) (by norm_num)
      have p05 := mul_le_mul p03 p45 (by positivity) (by norm_num)
      simp
      exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) p05) (by norm_num)
    | [a0, a1, a2, a3, a4, a5, a6] =>
      have h0 := hstep_le 0 (by simp [hLm]); have h1 := hstep_le 1 (by simp [hLm])
      have h2 := hstep_le 2 (by simp [hLm]); have h3 := hstep_le 3 (by simp [hLm])
      have h4 := hstep_le 4 (by simp [hLm]); have h5 := hstep_le 5 (by simp [hLm])
      have h6 := hstep_le 6 (by simp [hLm])
      simp [hLm] at h0 h1 h2 h3 h4 h5 h6; norm_num at h0 h1 h2 h3 h4 h5 h6
      have g0 := hge1 a0 (by simp [hLm]); have g1 := hge1 a1 (by simp [hLm])
      have g2 := hge1 a2 (by simp [hLm]); have g3 := hge1 a3 (by simp [hLm])
      have g4 := hge1 a4 (by simp [hLm]); have g5 := hge1 a5 (by simp [hLm])
      have g6 := hge1 a6 (by simp [hLm])
      have p01 := mul_le_mul h0 h1 (by linarith) (by linarith)
      have p23 := mul_le_mul h2 h3 (by linarith) (by linarith)
      have p45 := mul_le_mul h4 h5 (by linarith) (by linarith)
      have p03 := mul_le_mul p01 p23 (by positivity) (by norm_num)
      have p05 := mul_le_mul p03 p45 (by positivity) (by norm_num)
      have p06 := mul_le_mul p05 h6 (by linarith) (by norm_num)
      simp
      exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) p06) (by norm_num)
    | [a0, a1, a2, a3, a4, a5, a6, a7] =>
      have h0 := hstep_le 0 (by simp [hLm]); have h1 := hstep_le 1 (by simp [hLm])
      have h2 := hstep_le 2 (by simp [hLm]); have h3 := hstep_le 3 (by simp [hLm])
      have h4 := hstep_le 4 (by simp [hLm]); have h5 := hstep_le 5 (by simp [hLm])
      have h6 := hstep_le 6 (by simp [hLm]); have h7 := hstep_le 7 (by simp [hLm])
      simp [hLm] at h0 h1 h2 h3 h4 h5 h6 h7; norm_num at h0 h1 h2 h3 h4 h5 h6 h7
      have g0 := hge1 a0 (by simp [hLm]); have g1 := hge1 a1 (by simp [hLm])
      have g2 := hge1 a2 (by simp [hLm]); have g3 := hge1 a3 (by simp [hLm])
      have g4 := hge1 a4 (by simp [hLm]); have g5 := hge1 a5 (by simp [hLm])
      have g6 := hge1 a6 (by simp [hLm]); have g7 := hge1 a7 (by simp [hLm])
      have p01 := mul_le_mul h0 h1 (by linarith) (by linarith)
      have p23 := mul_le_mul h2 h3 (by linarith) (by linarith)
      have p45 := mul_le_mul h4 h5 (by linarith) (by linarith)
      have p67 := mul_le_mul h6 h7 (by linarith) (by linarith)
      have p03 := mul_le_mul p01 p23 (by positivity) (by norm_num)
      have p47 := mul_le_mul p45 p67 (by positivity) (by norm_num)
      have p07 := mul_le_mul p03 p47 (by positivity) (by norm_num)
      simp
      exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) p07) (by norm_num)
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [hLm] at hlen_le; omega
  have hq : (10 * sigma 1 m : ℚ) < (31 * mA : ℚ) := by
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hm_lt : (m : ℚ) < (mA : ℚ) := by exact_mod_cast hm
    nlinarith
  have hnat : 10 * sigma 1 m < 31 * mA := by exact_mod_cast hq
  dsimp [mA] at hnat
  omega

-- Mersenne prime exponents <= 61.
private lemma mersenne_prime_exp_le_61 {e : ℕ} (he : e ≤ 61) (hp : (2 ^ e - 1).Prime) :
    e ∈ mersExps61 := by
  have he2 : 2 ≤ e := by
    by_contra h
    interval_cases e <;> norm_num at hp
  have hep : e.Prime := by
    by_contra hnp
    have ⟨a, ha2, hae, hadvd⟩ : ∃ a, 2 ≤ a ∧ a < e ∧ a ∣ e := by
      refine ⟨e.minFac, (Nat.minFac_prime (by omega)).two_le, ?_, Nat.minFac_dvd e⟩
      exact lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => hnp (heq ▸ Nat.minFac_prime (by omega))
    obtain ⟨b, hb⟩ := hadvd
    have h2a_dvd : 2 ^ a - 1 ∣ 2 ^ e - 1 := by
      rw [hb, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one (2 ^ a) b
    have hgt1 : 1 < 2 ^ a - 1 := by
      have : 4 ≤ 2 ^ a := by calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2
      omega
    have hlt : 2 ^ a - 1 < 2 ^ e - 1 := by
      have : 2 ^ a < 2 ^ e := Nat.pow_lt_pow_right (by omega) hae
      have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
      omega
    rcases hp.eq_one_or_self_of_dvd _ h2a_dvd with h1 | hself <;> omega
  have hcomp : ∀ n d, 1 < d → d < 2 ^ n - 1 → d ∣ 2 ^ n - 1 → ¬ (2 ^ n - 1).Prime := by
    intro n d hd1 hdl hdvd hpr
    rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  interval_cases e
  all_goals
    first
    | exact by decide
    | exact absurd hep (by decide)
    | exact absurd hp (hcomp 11 23 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 23 47 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 29 233 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 37 223 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 41 13367 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 43 431 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 47 2351 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 53 6361 (by norm_num) (by norm_num) (by norm_num))
    | exact absurd hp (hcomp 59 179951 (by norm_num) (by norm_num) (by norm_num))

-- Goormaghtigh check: no odd prime q and even r >= 2 has sigma(q^r) = 2^e - 1 for e in mersExps61
-- except (e, r, q) = (5, 2, 5).
private def gsum (q r : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), q ^ i

private lemma gsum_strictMono_left {r : ℕ} (hr : 1 ≤ r) {a b : ℕ} (hab : a < b) :
    gsum a r < gsum b r := by
  unfold gsum
  refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hab.le i) ⟨1, ?_, ?_⟩
  · simp; omega
  · simpa using hab

private def goormTable : List (ℕ × ℕ × ℕ) :=
  [(7, 2, 10), (7, 4, 3), (13, 4, 9), (13, 6, 4),
   (17, 2, 361), (17, 4, 18), (17, 6, 6), (17, 8, 4), (17, 10, 3),
   (19, 2, 723), (19, 4, 26), (19, 6, 8), (19, 8, 5), (19, 10, 3),
   (31, 2, 46340), (31, 4, 215), (31, 6, 35), (31, 8, 14), (31, 10, 8),
   (31, 12, 5), (31, 14, 4), (31, 16, 3), (31, 18, 3),
   (61, 2, 1518500249), (61, 4, 38967), (61, 6, 1149), (61, 8, 197), (61, 10, 68),
   (61, 12, 33), (61, 14, 20), (61, 16, 13), (61, 18, 10), (61, 20, 8),
   (61, 22, 6), (61, 24, 5), (61, 26, 5), (61, 28, 4), (61, 30, 4),
   (61, 32, 3), (61, 34, 3), (61, 36, 3), (61, 38, 3)]

private def checkEntry (t : ℕ × ℕ × ℕ) : Bool :=
  decide (gsum t.2.2 t.2.1 < 2 ^ t.1 - 1 ∧ 2 ^ t.1 - 1 < gsum (t.2.2 + 1) t.2.1)

private lemma goormTable_ok : goormTable.all checkEntry = true := by decide

private lemma gsum_ne_of_mem_table {e r q0 q : ℕ} (hmem : (e, r, q0) ∈ goormTable)
    (hr : 1 ≤ r) : gsum q r ≠ 2 ^ e - 1 := by
  have hok := List.all_eq_true.mp goormTable_ok (e, r, q0) hmem
  simp only [checkEntry, decide_eq_true_eq] at hok
  rcases le_or_gt q q0 with hle | hgt
  · have : gsum q r ≤ gsum q0 r := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_refl _
      · exact (gsum_strictMono_left hr hlt).le
    omega
  · have : gsum (q0 + 1) r ≤ gsum q r := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h | hlt
      · rw [← Nat.succ_eq_add_one, h]
      · exact (gsum_strictMono_left hr hlt).le
    omega

private lemma no_odd_goorm {e q r : ℕ} (he : e ∈ mersExps61) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hr2 : 2 ≤ r) (hreven : Even r) (heq : gsum q r = 2 ^ e - 1) :
    e = 5 ∧ r = 2 ∧ q = 5 := by
  have hr_ge3 : gsum 3 r ≤ 2 ^ e - 1 := by
    rw [← heq]
    rcases eq_or_lt_of_le hq3 with rfl | hlt
    · exact le_refl _
    · exact (gsum_strictMono_left (by omega) hlt).le
  have hr_ub : ∀ R, 2 ^ e - 1 < gsum 3 R → r < R := by
    intro R hR
    by_contra hge
    push Not at hge
    have : gsum 3 R ≤ gsum 3 r := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega
  simp only [mersExps61, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; have := hr_ub 2 (by decide); omega
  · exfalso; have := hr_ub 2 (by decide); omega
  · have hr4 := hr_ub 4 (by decide)
    have hr_eq : r = 2 := by obtain ⟨k, hk⟩ := hreven; omega
    subst hr_eq
    have hq5 : q = 5 := by
      have : gsum q 2 = 1 + q + q ^ 2 := by simp [gsum, Finset.sum_range_succ]
      rw [this] at heq
      norm_num at heq
      nlinarith
    exact ⟨rfl, rfl, hq5⟩
  · have hr6 := hr_ub 6 (by decide)
    have : r = 2 ∨ r = 4 := by obtain ⟨k, hk⟩ := hreven; omega
    exfalso; rcases this with rfl | rfl
    · exact gsum_ne_of_mem_table (e := 7) (r := 2) (q0 := 10) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 7) (r := 4) (q0 := 3) (by decide) (by omega) heq
  · have hr8 := hr_ub 8 (by decide)
    have : r = 2 ∨ r = 4 ∨ r = 6 := by obtain ⟨k, hk⟩ := hreven; omega
    exfalso; rcases this with rfl | rfl | rfl
    · have hq90 : q = 90 := by
        have : gsum q 2 = 1 + q + q ^ 2 := by simp [gsum, Finset.sum_range_succ]
        rw [this] at heq
        norm_num at heq
        nlinarith
      subst hq90
      exact absurd hq (by decide)
    · exact gsum_ne_of_mem_table (e := 13) (r := 4) (q0 := 9) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 13) (r := 6) (q0 := 4) (by decide) (by omega) heq
  · have hr12 := hr_ub 12 (by decide)
    have : r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by obtain ⟨k, hk⟩ := hreven; omega
    exfalso; rcases this with rfl | rfl | rfl | rfl | rfl
    · exact gsum_ne_of_mem_table (e := 17) (r := 2) (q0 := 361) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 17) (r := 4) (q0 := 18) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 17) (r := 6) (q0 := 6) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 17) (r := 8) (q0 := 4) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 17) (r := 10) (q0 := 3) (by decide) (by omega) heq
  · have hr12 := hr_ub 12 (by decide)
    have : r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by obtain ⟨k, hk⟩ := hreven; omega
    exfalso; rcases this with rfl | rfl | rfl | rfl | rfl
    · exact gsum_ne_of_mem_table (e := 19) (r := 2) (q0 := 723) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 19) (r := 4) (q0 := 26) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 19) (r := 6) (q0 := 8) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 19) (r := 8) (q0 := 5) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 19) (r := 10) (q0 := 3) (by decide) (by omega) heq
  · have hr20 := hr_ub 20 (by decide)
    have : r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 ∨ r = 12 ∨ r = 14 ∨ r = 16 ∨ r = 18 := by
      obtain ⟨k, hk⟩ := hreven; omega
    exfalso; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact gsum_ne_of_mem_table (e := 31) (r := 2) (q0 := 46340) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 4) (q0 := 215) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 6) (q0 := 35) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 8) (q0 := 14) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 10) (q0 := 8) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 12) (q0 := 5) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 14) (q0 := 4) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 16) (q0 := 3) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 31) (r := 18) (q0 := 3) (by decide) (by omega) heq
  · have hr40 := hr_ub 40 (by decide)
    have : r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 ∨ r = 12 ∨ r = 14 ∨ r = 16 ∨ r = 18 ∨
        r = 20 ∨ r = 22 ∨ r = 24 ∨ r = 26 ∨ r = 28 ∨ r = 30 ∨ r = 32 ∨ r = 34 ∨ r = 36 ∨ r = 38 := by
      obtain ⟨k, hk⟩ := hreven; omega
    exfalso
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact gsum_ne_of_mem_table (e := 61) (r := 2) (q0 := 1518500249) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 4) (q0 := 38967) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 6) (q0 := 1149) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 8) (q0 := 197) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 10) (q0 := 68) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 12) (q0 := 33) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 14) (q0 := 20) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 16) (q0 := 13) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 18) (q0 := 10) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 20) (q0 := 8) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 22) (q0 := 6) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 24) (q0 := 5) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 26) (q0 := 5) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 28) (q0 := 4) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 30) (q0 := 4) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 32) (q0 := 3) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 34) (q0 := 3) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 36) (q0 := 3) (by decide) (by omega) heq
    · exact gsum_ne_of_mem_table (e := 61) (r := 38) (q0 := 3) (by decide) (by omega) heq

private lemma no_odd_sigma_eq_25 {m : ℕ} (hodd : Odd m) : sigma 1 m ≠ 25 := by
  intro h
  have hle : m ≤ 25 := by
    rw [← h, sigma_one_eq_sum_divisors]
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hodd
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩)
  have hfin : ∀ n ≤ 25, n % 2 = 1 → ∑ d ∈ n.divisors, d ≠ 25 := by decide
  rw [sigma_one_eq_sum_divisors] at h
  exact hfin m hle (Nat.odd_iff.mp hodd) h

private lemma sigma_eq_pow_two_of_le_61 {m e : ℕ} (hodd : Odd m) (he : e ≤ 61)
    (hpr : (2 ^ e - 1).Prime) (hss : sigma 1 (sigma 1 m) = 2 ^ e - 1) :
    sigma 1 m = 2 ^ (e - 1) := by
  have he_mem := mersenne_prime_exp_le_61 he hpr
  obtain ⟨q, r, hq, hr1, hsm⟩ := sigma_one_prime_imp_prime_pow (hss ▸ hpr)
  rw [hsm, sigma_one_prime_pow hq] at hss
  by_cases hq2 : q = 2
  · subst hq2
    have hsum : ∑ i ∈ Finset.range (r + 1), 2 ^ i = 2 ^ (r + 1) - 1 := by
      have := Nat.geomSum_eq (by omega : 2 ≤ 2) (r + 1)
      simpa using this
    rw [hsum] at hss
    have hre : r + 1 = e := by
      have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ (r + 1) = 2 ^ e := by omega
      exact Nat.pow_right_injective (by omega : 1 < 2) hpow
    rw [hsm, ← hre]
    simp
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hqodd : Odd q := hq.odd_of_ne_two hq2
    have he2 : 2 ≤ e := by
      by_contra h; interval_cases e <;> norm_num at hpr
    have hodd_rhs : (2 ^ e - 1) % 2 = 1 := by
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      have : 1 ≤ 2 ^ (e' + 1) := Nat.one_le_pow _ _ (by omega)
      have : 2 ^ (e' + 1) % 2 = 0 := by simp [pow_succ]
      omega
    have hreven : Even r := by
      have hmod := sum_pow_odd_mod_two (e := r) hqodd
      rw [hss, hodd_rhs] at hmod
      rw [Nat.even_iff]
      omega
    have hr2 : 2 ≤ r := by obtain ⟨k, hk⟩ := hreven; omega
    obtain ⟨_, rfl, rfl⟩ := no_odd_goorm he_mem hq hq3 hr2 hreven hss
    exact absurd hsm (no_odd_sigma_eq_25 hodd)

-- Subset sum classifications via depth-8 Bool decide.
private def mSum8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 then 2 else 0) + (if b1 then 3 else 0) + (if b2 then 5 else 0) +
  (if b3 then 7 else 0) + (if b4 then 13 else 0) + (if b5 then 17 else 0) +
  (if b6 then 19 else 0) + (if b7 then 31 else 0)

private def mProd8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  (if b0 then 2 ^ 2 - 1 else 1) * (if b1 then 2 ^ 3 - 1 else 1) *
  (if b2 then 2 ^ 5 - 1 else 1) * (if b3 then 2 ^ 7 - 1 else 1) *
  (if b4 then 2 ^ 13 - 1 else 1) * (if b5 then 2 ^ 17 - 1 else 1) *
  (if b6 then 2 ^ 19 - 1 else 1) * (if b7 then 2 ^ 31 - 1 else 1)

private lemma mSum8_60 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      mSum8 b0 b1 b2 b3 b4 b5 b6 b7 = 60 → mProd8 b0 b1 b2 b3 b4 b5 b6 b7 ∈ set61 := by
  decide

private lemma mSum8_lt60 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      (mSum8 b0 b1 b2 b3 b4 b5 b6 b7 + 1) ∈ mersExps60 →
      mProd8 b0 b1 b2 b3 b4 b5 b6 b7 ∈ setLt61 := by
  decide

private lemma sum_eq_mSum8 {A : Finset ℕ} (hA : A ⊆ mersExps60) :
    A.sum id = mSum8 (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (5 ∈ A)) (decide (7 ∈ A))
      (decide (13 ∈ A)) (decide (17 ∈ A)) (decide (19 ∈ A)) (decide (31 ∈ A)) := by
  have hfilt : mersExps60.filter (· ∈ A) = A := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]
  conv_lhs => rw [← hfilt]
  rw [Finset.sum_filter]
  have h1 : ∑ x ∈ mersExps60, (if x ∈ A then id x else 0) =
      (if 2 ∈ A then 2 else 0) + ((if 3 ∈ A then 3 else 0) + ((if 5 ∈ A then 5 else 0) +
      ((if 7 ∈ A then 7 else 0) + ((if 13 ∈ A then 13 else 0) + ((if 17 ∈ A then 17 else 0) +
      ((if 19 ∈ A then 19 else 0) + (if 31 ∈ A then 31 else 0))))))) := by
    unfold mersExps60
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  rw [h1]
  unfold mSum8
  simp only [decide_eq_true_eq]
  ring

private lemma prod_eq_mProd8 {A : Finset ℕ} (hA : A ⊆ mersExps60) :
    (∏ a ∈ A, (2 ^ a - 1)) = mProd8 (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (5 ∈ A))
      (decide (7 ∈ A)) (decide (13 ∈ A)) (decide (17 ∈ A)) (decide (19 ∈ A)) (decide (31 ∈ A)) := by
  have hfilt : mersExps60.filter (· ∈ A) = A := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]
  conv_lhs => rw [← hfilt]
  rw [Finset.prod_filter]
  have h1 : ∏ x ∈ mersExps60, (if x ∈ A then 2 ^ x - 1 else 1) =
      (if 2 ∈ A then 2 ^ 2 - 1 else 1) * ((if 3 ∈ A then 2 ^ 3 - 1 else 1) *
      ((if 5 ∈ A then 2 ^ 5 - 1 else 1) * ((if 7 ∈ A then 2 ^ 7 - 1 else 1) *
      ((if 13 ∈ A then 2 ^ 13 - 1 else 1) * ((if 17 ∈ A then 2 ^ 17 - 1 else 1) *
      ((if 19 ∈ A then 2 ^ 19 - 1 else 1) * (if 31 ∈ A then 2 ^ 31 - 1 else 1))))))) := by
    unfold mersExps60
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [h1]
  unfold mProd8
  simp only [decide_eq_true_eq]
  ring

private lemma subsets_sum_60 :
    ∀ A ∈ mersExps60.powerset, A.sum id = 60 → (∏ a ∈ A, (2 ^ a - 1)) ∈ set61 := by
  intro A hA hsum
  have hsub : A ⊆ mersExps60 := Finset.mem_powerset.mp hA
  rw [sum_eq_mSum8 hsub] at hsum
  rw [prod_eq_mProd8 hsub]
  exact mSum8_60 _ _ _ _ _ _ _ _ hsum

private lemma subsets_sum_lt_60 :
    ∀ A ∈ mersExps60.powerset, (A.sum id + 1) ∈ mersExps60 →
      (∏ a ∈ A, (2 ^ a - 1)) ∈ setLt61 := by
  intro A hA hsum
  have hsub : A ⊆ mersExps60 := Finset.mem_powerset.mp hA
  rw [sum_eq_mSum8 hsub] at hsum
  rw [prod_eq_mProd8 hsub]
  exact mSum8_lt60 _ _ _ _ _ _ _ _ hsum

private lemma classify_61 {m : ℕ} (hodd : Odd m) (hpr61 : (2 ^ 61 - 1).Prime)
    (hss : sigma 1 (sigma 1 m) = 2 ^ 61 - 1) : m ∈ set61 := by
  have hsm := sigma_eq_pow_two_of_le_61 hodd (le_refl 61) hpr61 hss
  obtain ⟨A, hA, hsum, rfl⟩ := odd_sigma_eq_two_pow hodd hsm
  have hA_sub : A ∈ mersExps60.powerset := by
    rw [Finset.mem_powerset]
    intro a ha
    have ha60 : a ≤ 60 := by
      calc a ≤ A.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
        _ = 60 := hsum
    have hamem := mersenne_prime_exp_le_61 (by omega) (hA a ha).2
    simp only [mersExps61, mersExps60, Finset.mem_insert, Finset.mem_singleton] at hamem ⊢
    omega
  exact subsets_sum_60 A hA_sub hsum

private lemma exp_le_61_of_lt_mA {m e : ℕ} (hodd : Odd m) (hm : m < mA)
    (hpr : (2 ^ e - 1).Prime) (hss : sigma 1 (sigma 1 m) = 2 ^ e - 1) : e ≤ 61 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨q, r, hq, hr1, hsm⟩ := sigma_one_prime_imp_prime_pow (hss ▸ hpr)
  by_cases hq2 : q = 2
  · subst hq2
    rw [hsm, sigma_one_prime_pow hq] at hss
    have hsum : ∑ i ∈ Finset.range (r + 1), 2 ^ i = 2 ^ (r + 1) - 1 := by
      have := Nat.geomSum_eq (by omega : 2 ≤ 2) (r + 1)
      simpa using this
    rw [hsum] at hss
    have hre : r + 1 = e := by
      have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
      have hpow_eq : 2 ^ (r + 1) = 2 ^ e := by omega
      exact Nat.pow_right_injective (by omega : 1 < 2) hpow_eq
    obtain ⟨A, hA, hAsum, hm_eq⟩ := odd_sigma_eq_two_pow hodd hsm
    have hprod := prod_mersenne_gt fun a ha => (hA a ha).1
    rw [hAsum, ← hm_eq] at hprod
    have hpow : 2 ^ 61 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ 61 < 2 * mA := by omega
    dsimp [mA] at this
    norm_num at this
  · have hqodd : Odd q := hq.odd_of_ne_two hq2
    have hsodd : Odd (sigma 1 m) := hsm ▸ hqodd.pow
    have hsm_lt : sigma 1 m < 2 ^ 61 := sigma_odd_square_lt hodd hsodd hm
    have hss_lt : sigma 1 (sigma 1 m) < 2 * sigma 1 m := by
      rw [hsm, sigma_one_prime_pow hq]
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hgeom_all : ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), q ^ i) * (q - 1) = q ^ (k + 1) - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, add_mul, ih]
          have h1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq.pos
          have h2 : 1 ≤ q ^ (k + 2) := Nat.one_le_pow _ _ hq.pos
          zify [h1, h2, hq.one_lt.le]
          ring
      have hgeom := hgeom_all r
      have h3 : q ^ (r + 1) - 1 < q * q ^ r := by
        rw [pow_succ']
        have : 1 ≤ q * q ^ r := Nat.mul_pos hq.pos (Nat.pow_pos hq.pos)
        omega
      have hq_le : q ≤ 2 * (q - 1) := by omega
      have hmul_lt : (∑ i ∈ Finset.range (r + 1), q ^ i) * (q - 1) < (2 * q ^ r) * (q - 1) := by
        rw [hgeom]
        calc q ^ (r + 1) - 1 < q * q ^ r := h3
          _ ≤ 2 * (q - 1) * q ^ r := Nat.mul_le_mul_right _ hq_le
          _ = 2 * q ^ r * (q - 1) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hpow : 2 ^ 62 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hgt
    omega

private lemma classify_lt_mA {m e : ℕ} (hodd : Odd m) (hm : m < mA)
    (hpr : (2 ^ e - 1).Prime) (hss : sigma 1 (sigma 1 m) = 2 ^ e - 1) : m ∈ setLt61 := by
  have he61 := exp_le_61_of_lt_mA hodd hm hpr hss
  have he_mem := mersenne_prime_exp_le_61 he61 hpr
  have he_ne61 : e ≠ 61 := by
    intro h61; subst h61
    have hmem := classify_61 hodd hpr hss
    simp only [set61, mA, mB, mC, mD, Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp [mA] at hm
    omega
  have he60 : e ∈ mersExps60 := by
    simp only [mersExps61, mersExps60, Finset.mem_insert, Finset.mem_singleton] at he_mem ⊢
    omega
  have hsm := sigma_eq_pow_two_of_le_61 hodd he61 hpr hss
  obtain ⟨A, hA, hsum, rfl⟩ := odd_sigma_eq_two_pow hodd hsm
  have hA_sub : A ∈ mersExps60.powerset := by
    rw [Finset.mem_powerset]
    intro a ha
    have ha60 : a ≤ 60 := by
      have he_le : e ≤ 31 := by
        simp only [mersExps60, Finset.mem_insert, Finset.mem_singleton] at he60
        omega
      calc a ≤ A.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
        _ = e - 1 := hsum
        _ ≤ 60 := by omega
    have hamem := mersenne_prime_exp_le_61 (by omega) (hA a ha).2
    simp only [mersExps61, mersExps60, Finset.mem_insert, Finset.mem_singleton] at hamem ⊢
    omega
  have hsum1 : A.sum id + 1 ∈ mersExps60 := by
    have he1 : 1 ≤ e := by
      simp only [mersExps60, Finset.mem_insert, Finset.mem_singleton] at he60
      omega
    rw [hsum, Nat.sub_add_cancel he1]
    exact he60
  exact subsets_sum_lt_60 A hA_sub hsum1

end OMA.OeisA247822Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247822.main) := by
  intro h
  open OMA.S_oeis_a247822 OMA.OeisA247822Disproof in
  obtain ⟨hMers, h13, h14, h15, h16, _⟩ := h
  -- First show that {k | P k} has at least 16 elements, so Nat.nth P is strictly monotone on 0..15.
  have h16_ne : Nat.nth P 15 ≠ 0 := by
    intro h0
    have : a 16 = 0 := by simp [a, A247821, h0]
    omega
  have hcard_ge16 : ∀ hf : (Set.ofPred P).Finite, 16 ≤ hf.toFinset.card := by
    intro hf
    by_contra hlt
    have hle : hf.toFinset.card ≤ 15 := by omega
    exact h16_ne (Nat.nth_of_card_le hf hle)
  have hP_lt16 : ∀ n : ℕ, n < 16 → P (Nat.nth P n) := fun n hn =>
    Nat.nth_mem n fun hf => lt_of_lt_of_le hn (hcard_ge16 hf)
  have hnth_lt : ∀ i j : ℕ, i < j → j < 16 → Nat.nth P i < Nat.nth P j := fun i j hij hj =>
    Nat.nth_lt_nth' hij fun hf => lt_of_lt_of_le hj (hcard_ge16 hf)
  have hpos : ∀ i : ℕ, i < 16 → 1 ≤ Nat.nth P i := by
    intro i hi
    by_contra h0
    have hz : Nat.nth P i = 0 := by omega
    have hPi := hP_lt16 i hi
    rw [hz] at hPi
    simp [P] at hPi
    exact absurd hPi Nat.not_prime_zero
  -- Define m_i = 2 * Nat.nth P i - 1 for i < 16.
  set m : ℕ → ℕ := fun i => 2 * Nat.nth P i - 1
  have hm_odd : ∀ i < 16, Odd (m i) := by
    intro i hi
    have hp := hpos i hi
    exact ⟨Nat.nth P i - 1, by dsimp [m]; omega⟩
  have hm_strict : ∀ i j, i < j → j < 16 → m i < m j := by
    intro i j hij hj
    have hlt := hnth_lt i j hij hj
    have hp := hpos i (by omega)
    dsimp [m]; omega
  -- m 12, m 13, m 14, m 15 are 4 strictly increasing elements of set61 = {mA, mB, mC, mD}.
  have h61_eq : (2 ^ 61 - 1 : ℕ) = 2305843009213693951 := by norm_num
  have hpr61 : (2 ^ 61 - 1).Prime := by
    obtain ⟨e13, he13_pr, he13_eq⟩ := hMers 13 (by omega)
    rw [h61_eq, ← h13, he13_eq]
    exact he13_pr
  have hm12 : m 12 ∈ set61 := classify_61 (hm_odd 12 (by omega)) hpr61 (by rw [h61_eq]; simpa [a, A247821, m] using h13)
  have hm13 : m 13 ∈ set61 := classify_61 (hm_odd 13 (by omega)) hpr61 (by rw [h61_eq]; simpa [a, A247821, m] using h14)
  have hm14 : m 14 ∈ set61 := classify_61 (hm_odd 14 (by omega)) hpr61 (by rw [h61_eq]; simpa [a, A247821, m] using h15)
  have hm15 : m 15 ∈ set61 := classify_61 (hm_odd 15 (by omega)) hpr61 (by rw [h61_eq]; simpa [a, A247821, m] using h16)
  have h12_13 := hm_strict 12 13 (by omega) (by omega)
  have h13_14 := hm_strict 13 14 (by omega) (by omega)
  have h14_15 := hm_strict 14 15 (by omega) (by omega)
  have hm12_eq : m 12 = mA := by
    simp only [set61, mA, mB, mC, mD, Finset.mem_insert, Finset.mem_singleton] at hm12 hm13 hm14 hm15 ⊢
    omega
  -- Therefore m 0, ..., m 11 are 12 distinct elements of setLt61 (which has card 8).
  have hsub : (Finset.range 12).image m ⊆ setLt61 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_range] at hi
    obtain ⟨e, hepr, hea⟩ := hMers (i + 1) (by omega)
    have hlt_mA : m i < mA := by
      rw [← hm12_eq]
      exact hm_strict i 12 hi (by omega)
    exact classify_lt_mA (hm_odd i (by omega)) hlt_mA hepr (by simpa [a, A247821, m] using hea)
  have hinj : Set.InjOn m (Finset.range 12) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (ne_of_lt (hm_strict i j hlt (by omega)))
    · exact absurd heq.symm (ne_of_lt (hm_strict j i hgt (by omega)))
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_le
  have hcard8 : setLt61.card = 8 := by decide
  omega
