import OMAReductions.R_oeis_a264752_R1

-- Step oeis-a264752.R1.H1: hypothesis H1 of reduction oeis-a264752.R1
-- Credit: @mfmiami

/-!
# Three Consecutive Non-Good Integers Force a Catalan Configuration (`oeis-a264752.R1.H1`)

If `s ≥ 11` and `s, s + 1, s + 2` are all primes or perfect powers, then:
1. `s` cannot be even (otherwise both `s` and `s + 2` are even perfect powers, both divisible by `4`).
2. Hence `s + 1` is an even perfect power `m ^ a` (`a ≥ 2`, `m` even).
3. `a` cannot be even (otherwise `s = t^2 - 1 = (t - 1)(t + 1)` with `t ≥ 4` even is composite,
   so `(t - 1)(t + 1) = y^c` forces coprime `c`-th powers differing by `2`, impossible).
4. `m` cannot be `2` (for odd `a ≥ 5`, `3 ∣ 2^a + 1`, so `2^a + 1 = z^d` is a perfect power,
   contradicting `2^a = (z - 1)(∑ z^i)` for odd `d` and `(z^k - 1)(z^k + 1) = 2^a` for even `d`).
5. Thus `m ≥ 4` is even, `a ≥ 3` is odd, and both `m^a - 1` (divisible by `m - 1 ≥ 3`) and
   `m^a + 1` (divisible by `m + 1 ≥ 5`) are composite, hence perfect powers.
-/

open OMA.S_oeis_a264752

private lemma prime_or_pow_of_not_good {k : ℕ} (hk : 1 < k) (hng : ¬ IsGood k) :
    k.Prime ∨ ∃ m e : ℕ, 2 ≤ e ∧ k = m ^ e := by
  by_cases hp : k.Prime
  · exact Or.inl hp
  · right
    by_contra hpow
    exact hng ⟨hk, hp, hpow⟩

private lemma coprime_mul_eq_pow_left {a b y c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (h : a * b = y ^ c) : ∃ u : ℕ, u ^ c = a := by
  refine ⟨∏ p ∈ a.primeFactors, p ^ (y.factorization p), ?_⟩
  rw [← Finset.prod_pow]
  have hfact : ∀ p ∈ a.primeFactors, a.factorization p = c * y.factorization p := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hnpb : ¬ p ∣ b := fun hpb => hprime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hbp : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpb
    have hmul : (a * b).factorization p = a.factorization p + b.factorization p := by
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hpow : (y ^ c).factorization p = c * y.factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [h] at hmul
    omega
  have hprod : ∏ p ∈ a.primeFactors, (p ^ y.factorization p) ^ c =
      ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, mul_comm, hfact p hp]
  rw [hprod, ← Nat.support_factorization]
  exact Nat.factorization_prod_pow_eq_self ha

private lemma not_prime_of_even_gt_two {k : ℕ} (hk : 2 < k) (hev : Even k) : ¬ k.Prime := by
  intro hp
  obtain ⟨t, ht⟩ := hev
  have h2 : 2 ∣ k := ⟨t, by omega⟩
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
  omega

private lemma four_dvd_of_even_pow {k m e : ℕ} (he : 2 ≤ e) (hkm : k = m ^ e) (hev : Even k) :
    4 ∣ k := by
  obtain ⟨t, ht⟩ := hev
  have h2k : 2 ∣ m ^ e := ⟨t, by omega⟩
  have h2m : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2k
  obtain ⟨u, rfl⟩ := h2m
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  rw [hkm]
  exact ⟨2 ^ f * u ^ (f + 2), by ring⟩

private lemma not_sq_sub_one_pow {t y c : ℕ} (ht : 4 ≤ t) (htev : Even t) (hc : 2 ≤ c)
    (h : t ^ 2 - 1 = y ^ c) : False := by
  have hprod : (t - 1) * (t + 1) = y ^ c := by
    zify [show 1 ≤ t by omega, show 1 ≤ t ^ 2 by nlinarith] at h ⊢
    linarith
  have hcop : Nat.Coprime (t - 1) (t + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hgt1 : 1 < Nat.gcd (t - 1) (t + 1) := by
      have hpos : 0 < Nat.gcd (t - 1) (t + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      omega
    let p := (Nat.gcd (t - 1) (t + 1)).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpg : p ∣ Nat.gcd (t - 1) (t + 1) := Nat.minFac_dvd _
    have hp1 : p ∣ t - 1 := hpg.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ t + 1 := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp_two : p ∣ 2 := by
      have hsub := Nat.dvd_sub hp2 hp1
      have heq : t + 1 - (t - 1) = 2 := by omega
      rwa [heq] at hsub
    have hp2_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_two
    rw [hp2_eq] at hp1
    obtain ⟨k, hk⟩ := htev
    omega
  obtain ⟨u, hu⟩ := coprime_mul_eq_pow_left (by omega) (by omega) hcop hprod
  have hcop' : Nat.Coprime (t + 1) (t - 1) := hcop.symm
  have hprod' : (t + 1) * (t - 1) = y ^ c := by rw [mul_comm]; exact hprod
  obtain ⟨v, hv⟩ := coprime_mul_eq_pow_left (by omega) (by omega) hcop' hprod'
  have huv_eq : v ^ c = u ^ c + 2 := by omega
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have huz : u = 0 := by omega
    rw [huz, zero_pow (by omega : c ≠ 0)] at hu
    omega
  have huv_lt : u < v := by
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle c
    omega
  have hv_ge : u + 1 ≤ v := by omega
  have hpow_ge : (u + 1) ^ c ≤ v ^ c := Nat.pow_le_pow_left hv_ge c
  obtain ⟨f, rfl⟩ : ∃ f, c = f + 2 := ⟨c - 2, by omega⟩
  have hf1 : 1 ≤ u ^ f := Nat.one_le_pow f u (by omega)
  have hle_f : u ^ f ≤ (u + 1) ^ f := Nat.pow_le_pow_left (by omega) f
  have hcalc : u ^ (f + 2) + 3 ≤ (u + 1) ^ (f + 2) := by
    calc
      u ^ (f + 2) + 3 = u ^ f * u ^ 2 + 3 := by ring
      _ ≤ u ^ f * u ^ 2 + u ^ f * (2 * u + 1) := by nlinarith
      _ = u ^ f * (u + 1) ^ 2 := by ring
      _ ≤ (u + 1) ^ f * (u + 1) ^ 2 := Nat.mul_le_mul_right _ hle_f
      _ = (u + 1) ^ (f + 2) := by ring
  omega

private lemma sum_odd_pow_mod_two (z : ℕ) (hz : Odd z) :
    ∀ d : ℕ, (∑ i ∈ Finset.range d, z ^ i) % 2 = d % 2
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, sum_odd_pow_mod_two z hz n]
    have hzn : z ^ n % 2 = 1 := Nat.odd_iff.mp hz.pow
    rw [hzn]
    omega

private lemma not_two_pow_add_one_pow {a z d : ℕ} (ha : 5 ≤ a) (hd : 2 ≤ d)
    (h : 2 ^ a + 1 = z ^ d) : False := by
  have h2a_ge : 32 ≤ 2 ^ a := by
    calc
      32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hz_odd : Odd z := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2z : 2 ∣ z := by omega
    have h2zd : 2 ∣ z ^ d := h2z.trans (dvd_pow_self z (by omega))
    rw [← h] at h2zd
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h2zd
    omega
  have hz3 : 3 ≤ z := by
    by_contra hlt
    have hz1 : z ≤ 1 := by
      obtain ⟨k, hk⟩ := hz_odd
      omega
    have : z ^ d ≤ 1 := by
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
      · simp [zero_pow (by omega : d ≠ 0)]
      · simp
    omega
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | hd_odd
  · -- Even d = k + k
    have hk1 : 1 ≤ k := by omega
    let w := z ^ k
    have hw2 : w ^ 2 = 2 ^ a + 1 := by
      dsimp only [w]
      rw [← pow_mul, show k * 2 = d by omega, h]
    have hw3 : 3 ≤ w := by
      calc
        3 ≤ z := hz3
        _ = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ k := Nat.pow_le_pow_right (by omega) hk1
    have hprod : (w - 1) * (w + 1) = 2 ^ a := by
      zify [show 1 ≤ w by omega] at hw2 ⊢
      linarith
    have hdvd1 : w - 1 ∣ 2 ^ a := ⟨w + 1, hprod.symm⟩
    have hdvd2 : w + 1 ∣ 2 ^ a := ⟨w - 1, by rw [mul_comm]; exact hprod.symm⟩
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
    have hij_diff : 2 ^ j = 2 ^ i + 2 := by omega
    have hi1 : 1 ≤ i := by
      by_contra hi0
      have hiz : i = 0 := by omega
      rw [hiz, pow_zero] at hi
      omega
    have hi_le1 : i ≤ 1 := by
      by_contra hge
      have hi2 : 2 ≤ i := by omega
      have hj2 : 2 ≤ j := by
        by_contra hjlt
        have : 2 ^ j ≤ 2 := by
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num
        have : 4 ≤ 2 ^ i := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi2
        omega
      have h4i : 4 ∣ 2 ^ i := by
        obtain ⟨f, rfl⟩ : ∃ f, i = f + 2 := ⟨i - 2, by omega⟩
        exact ⟨2 ^ f, by ring⟩
      have h4j : 4 ∣ 2 ^ j := by
        obtain ⟨f, rfl⟩ : ∃ f, j = f + 2 := ⟨j - 2, by omega⟩
        exact ⟨2 ^ f, by ring⟩
      omega
    have hi_eq : i = 1 := by omega
    rw [hi_eq, pow_one] at hij_diff
    have hj_eq : j = 2 := by
      have : 2 ^ j = 2 ^ 2 := by omega
      exact Nat.pow_right_injective (by norm_num) this
    rw [hi, hj, hi_eq, hj_eq] at hprod
    have h2a_eq : 2 ^ a = 8 := by omega
    omega
  · -- Odd d ≥ 3
    have hd3 : 3 ≤ d := by
      obtain ⟨k, hk⟩ := hd_odd
      omega
    let q : ℕ := ∑ i ∈ Finset.range d, z ^ i
    have hq_mul : (z - 1) * q = 2 ^ a := by
      have hgeom : (∑ i ∈ Finset.range d, (z : ℤ) ^ i) * ((z : ℤ) - 1) = (z : ℤ) ^ d - 1 :=
        geom_sum_mul (z : ℤ) d
      have hcast : (((z - 1) * q : ℕ) : ℤ) = ((2 ^ a : ℕ) : ℤ) := by
        have h1 : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := by omega
        have hqZ : (q : ℤ) = ∑ i ∈ Finset.range d, (z : ℤ) ^ i := by
          dsimp only [q]; push_cast; rfl
        have hhZ : ((2 ^ a : ℕ) : ℤ) = (z : ℤ) ^ d - 1 := by
          have hadd : ((2 ^ a : ℕ) : ℤ) + 1 = (z : ℤ) ^ d := by
            have := congrArg (Nat.cast (R := ℤ)) h
            rw [Nat.cast_add, Nat.cast_one] at this
            simpa only [Nat.cast_pow] using this
          linarith
        rw [Nat.cast_mul, h1, hqZ, mul_comm, hgeom, hhZ]
      exact_mod_cast hcast
    have hq_dvd : q ∣ 2 ^ a := ⟨z - 1, by rw [mul_comm]; exact hq_mul.symm⟩
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
    have hq_gt1 : 1 < q := by
      have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range d := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_le := Finset.sum_le_sum_of_subset (f := fun i => z ^ i) hsub
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum_le
      dsimp only [q]
      simp only [pow_zero, pow_one] at hsum_le
      omega
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hrz : r = 0 := by omega
      rw [hrz, pow_zero] at hr
      omega
    have hq_even : 2 ∣ q := by
      rw [hr]
      exact dvd_pow_self 2 (by omega)
    have hq_odd : Odd q := by
      rw [Nat.odd_iff]
      dsimp only [q]
      rw [sum_odd_pow_mod_two z hz_odd d]
      exact Nat.odd_iff.mp hd_odd
    obtain ⟨u, hu⟩ := hq_even
    obtain ⟨v, hv⟩ := hq_odd
    omega

private lemma odd_pow_add_one_not_prime {m a : ℕ} (hm : 4 ≤ m) (ha : 3 ≤ a) (ha_odd : Odd a) :
    ¬ (m ^ a + 1).Prime := by
  have hdvd : m + 1 ∣ m ^ a + 1 := by
    simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow m 1
  intro hp
  rcases hp.eq_one_or_self_of_dvd (m + 1) hdvd with h1 | hself
  · omega
  · have hlt : m + 1 < m ^ a + 1 := by
      have hm2 : m ^ 2 ≤ m ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega

private lemma pow_sub_one_not_prime {m a : ℕ} (hm : 4 ≤ m) (ha : 3 ≤ a) :
    ¬ (m ^ a - 1).Prime := by
  have h1 : 1 ≤ m ^ a := Nat.one_le_pow a m (by omega)
  have hdvd : m - 1 ∣ m ^ a - 1 := by
    refine ⟨∑ i ∈ Finset.range a, m ^ i, ?_⟩
    have hgeom : (∑ i ∈ Finset.range a, (m : ℤ) ^ i) * ((m : ℤ) - 1) = (m : ℤ) ^ a - 1 :=
      geom_sum_mul (m : ℤ) a
    have hcast : ((m ^ a - 1 : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range a, m ^ i : ℕ) : ℤ) := by
      have hma : ((m ^ a - 1 : ℕ) : ℤ) = (m : ℤ) ^ a - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hma, hm1, mul_comm, ← hgeom]
      push_cast
      rfl
    exact_mod_cast hcast
  intro hp
  rcases hp.eq_one_or_self_of_dvd (m - 1) hdvd with h1' | hself
  · omega
  · have hm2 : m ^ 2 ≤ m ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : m < m ^ a := by nlinarith
    omega

theorem OMA.solution : OMA.R_oeis_a264752_R1.H1 := by
  intro s hs h0 h1 h2
  have hs_odd : ¬ Even s := by
    intro hev
    have hev2 : Even (s + 2) := by
      obtain ⟨k, hk⟩ := hev
      exact ⟨k + 1, by omega⟩
    have hnp0 : ¬ s.Prime := not_prime_of_even_gt_two (by omega) hev
    have hnp2 : ¬ (s + 2).Prime := not_prime_of_even_gt_two (by omega) hev2
    rcases prime_or_pow_of_not_good (by omega) h0 with hp0 | ⟨m0, e0, he0, hm0⟩
    · exact hnp0 hp0
    rcases prime_or_pow_of_not_good (by omega) h2 with hp2 | ⟨m2, e2, he2, hm2⟩
    · exact hnp2 hp2
    have h40 : 4 ∣ s := four_dvd_of_even_pow he0 hm0 hev
    have h42 : 4 ∣ s + 2 := four_dvd_of_even_pow he2 hm2 hev2
    omega
  have hs1_ev : Even (s + 1) := by
    rw [Nat.even_iff]
    rw [Nat.even_iff] at hs_odd
    omega
  have hnp1 : ¬ (s + 1).Prime := not_prime_of_even_gt_two (by omega) hs1_ev
  rcases prime_or_pow_of_not_good (by omega) h1 with hp1 | ⟨m, a, ha2, hma⟩
  · exact False.elim (hnp1 hp1)
  have hm_ev : Even m := by
    obtain ⟨k, hk⟩ := hs1_ev
    have h2ma : 2 ∣ m ^ a := ⟨k, by omega⟩
    have h2m : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2ma
    obtain ⟨u, hu⟩ := h2m
    exact ⟨u, by omega⟩
  have hm2 : 2 ≤ m := by
    obtain ⟨u, hu⟩ := hm_ev
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, zero_pow (by omega : a ≠ 0)] at hma
    omega
  have ha_odd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | hodd
    · exfalso
      have hk1 : 1 ≤ k := by omega
      let t := m ^ k
      have ht2 : t ^ 2 = s + 1 := by
        dsimp only [t]
        rw [← pow_mul, show k * 2 = a by omega, hma]
      have ht_ev : Even t := hm_ev.pow_of_ne_zero (by omega)
      have ht4 : 4 ≤ t := by
        obtain ⟨u, hu⟩ := ht_ev
        by_contra hlt
        have : t ≤ 2 := by omega
        nlinarith
      have hnp0 : ¬ s.Prime := by
        have hprod : (t - 1) * (t + 1) = s := by
          zify [show 1 ≤ t by omega] at ht2 ⊢
          linarith
        intro hp
        rcases hp.eq_one_or_self_of_dvd (t - 1) ⟨t + 1, hprod.symm⟩ with h1' | hself
        · omega
        · nlinarith
      rcases prime_or_pow_of_not_good (by omega) h0 with hp0 | ⟨y, c, hc2, hyc⟩
      · exact hnp0 hp0
      exact not_sq_sub_one_pow (y := y) ht4 ht_ev hc2 (by omega)
    · exact hodd
  have ha3 : 3 ≤ a := by
    obtain ⟨k, hk⟩ := ha_odd
    omega
  have hm4 : 4 ≤ m := by
    obtain ⟨u, hu⟩ := hm_ev
    by_contra hlt
    have hm_eq2 : m = 2 := by omega
    rw [hm_eq2] at hma
    have ha5 : 5 ≤ a := by
      obtain ⟨j, hj⟩ := ha_odd
      by_contra halt
      have ha3_eq : a = 3 := by omega
      rw [ha3_eq] at hma
      norm_num at hma
      omega
    have h3dvd : 3 ∣ s + 2 := by
      have hdiv : 2 + 1 ∣ 2 ^ a + 1 := by
        simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
      have heq : s + 2 = 2 ^ a + 1 := by omega
      rw [heq]
      exact hdiv
    have hnp2 : ¬ (s + 2).Prime := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h1' | hself <;> omega
    rcases prime_or_pow_of_not_good (by omega) h2 with hp2 | ⟨z, d, hd2, hzd⟩
    · exact hnp2 hp2
    exact not_two_pow_add_one_pow (z := z) ha5 hd2 (by omega)
  have hpow_s : ∃ y c : ℕ, 2 ≤ c ∧ s = y ^ c := by
    rcases prime_or_pow_of_not_good (by omega) h0 with hp0 | hpow
    · exfalso
      have hs_eq : s = m ^ a - 1 := by omega
      rw [hs_eq] at hp0
      exact pow_sub_one_not_prime hm4 ha3 hp0
    · exact hpow
  have hpow_s2 : ∃ z d : ℕ, 2 ≤ d ∧ s + 2 = z ^ d := by
    rcases prime_or_pow_of_not_good (by omega) h2 with hp2 | hpow
    · exfalso
      have hs2_eq : s + 2 = m ^ a + 1 := by omega
      rw [hs2_eq] at hp2
      exact odd_pow_add_one_not_prime hm4 ha3 ha_odd hp2
    · exact hpow
  exact ⟨m, a, hm4, hm_ev, ha3, ha_odd, hma, hpow_s, hpow_s2⟩
