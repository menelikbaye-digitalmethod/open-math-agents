import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H3.R1.H2.R1.H1: with 5 || n and 3 || n the 3-adic balance forces every prime 2 mod 3 dividing 2^a+1 to be a repeated prime, so the product over T is at most the product over S

namespace OMA.P_Erdos1052_tailbudget

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


-- A unitary perfect number is even: otherwise every factor 1 + p ^ e is even, so there is one prime and 1 + p ^ e = 2 p ^ e.
theorem two_dvd (n : ℕ) (hn0 : n ≠ 0)
    (hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) : 2 ∣ n := by
  by_contra hodd
  have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    intro p hp h
    exact hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have h1 : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two (hne2 p hp)).pow
    exact ⟨k + 1, by omega⟩
  rw [Finset.prod_const, hsum] at h1
  have hk1 : n.primeFactors.card ≤ 1 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
    have h3 := h2.trans h1
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at h3
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1'
  · have h2 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h2, Finset.prod_empty] at hsum
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hpm : p ∈ n.primeFactors := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hsum hpp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpm)
    have h2 := hpr.two_le
    omega

-- Comparing 2-adic valuations in the product formula; a factor 1 + p ^ e with p = 3 mod 4 and e odd is divisible by 4.
theorem balance : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have h2d := two_dvd n hn0 hsum hpp
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2d
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      1 + n.factorization 2 := by
    have h : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        (2 * n).factorization 2 := by rw [hsum]
    rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'),
      Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self] at h
    exact h
  have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega)
  have hA : (1 + 2 ^ n.factorization 2).factorization 2 +
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
  have hpt : ∀ p ∈ n.primeFactors.erase 2,
      1 + (if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hne : 1 + p ^ n.factorization p ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
    split_ifs with hc
    · have h := hc.2.nat_add_dvd_pow_add_pow p 1
      rw [one_pow, add_comm (p ^ n.factorization p) 1] at h
      have h3 : 4 ∣ p + 1 := by omega
      have h4 : 4 ∣ 1 + p ^ n.factorization p := h3.trans h
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [← h22] at h4
      have h5 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4
      omega
    · obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) :=
        (hpr.odd_of_ne_two (Finset.mem_erase.mp hp).1).pow
      have h2 : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
      have h5 := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp h2
      omega
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter] at hs
  refine ⟨ha, by omega, by omega⟩

-- Comparing 3-adic valuations in the product formula; a factor 1 + p ^ e with p = 2 mod 3 and e odd is divisible by 3.
theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    1 ≤ padicValNat 2 n ∧
    1 ≤ n.factorization 3 ∧
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 := by
  intro n hn h3
  obtain ⟨ha, -, -⟩ := balance n hn
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have he3 : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩⟩
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 =
      n.factorization 3 := by
    have h : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
        (2 * n).factorization 3 := by rw [hsum]
    rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'),
      Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add] at h
    exact h
  have hA : (1 + 2 ^ n.factorization 2).factorization 3 +
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
    Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 3) h2mem
  have hA3 : (1 + 3 ^ n.factorization 3).factorization 3 +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 3 :=
    Finset.add_sum_erase (n.primeFactors.erase 2)
      (fun p => (1 + p ^ n.factorization p).factorization 3) h3mem
  have hz : (1 + 3 ^ n.factorization 3).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      have : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
      omega)
  have hpt : ∀ p ∈ (n.primeFactors.erase 2).erase 3,
      (if p % 3 = 2 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 3 := by
    intro p hp
    have hne : 1 + p ^ n.factorization p ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
    split_ifs with hc
    · have h := hc.2.nat_add_dvd_pow_add_pow p 1
      rw [one_pow, add_comm (p ^ n.factorization p) 1] at h
      have h3' : 3 ∣ p + 1 := by omega
      exact (Nat.prime_three.dvd_iff_one_le_factorization hne).mp (h3'.trans h)
    · exact Nat.zero_le _
  have hs := Finset.sum_le_sum hpt
  rw [← Finset.card_filter] at hs
  refine ⟨ha, he3, by omega, by omega⟩

-- With 5 || n and 3 || n the 3-adic balance leaves no room for a second simple prime that is 2 mod 3, so the listed primes are repeated primes.
theorem tail : ∀n : ℕ, ∀S : Finset ℕ, Erdos1052.IsUnitaryPerfect n → 2∣n → 5∣n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,25000≤p) →
    ((∏p∈S,(1+5/(p:ℚ)))≤5001/5000) → ∀ T : Finset ℕ, (∀p∈T,p.Prime ∧ p%3=2 ∧ 5<p ∧ p∣2^(padicValNat 2 n)+1) →
      (∏p∈T,(1+5/(p:ℚ)))≤5001/5000 := by
  intro n S hn h2 h5 hS hbig hprod T hT
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hsmall : ∀ p, p.Prime → p ≠ 2 → p < 25000 → p ∣ n → n.factorization p = 1 := by
    intro p hp hp2 hlt hd
    have h1 := (hp.dvd_iff_one_le_factorization hn0).mp hd
    by_contra hne
    have hsq : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    have := hbig p ((hS p).mpr ⟨hp, hp2, hsq⟩)
    omega
  have hf5 : n.factorization 5 = 1 := hsmall 5 (by norm_num) (by norm_num) (by norm_num) h5
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩
  have h6 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h5mem
  rw [hsum] at h6
  have h6' : 1 + 5 ^ n.factorization 5 = 6 := by rw [hf5]; norm_num
  rw [h6'] at h6
  have h3 : 3 ∣ n := by omega
  have hf3 : n.factorization 3 = 1 := hsmall 3 Nat.prime_three (by norm_num) (by norm_num) h3
  obtain ⟨-, -, -, hcard⟩ := step n hn h3
  rw [hf3] at hcard
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hsub : T ⊆ S := by
    intro p hp
    obtain ⟨hpr, hm, hgt, hd⟩ := hT p hp
    have hp2 : p ≠ 2 := by omega
    have hdn : p ∣ n := by
      have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
      rw [hsum, Nat.factorization_def n Nat.prime_two, add_comm] at h
      exact (hpr.dvd_mul.mp (hd.trans h)).resolve_left (fun h' =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h'))
    rw [hS]
    refine ⟨hpr, hp2, ?_⟩
    by_contra hsq
    have h1 := (hpr.dvd_iff_one_le_factorization hn0).mp hdn
    have hlt : n.factorization p < 2 := by
      by_contra hge
      exact hsq ((hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega))
    have hfp : n.factorization p = 1 := by omega
    have h5p : (5 : ℕ) ≠ p := by omega
    have hsub2 : ({5, p} : Finset ℕ) ⊆ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => p % 3 = 2 ∧ Odd (n.factorization p)) := by
      intro q hq
      rw [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
      rcases hq with hq | hq
      · rw [hq]
        exact ⟨⟨by norm_num, by norm_num, h5mem⟩, by norm_num, by rw [hf5]; exact odd_one⟩
      · rw [hq]
        exact ⟨⟨by omega, hp2, Nat.mem_primeFactors.mpr ⟨hpr, hdn, hn0⟩⟩, hm, by rw [hfp]; exact odd_one⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair h5p] at hc
    omega
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_) hprod
  · intro p _
    positivity
  · intro p _ _
    have h : (0 : ℚ) ≤ 5 / (p : ℚ) := by positivity
    linarith

end OMA.P_Erdos1052_tailbudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_tailbudget.tail
