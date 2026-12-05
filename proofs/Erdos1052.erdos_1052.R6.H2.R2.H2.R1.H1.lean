import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R6.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R6.H2.R2.H2.R1
-- Credit: @sarrazola
--
-- Proof: with a = v_2(n) and m = n / (3 * 2^a), the unitary product formula (copied below from the
-- R1 reduction file) splits as (1 + 2^a) * 4 * S = 2n = 6 * 2^a * m. Taking 2-adic valuations
-- gives a = v_2(S) + 1 (a = 0 is impossible by parity), and cancelling 2^a gives
-- (1 + 2^a) * S' = 3m with S' = S / 2^(v_2 S), that is 3m = 2S + S'. The prime factors of m
-- avoid 2 and 3 and keep their exponents from n, which gives the coprimality and the count.

namespace OMA.Agent4R6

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

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- naturals with prod over q in T of (1 + 1/q) equal to r.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


theorem r6_identity (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1)
    (hT : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1) :
    (n / (3 * 2 ^ padicValNat 2 n)).Coprime 6 ∧
    ((n / (3 * 2 ^ padicValNat 2 n)).primeFactors.filter
      (fun p => p % 3 = 2 ∧ Odd ((n / (3 * 2 ^ padicValNat 2 n)).factorization p))).card ≤ 1 ∧
    padicValNat 2 n = padicValNat 2 (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
      (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) + 1 ∧
    3 * (n / (3 * 2 ^ padicValNat 2 n)) =
      2 * (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
        (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) +
      (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
        (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) /
        2 ^ padicValNat 2 (∏ p ∈ (n / (3 * 2 ^ padicValNat 2 n)).primeFactors,
          (p ^ (n / (3 * 2 ^ padicValNat 2 n)).factorization p + 1)) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbal := prod_eq_two_mul h
  set a := padicValNat 2 n with ha
  set m := n / (3 * 2 ^ a) with hm
  set S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) with hS
  have ha2 : n.factorization 2 = a := by rw [ha, Nat.factorization_def n Nat.prime_two]
  have h2a : 2 ^ a ∣ n := pow_padicValNat_dvd
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [h3]; norm_num)
  have hcop32 : Nat.Coprime 3 (2 ^ a) := Nat.Coprime.pow_right _ (by norm_num)
  have hdvd : 3 * 2 ^ a ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop32 h3n h2a
  have hnm : n = 3 * 2 ^ a * m := (Nat.mul_div_cancel' hdvd).symm
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnm
    exact hn0 hnm
  have hc0 : 3 * 2 ^ a ≠ 0 := by positivity
  have hfac : ∀ p, n.factorization p = (3 * 2 ^ a).factorization p + m.factorization p := by
    intro p
    conv_lhs => rw [hnm]
    rw [Nat.factorization_mul hc0 hm0, Finsupp.add_apply]
  have hf32 : (3 * 2 ^ a).factorization 2 = a := by
    rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num), zero_add]
  have hf33 : (3 * 2 ^ a).factorization 3 = 1 := by
    rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by norm_num),
      Nat.Prime.factorization_self Nat.prime_three, add_zero]
  have hm2 : m.factorization 2 = 0 := by have := hfac 2; omega
  have hm3 : m.factorization 3 = 0 := by have := hfac 3; omega
  have hnd2 : ¬ 2 ∣ m := fun hd =>
    absurd hm2 (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm0 hd).ne'
  have hnd3 : ¬ 3 ∣ m := fun hd =>
    absurd hm3 (Nat.Prime.factorization_pos_of_dvd Nat.prime_three hm0 hd).ne'
  have hmcop : m.Coprime 6 := by
    have h1 : m.Coprime 2 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2)
    have h2 : m.Coprime 3 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3)
    have := Nat.Coprime.mul_right h1 h2
    simpa using this
  -- on the prime factors of m the exponents agree with those of n
  have hpm : ∀ p ∈ m.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ m.factorization p = n.factorization p ∧
      p ∈ n.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hnd2 hpd
    have hp3 : p ≠ 3 := by rintro rfl; exact hnd3 hpd
    have h0 : (3 * 2 ^ a).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      rcases (Nat.Prime.dvd_mul hpp).mp hd with h1 | h1
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h1)
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h1))
    refine ⟨hp2, hp3, by rw [hfac p, h0, zero_add], ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Dvd.intro_left _ hnm.symm), hn0⟩
  -- the filtered count
  have hcount : (m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) hT
    intro p hp
    obtain ⟨hpm', hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, -, he, hpn⟩ := hpm p hpm'
    exact Finset.mem_filter.mpr ⟨hpn, hc.1, he ▸ hc.2⟩
  -- the product formula split along n = (3 * 2^a) * m
  have hdisj : Disjoint (3 * 2 ^ a).primeFactors m.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨h2', h3', -, -⟩ := hpm p hp2
    have hpp := Nat.prime_of_mem_primeFactors hp1
    rcases (Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp1) with h1 | h1
    · exact h3' ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h1)
    · exact h2' ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h1))
  have hpf : n.primeFactors = (3 * 2 ^ a).primeFactors ∪ m.primeFactors := by
    conv_lhs => rw [hnm]
    exact Nat.primeFactors_mul hc0 hm0
  have hSm : ∏ p ∈ m.primeFactors, (1 + p ^ n.factorization p) = S := by
    rw [hS]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(hpm p hp).2.2.1, add_comm]
  have hsplit : (∏ p ∈ (3 * 2 ^ a).primeFactors, (1 + p ^ n.factorization p)) * S = 2 * n := by
    rw [← hSm, ← Finset.prod_union hdisj, ← hpf]
    exact hbal
  have hS0 : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hmodd : m % 2 = 1 := by omega
  -- a is positive
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hpf3 : (3 * 2 ^ a).primeFactors = {3} := by
      rw [ha0, pow_zero, mul_one]
      exact Nat.Prime.primeFactors Nat.prime_three
    rw [hpf3, Finset.prod_singleton, h3, pow_one, hnm, ha0, pow_zero, mul_one] at hsplit
    omega
  have hpf32 : (3 * 2 ^ a).primeFactors = {2, 3} := by
    rw [Nat.primeFactors_mul (by norm_num) (by positivity), Nat.Prime.primeFactors Nat.prime_three,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  rw [hpf32, Finset.prod_pair (by norm_num), ha2, h3, pow_one, hnm] at hsplit
  -- hsplit : (1 + 2^a) * (1 + 3) * S = 2 * (3 * 2^a * m)
  have E2 : (1 + 2 ^ a) * 2 * S = 3 * 2 ^ a * m := by nlinarith
  have hodd1 : ¬ 2 ∣ 1 + 2 ^ a := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hv := congrArg (padicValNat 2) E2
  rw [padicValNat.mul (by positivity) hS0, padicValNat.mul (by positivity) (by norm_num),
    padicValNat.eq_zero_of_not_dvd hodd1, padicValNat.self (by norm_num),
    padicValNat.mul (by positivity) hm0, padicValNat.mul (by norm_num) (by positivity),
    padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd2] at hv
  have hav : a = padicValNat 2 S + 1 := by omega
  refine ⟨hmcop, hcount, hav, ?_⟩
  -- 3 m = 2 S + S / 2^s
  set s := padicValNat 2 S with hs
  have hSdvd : 2 ^ s ∣ S := pow_padicValNat_dvd
  set S' := S / 2 ^ s with hS'
  have hSS : S = 2 ^ s * S' := (Nat.mul_div_cancel' hSdvd).symm
  have hpow : 2 ^ a = 2 * 2 ^ s := by rw [hav, pow_succ, mul_comm]
  have E2' := E2
  rw [hSS] at E2'
  have E3 : 2 ^ a * ((1 + 2 ^ a) * S') = 2 ^ a * (3 * m) := by
    calc 2 ^ a * ((1 + 2 ^ a) * S') = (1 + 2 ^ a) * (2 * 2 ^ s) * S' := by rw [hpow]; ring
      _ = (1 + 2 ^ a) * 2 * (2 ^ s * S') := by ring
      _ = 3 * 2 ^ a * m := E2'
      _ = 2 ^ a * (3 * m) := by ring
  have E4 : (1 + 2 ^ a) * S' = 3 * m := Nat.eq_of_mul_eq_mul_left (by positivity) E3
  calc 3 * m = (1 + 2 ^ a) * S' := E4.symm
    _ = 2 * (2 ^ s * S') + S' := by rw [hpow]; ring
    _ = 2 * S + S' := by rw [← hSS]

end OMA.Agent4R6

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1.H1 := by
  intro n h h3 hT
  exact OMA.Agent4R6.r6_identity n h h3 hT
