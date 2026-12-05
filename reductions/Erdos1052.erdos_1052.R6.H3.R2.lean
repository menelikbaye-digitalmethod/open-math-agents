import OMAReductions.R_Erdos1052_erdos_1052_R6

-- Reduction Erdos1052.erdos_1052.R6.H3.R2 of step Erdos1052.erdos_1052.R6.H3
-- Credit: @Carson1903

/-!
# Forced repeated prime factor `q ≡ 5 (mod 12)` in Frei's family (`R6.H3`)

In Frei's family (`R6.H3`), `n` is unitary perfect, `a = padicValNat 2 n` is even with `50 ≤ a`,
and every odd prime power `p ^ e` exactly dividing `n` satisfies `p ^ e ≡ 1 (mod 3)`.

We prove unconditionally below:
1. Every odd prime `p ∣ n` with `p ≡ 2 (mod 3)` divides `n` to a positive even power (`p ^ 2 ∣ n`).
2. Since `a` is even, `2 ^ a + 1 ≡ 2 (mod 3)`, so `2 ^ a + 1` has a prime factor `q ≡ 2 (mod 3)`.
   Since `2 ^ a + 1 ∣ n` is odd and `a` is even, `q` satisfies `q % 4 = 1`, hence `q % 12 = 5`,
   `q ^ 2 ∣ n`, and `Even (n.factorization q)`.
3. If `¬ 5 ∣ n`, then `4 ∣ a` (since `a % 4 = 2` forces `5 ∣ 2 ^ a + 1 ∣ n`), and `q ≥ 17`.

This splits `R6.H3` into three genuine pieces:
* `H1`: Subbarao-Warren finiteness at bounded 2-adic valuation.
* `H2`: uniform bound on `padicValNat 2 n` in Frei's family when `25 ∣ n` with even `v_5(n)`.
* `H3`: uniform bound on `padicValNat 2 n` in Frei's family when `¬ 5 ∣ n`, equipped with `4 ∣ a`
  and the forced repeated prime `q ≥ 17` with `q % 12 = 5` and `q ∣ 2 ^ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2

/-- Subbarao-Warren finiteness for Frei's family at bounded 2-adic valuation. -/
def H1 : Prop :=
  ∀ A : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧
    50 ≤ padicValNat 2 n ∧ padicValNat 2 n ≤ A}.Finite

/-- Frei's family with `5 ∣ n`, which forces `25 ∣ n` and even `n.factorization 5`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Even (padicValNat 2 n) →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → Even (n.factorization 5) → padicValNat 2 n ≤ A

/-- Frei's family with `¬ 5 ∣ n`, which forces `4 ∣ padicValNat 2 n` and a repeated prime
`q ≥ 17`, `q % 12 = 5`, dividing `2 ^ padicValNat 2 n + 1` with even exponent in `n`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ q % 12 = 5 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      q ^ 2 ∣ n ∧ Even (n.factorization q)) →
    padicValNat 2 n ≤ A

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma factorization_of_mem_udiv {n d : ℕ}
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

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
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

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hn0), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn0))
    (fun S hS => ppart_mem_udiv hn0 (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

lemma two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have hpos : 0 < n := hn.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, add_comm]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  exact (Nat.Coprime.symm (Nat.coprime_two_left.mpr hodd)).dvd_of_dvd_mul_left hdvd

lemma exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

lemma even_exp_of_mod3_eq_two {p e : ℕ} (hp : p % 3 = 2) (hpe : p ^ e % 3 = 1) : Even e := by
  rcases Nat.even_or_odd e with hev | hodd
  · exact hev
  · exfalso
    have hd1 : p + 1 ∣ p ^ e + 1 := by
      simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow p 1
    have hd2 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hd3 : 3 ∣ p ^ e + 1 := hd2.trans hd1
    omega

lemma mod_four_of_dvd_two_pow_even_add_one {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : Even a) (hd : q ∣ 2 ^ a + 1) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨j, rfl⟩ := he
  have h3 : q % 4 ≠ 3 := by
    apply ZMod.exists_sq_eq_neg_one_iff.mp
    refine ⟨(2 : ZMod q) ^ j, ?_⟩
    have h0 : ((2 ^ (j + j) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination (-1 : ZMod q) * h0
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega

/-- Every member of Frei's family with `¬ 5 ∣ n` has `4 ∣ padicValNat 2 n` and a forced repeated
prime `q ≥ 17`, `q % 12 = 5`, dividing `2 ^ padicValNat 2 n + 1` to an even exponent in `n`. -/
theorem frei_forced_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hev : Even (padicValNat 2 n)) (h50 : 50 ≤ padicValNat 2 n)
    (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1)
    (hn5 : ¬ 5 ∣ n) :
    4 ∣ padicValNat 2 n ∧
    ∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ q % 12 = 5 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      q ^ 2 ∣ n ∧ Even (n.factorization q) := by
  have hdvdn := two_pow_add_one_dvd hn (by omega)
  have h4a : 4 ∣ padicValNat 2 n := by
    obtain ⟨m, hm⟩ := hev
    by_contra h4
    have hmodd : Odd m := by rw [Nat.odd_iff]; omega
    have h5d : 5 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 : 4 + 1 ∣ 4 ^ m + 1 := by
        simpa only [one_pow] using hmodd.nat_add_dvd_pow_add_pow 4 1
      have h2 : 4 ^ m = 2 ^ padicValNat 2 n := by
        rw [hm, show m + m = 2 * m by omega, pow_mul]
        norm_num
      rwa [h2] at h1
    exact hn5 (h5d.trans hdvdn)
  have h2m3 : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
    obtain ⟨m, hm⟩ := hev
    have h4m : 2 ^ padicValNat 2 n = 4 ^ m := by
      rw [hm, show m + m = 2 * m by omega, pow_mul]
      norm_num
    rw [h4m]
    have hm1 : 4 ^ m ≡ 1 ^ m [MOD 3] := (by decide : 4 ≡ 1 [MOD 3]).pow m
    change 4 ^ m % 3 = 1 ^ m % 3 at hm1
    rw [one_pow] at hm1
    omega
  obtain ⟨q, hqp, hqd, hq3⟩ := exists_prime_mod3 _ h2m3
  have hqn : q ∣ n := hqd.trans hdvdn
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    omega
  have hq4 : q % 4 = 1 := mod_four_of_dvd_two_pow_even_add_one hqp hq2 hev hqd
  have hq12 : q % 12 = 5 := by omega
  have hq5 : q ≠ 5 := by rintro rfl; exact hn5 hqn
  have hq17 : 17 ≤ q := by
    have := hqp.two_le
    omega
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn.2.ne'⟩
  have hqev : Even (n.factorization q) := even_exp_of_mod3_eq_two hq3 (hmod q hqmem hq2)
  have hqpos : 0 < n.factorization q := hqp.factorization_pos_of_dvd hn.2.ne' hqn
  have hqge2 : 2 ≤ n.factorization q := by
    obtain ⟨t, ht⟩ := hqev
    omega
  have hqsq : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr hqge2
  exact ⟨h4a, q, hqp, hq17, hq12, hqd, hqsq, hqev⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6.H3 := by
  intro hfin hfive hnofive
  obtain ⟨A1, hA1⟩ := hfive
  obtain ⟨A2, hA2⟩ := hnofive
  refine (hfin (max A1 A2)).subset ?_
  rintro n ⟨hn, hev, h50, hmod⟩
  refine ⟨hn, hev, h50, ?_⟩
  by_cases h5 : 5 ∣ n
  · have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.2.ne'⟩
    have h5ev : Even (n.factorization 5) :=
      even_exp_of_mod3_eq_two (by decide) (hmod 5 h5mem (by decide))
    have h5pos : 0 < n.factorization 5 := Nat.prime_five.factorization_pos_of_dvd hn.2.ne' h5
    have h5ge2 : 2 ≤ n.factorization 5 := by
      obtain ⟨t, ht⟩ := h5ev
      omega
    have h25 : 25 ∣ n := by
      simpa using (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mpr h5ge2
    exact (hA1 n hn hev h50 hmod h25 h5ev).trans (le_max_left A1 A2)
  · obtain ⟨h4a, hq⟩ := frei_forced_prime hn hev h50 hmod h5
    exact (hA2 n hn h4a h50 hmod h5 hq).trans (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2
