import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1 of step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1
-- Credit: @galkatz373

/-!
# Residue-mod-4 classification and 4-divisible collapse for OeisA56777.R1.H1

For any counterexample `n` satisfying `OeisA56777.R1.H1`:
1. **`4 ∣ n` (`H1`):** One of `{n, n + 12}` satisfies `4 ‖ m` and the other satisfies `8 ∣ m'`.
   Since `m'` has an odd prime factor, `8 ∣ m'.totient`, forcing `m.totient % 8 = 4`. Writing
   `m = 4 * u` (`Odd u`), `¬ 4 ∣ u.totient` forces `u = p ^ e` with `p % 4 = 3` and `Odd e`.
   - `e = 1` (`m = 4 * p`) is eliminated via `2 * φ(m') + 2^c ≤ m'` and checking `c ∈ {3, 4}`.
   - `p = 3` (`m = 4 * 3^e`, `e ≥ 3`) is eliminated via `3 * φ(m') ≤ m'` and `32 ∣ 4 * (3^e - 3)`.
   - All `p ≥ 19` are eliminated via `15 * m' < 8 * σ 1 m'` vs `8 * (p - 1) * σ 1 m < 14 * p * m`.
   - `m = 4 * 11^e` with `m' = m - 12` is eliminated via `32 ∣ m'` and `31 * m' < 16 * σ 1 m'`.
   Thus only `n = 4 * 7 ^ e`, `n + 12 = 4 * 7 ^ e`, or `n = 4 * 11 ^ e` (`Odd e`, `3 ≤ e`) survive.
2. **`2 ‖ n` (`H2`):** Peeling the factor `2` yields odd `u = n / 2` with
   `(u + 6).totient = u.totient + 12`, `σ 1 (u + 6) = σ 1 u + 4`, `2 ≤ primeFactorsList.length`
   on both sides, `¬ Squarefree u ∨ ¬ Squarefree (u + 6)`, and
   `u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2`.
3. **`Odd n` with `n.primeFactors.card ≤ 2` (`H3`):** Left-sparse odd case.
4. **`Odd n` with `3 ≤ n.primeFactors.card` (`H4`):** Forces `8 ∣ n.totient`,
   `(n + 12).totient % 8 = 4`, `¬ Squarefree n`, and `(n + 12).primeFactors.card ≤ 2` with
   `n + 12 = p ^ e` (`Odd e`, `3 ≤ e`) or `n + 12 = p ^ a * q ^ b` (`p % 4 = 3`, `q % 4 = 3`).
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1

open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using sigma_one_apply_prime_pow (i := 1) hp

private theorem le_sigma (n : ℕ) (hn : 1 < n) : n + 1 ≤ σ 1 n := by
  rw [sigma_one_apply]
  calc
    n + 1 = ∑ d ∈ ({n, 1} : Finset ℕ), d := by simp [show n ≠ 1 by omega]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by simp, by omega⟩) (by omega)

private theorem sigma_two_pow (c : ℕ) : σ 1 (2 ^ c) = 2 ^ (c + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add 1 (c + 1)
  norm_num at h
  omega

private theorem sigma_prime_pow_mul_pred {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [sigma_one_apply_prime_pow hp, hk]
  have h := geom_sum_mul_add k (e + 1)
  have hk1 : k + 1 - 1 = k := by omega
  rw [hk1]
  linarith

private theorem two_pow_card_dvd_totient {m : ℕ} (ho : Odd m) :
    2 ^ m.primeFactors.card ∣ m.totient := by
  have hm0 : m ≠ 0 := ho.pos.ne'
  have hprod := Nat.totient_mul_prod_primeFactors m
  have hodd_prod : Odd (∏ p ∈ m.primeFactors, p) := by
    have : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).mul
          (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
    exact this _ fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hdvd_rhs : 2 ^ m.primeFactors.card ∣ ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have := Nat.odd_iff.mp hop
    have := hpp.two_le
    omega
  have hdvd_mul : 2 ^ m.primeFactors.card ∣ m.totient * ∏ p ∈ m.primeFactors, p := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hdvd_rhs m
  have hcop : Nat.Coprime (2 ^ m.primeFactors.card) (∏ p ∈ m.primeFactors, p) :=
    hodd_prod.coprime_two_left.pow_left _
  exact hcop.dvd_of_dvd_mul_right hdvd_mul

private theorem odd_prime_of_filter_pos {m : ℕ}
    (h : 1 ≤ (m.primeFactors.filter fun p => p ≠ 2 ∧ Odd (m.factorization p)).card) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m ∧ Odd (m.factorization p) := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h)
  have ⟨hmem, hp2, hodd⟩ := Finset.mem_filter.mp hp
  exact ⟨p, Nat.prime_of_mem_primeFactors hmem, hp2, Nat.dvd_of_mem_primeFactors hmem, hodd⟩

private theorem prime_factor_totient_bound {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    p * n.totient ≤ (p - 1) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl⟩ := hd
    by_cases hm : m = 0
    · simp [hm]
    by_cases hpm : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpm]
      have hmp : 0 < m := Nat.pos_of_ne_zero hm
      have hlt : m < p * m := by nlinarith [Nat.mul_le_mul_right m hp.two_le]
      have h := Nat.mul_le_mul_left p (ih m hlt hpm)
      nlinarith
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm]
      have h := Nat.mul_le_mul_left (p * (p - 1)) m.totient_le
      nlinarith

private theorem odd_cototient_ne_two {u : ℕ} (ho : Odd u) (hu : 3 ≤ u) : u - u.totient ≠ 2 := by
  intro heq
  by_cases hp : u.Prime
  · rw [Nat.totient_prime hp] at heq
    omega
  · let r := u.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ u := Nat.minFac_dvd u
    have hro : Odd r := ho.of_dvd_nat hrd
    have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hro; omega
    let b := u / r
    have hrb : r * b = u := Nat.mul_div_cancel' hrd
    have hle : r ≤ b := Nat.minFac_le_div (by omega) hp
    have hφ := prime_factor_totient_bound hr hrd
    have hr1 : r - 1 + 1 = r := by omega
    have hbu : u.totient + b ≤ u := by
      apply Nat.le_of_mul_le_mul_left (c := r) _ hr.pos
      nlinarith only [hφ, hrb, congrArg (fun z : ℕ => z * u) hr1]
    omega

private theorem odd_pow_mod_eight {p e : ℕ} (hp : p % 8 = 3) (he : Odd e) : p ^ e % 8 = 3 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih,
      Nat.pow_mod p 2 8, hp]

private theorem eight_dvd_totient_of_eight_dvd {m' : ℕ} (hm'0 : 0 < m') (h8 : 8 ∣ m')
    (hodd : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ m') : 8 ∣ m'.totient := by
  set c := m'.factorization 2
  set u' := m' / 2 ^ c
  have hc3 : 3 ≤ c := (Nat.prime_two.pow_dvd_iff_le_factorization hm'0.ne').1 (by simpa using h8)
  have hmul : 2 ^ c * u' = m' := Nat.mul_div_cancel' (Nat.ordProj_dvd m' 2)
  have hcop : (2 ^ c).Coprime u' := (Nat.coprime_ordCompl Nat.prime_two hm'0.ne').pow_left c
  obtain ⟨r, hrp, hr2, hrd⟩ := hodd
  have hrcop : Nat.Coprime r (2 ^ c) :=
    ((Nat.coprime_primes hrp Nat.prime_two).2 hr2).pow_right c
  have hru' : r ∣ u' := hrcop.dvd_of_dvd_mul_left (hmul.symm ▸ hrd)
  have h2r : 2 ∣ r - 1 := by
    have := hrp.eq_two_or_odd.resolve_left hr2
    have := hrp.two_le
    omega
  have h2u : 2 ∣ u'.totient :=
    dvd_trans h2r (by rw [← Nat.totient_prime hrp]; exact Nat.totient_dvd_of_dvd hru')
  have h4c : 4 ∣ (2 ^ c).totient := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    have : 2 ^ 2 ∣ 2 ^ (c - 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  rw [← hmul, Nat.totient_mul hcop]
  exact Nat.mul_dvd_mul h4c h2u

private theorem odd_not_four_dvd_totient_shape {u : ℕ} (ho : Odd u) (hu1 : 1 < u)
    (hnot4 : ¬ 4 ∣ u.totient) :
    ∃ p e : ℕ, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ e ∧ u = p ^ e := by
  have hu0 : u ≠ 0 := ho.pos.ne'
  have hcard_le1 : u.primeFactors.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ u.primeFactors.card := by omega
    have h4 : 4 ∣ u.totient := dvd_trans (pow_dvd_pow 2 h2) (two_pow_card_dvd_totient ho)
    exact hnot4 h4
  have hcard_pos : 1 ≤ u.primeFactors.card := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
    exact Finset.one_le_card.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hu0⟩⟩
  obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp (by omega : u.primeFactors.card = 1)
  have hpm : p ∈ u.primeFactors := by simp [hpf]
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hpd := Nat.dvd_of_mem_primeFactors hpm
  have hprod := Nat.prod_primeFactors_pow_factorization hu0
  rw [hpf, Finset.prod_singleton] at hprod
  set e := u.factorization p
  have he1 : 1 ≤ e := hpp.factorization_pos_of_dvd hu0 hpd
  have hop := ho.of_dvd_nat hpd
  have hp_odd := Nat.odd_iff.mp hop
  have hp4 : p % 4 = 3 := by
    by_contra hne
    have h4p : 4 ∣ p - 1 := by have := hpp.two_le; omega
    have h4u : 4 ∣ u.totient :=
      dvd_trans h4p (by rw [← Nat.totient_prime hpp]; exact Nat.totient_dvd_of_dvd hpd)
    exact hnot4 h4u
  exact ⟨p, e, hpp, hp4, he1, hprod⟩

set_option maxHeartbeats 800000 in
private theorem four_dvd_core {m m' : ℕ} (_hm0 : 0 < m) (hm'0 : 0 < m')
    (hm4 : m % 8 = 4) (h8m' : 8 ∣ m')
    (hgap : m' = m + 12 ∨ m = m' + 12)
    (hφ : m.totient + m' = m'.totient + m)
    (hσ : σ 1 m + m' = σ 1 m' + m)
    (hfilt_m : 1 ≤ (m.primeFactors.filter fun p => p ≠ 2 ∧ Odd (m.factorization p)).card)
    (hfilt_m' : 1 ≤ (m'.primeFactors.filter fun p => p ≠ 2 ∧ Odd (m'.factorization p)).card) :
    ∃ e : ℕ, Odd e ∧ 3 ≤ e ∧
      (m = 4 * 7 ^ e ∨ (m = 4 * 11 ^ e ∧ m' = m + 12)) := by
  obtain ⟨r, hrp, hr2, hrd, -⟩ := odd_prime_of_filter_pos hfilt_m'
  have h8φ' : 8 ∣ m'.totient := eight_dvd_totient_of_eight_dvd hm'0 h8m' ⟨r, hrp, hr2, hrd⟩
  have hnot8φ : ¬ 8 ∣ m.totient := by omega
  set u := m / 4
  have hm_eq : m = 4 * u := by omega
  have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
  have hcop4u : Nat.Coprime 4 u := by
    have : Nat.Coprime (2 ^ 2) u := hu_odd.coprime_two_left.pow_left 2
    simpa using this
  have hφm : m.totient = 2 * u.totient := by
    rw [hm_eq, Nat.totient_mul hcop4u]
    have : Nat.totient 4 = 2 := by decide
    rw [this]
  have hnot4φu : ¬ 4 ∣ u.totient := by omega
  obtain ⟨p0, hp0, hp02, hp0d, hp0odd⟩ := odd_prime_of_filter_pos hfilt_m
  have hp0u : p0 ∣ u := by
    have hcop : Nat.Coprime p0 4 := by
      have : Nat.Coprime p0 (2 ^ 2) := ((Nat.coprime_primes hp0 Nat.prime_two).2 hp02).pow_right 2
      simpa using this
    exact hcop.dvd_of_dvd_mul_left (hm_eq ▸ hp0d)
  have hu1 : 1 < u := lt_of_lt_of_le hp0.one_lt (Nat.le_of_dvd hu_odd.pos hp0u)
  obtain ⟨p, e, hpp, hp4, he1, hu_eq⟩ := odd_not_four_dvd_totient_shape hu_odd hu1 hnot4φu
  have hp2 : p ≠ 2 := by omega
  have hp0eq : p0 = p := by
    rw [hu_eq] at hp0u
    exact (Nat.prime_dvd_prime_iff_eq hp0 hpp).mp (hp0.dvd_of_dvd_pow hp0u)
  have he_odd : Odd e := by
    have hm_fac : m.factorization p = e := by
      rw [hm_eq, hu_eq, Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0) (pow_ne_zero e hpp.ne_zero),
        Finsupp.add_apply, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow,
        Finsupp.single_eq_of_ne hp2, zero_add, Nat.factorization_pow_self hpp]
    rw [hp0eq] at hp0odd
    rwa [hm_fac] at hp0odd
  have hm_pe : m = 4 * p ^ e := by rw [hm_eq, hu_eq]
  -- Decompose m' = 2^c * u' with c ≥ 3, Odd u', 3 ≤ u'.
  set c := m'.factorization 2
  set u' := m' / 2 ^ c
  have hc3 : 3 ≤ c := (Nat.prime_two.pow_dvd_iff_le_factorization hm'0.ne').1 (by simpa using h8m')
  have hm'_eq : 2 ^ c * u' = m' := Nat.mul_div_cancel' (Nat.ordProj_dvd m' 2)
  have hcop_cu' : (2 ^ c).Coprime u' := (Nat.coprime_ordCompl Nat.prime_two hm'0.ne').pow_left c
  have hu'_odd : Odd u' := by
    have hnot2 : ¬ 2 ∣ u' := fun h =>
      Nat.prime_two.not_dvd_one (Nat.dvd_gcd dvd_rfl h |>.trans
        (by rw [Nat.coprime_ordCompl Nat.prime_two hm'0.ne']))
    rw [Nat.odd_iff]; omega
  have hru' : r ∣ u' :=
    (((Nat.coprime_primes hrp Nat.prime_two).2 hr2).pow_right c).dvd_of_dvd_mul_left (hm'_eq.symm ▸ hrd)
  have hu'3 : 3 ≤ u' := by
    have hr3 : 3 ≤ r := by have := hrp.two_le; have := hrp.eq_two_or_odd.resolve_left hr2; omega
    exact le_trans hr3 (Nat.le_of_dvd hu'_odd.pos hru')
  have hφm' : m'.totient = 2 ^ (c - 1) * u'.totient := by
    rw [← hm'_eq, Nat.totient_mul hcop_cu', Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have h2φm' : 2 * m'.totient = 2 ^ c * u'.totient := by
    rw [hφm', ← mul_assoc, ← pow_succ', show c - 1 + 1 = c by omega]
  have hφm_pe : m.totient = 2 * (p ^ (e - 1) * (p - 1)) := by
    rw [hφm, hu_eq, Nat.totient_prime_pow hpp (by omega)]
  -- Step 1: eliminate e = 1.
  have he3 : 3 ≤ e := by
    by_contra hlt
    have he_eq1 : e = 1 := by obtain ⟨k, hk⟩ := he_odd; omega
    have h2φm : 2 * m.totient + 4 = m := by
      rw [hφm_pe, hm_pe, he_eq1]; simp; have := hpp.two_le; omega
    have hφu'_lt : u'.totient < u' := Nat.totient_lt u' (by omega)
    rcases hgap with hplus | hminus
    · have : 2 * m'.totient = m' + 8 := by omega
      have hle : 2 * m'.totient ≤ m' := by
        rw [h2φm', ← hm'_eq]; exact Nat.mul_le_mul_left _ hφu'_lt.le
      omega
    · have hdiff : 2 ^ c * (u' - u'.totient) = 16 := by
        have h1 : m' = 2 * m'.totient + 16 := by omega
        rw [h2φm', ← hm'_eq] at h1
        have h2 : 2 ^ c * (u' - u'.totient) + 2 ^ c * u'.totient = 2 ^ c * u' := by
          rw [← mul_add, Nat.sub_add_cancel hφu'_lt.le]
        omega
      have hc_le4 : c ≤ 4 := by
        by_contra hgt
        have h32 : 32 ≤ 2 ^ c :=
          le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
        have hpos : 1 ≤ u' - u'.totient := by omega
        nlinarith
      interval_cases hc_val : c
      · have : u' - u'.totient = 2 := by norm_num at hdiff; omega
        exact odd_cototient_ne_two hu'_odd hu'3 this
      · have hcot1 : u' - u'.totient = 1 := by norm_num at hdiff; omega
        have hu'_prime : u'.Prime := (Nat.totient_eq_iff_prime (by omega)).mp (by omega)
        have hm'16 : m' = 16 * u' := by rw [← hm'_eq]; ring
        have hp_eq : p = 4 * u' + 3 := by
          rw [hm_pe, he_eq1, pow_one, hm'16] at hminus; omega
        have hσm : σ 1 m = 7 * (p + 1) := by
          rw [hm_pe, he_eq1, pow_one,
            isMultiplicative_sigma.map_mul_of_coprime (by simpa [hu_eq, he_eq1] using hcop4u),
            show σ 1 4 = 7 by decide, sigma_prime hpp]
        have hσm' : σ 1 m' = 31 * (u' + 1) := by
          rw [hm'16, isMultiplicative_sigma.map_mul_of_coprime (by simpa using hcop_cu'),
            show σ 1 16 = 31 by decide, sigma_prime hu'_prime]
        omega
  -- Step 2: eliminate p = 3.
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    have h3φm : 3 * m.totient = m := by
      rw [hφm_pe, hm_pe]
      have hpow : 3 * 3 ^ (e - 1) = 3 ^ e := by
        rw [← pow_succ', show e - 1 + 1 = e by omega]
      linarith
    have h9m : 9 ∣ m := by
      rw [hm_pe]
      exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 3) (Nat.pow_dvd_pow 3 he3)) 4
    have h3m' : 3 ∣ m' := by
      have h3m : 3 ∣ m := dvd_trans (by decide : 3 ∣ 9) h9m
      obtain ⟨km, hkm⟩ := h3m
      rcases hgap with hplus | hminus
      · exact ⟨km + 4, by omega⟩
      · exact ⟨km - 4, by omega⟩
    have hnot9m' : ¬ 9 ∣ m' := by
      intro h9m'
      obtain ⟨km, hkm⟩ := h9m
      obtain ⟨km', hkm'⟩ := h9m'
      rcases hgap with hplus | hminus <;> omega
    have h3u' : 3 ∣ u' :=
      (((Nat.coprime_primes Nat.prime_three Nat.prime_two).2 (by decide)).pow_right c).dvd_of_dvd_mul_left
        (hm'_eq.symm ▸ h3m')
    obtain ⟨v, hv⟩ := h3u'
    have hnot3v : ¬ 3 ∣ v := by
      intro h3v
      obtain ⟨w, rfl⟩ := h3v
      apply hnot9m'
      rw [← hm'_eq, hv]
      exact ⟨2 ^ c * w, by ring⟩
    have hcop3v : Nat.Coprime 3 v := (Nat.prime_three.coprime_iff_not_dvd).2 hnot3v
    have hφu' : u'.totient = 2 * v.totient := by
      rw [hv, Nat.totient_mul hcop3v, show Nat.totient 3 = 2 by decide]
    have h3φm' : 3 * m'.totient = 3 * 2 ^ c * v.totient := by
      rw [hφm', hφu']
      have h2c : 2 ^ (c - 1) * 2 = 2 ^ c := by rw [← pow_succ, show c - 1 + 1 = c by omega]
      calc 3 * (2 ^ (c - 1) * (2 * v.totient))
          = 3 * (2 ^ (c - 1) * 2) * v.totient := by ring
        _ = 3 * 2 ^ c * v.totient := by rw [h2c]
    have hm'_v : m' = 3 * 2 ^ c * v := by rw [← hm'_eq, hv]; ring
    rcases hgap with hplus | hminus
    · have : 3 * m'.totient = m' + 24 := by omega
      have hle : 3 * m'.totient ≤ m' := by
        rw [h3φm', hm'_v]; exact Nat.mul_le_mul_left _ v.totient_le
      omega
    · have h3mod : 3 ^ e % 8 = 3 := odd_pow_mod_eight (by decide) he_odd
      have h32 : 32 ∣ m' := by rw [hm_pe] at hminus; omega
      have hc5 : 5 ≤ c :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hm'0.ne').1 (by simpa using h32)
      have hdiff : 3 * 2 ^ c * (v - v.totient) = 24 := by
        have h1 : m' = 3 * m'.totient + 24 := by omega
        rw [h3φm', hm'_v] at h1
        have h2 : 3 * 2 ^ c * (v - v.totient) + 3 * 2 ^ c * v.totient = 3 * 2 ^ c * v := by
          rw [← mul_add, Nat.sub_add_cancel v.totient_le]
        omega
      have h2c32 : 32 ≤ 2 ^ c :=
        le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hc5)
      have hv_pos : 1 ≤ v - v.totient := by
        by_contra h0
        have : v - v.totient = 0 := by omega
        rw [this, mul_zero] at hdiff; omega
      nlinarith only [hdiff, h2c32, hv_pos]
  -- Step 3: σ bounds to eliminate all p ≥ 19 and p = 11 with m = m' + 12.
  have hσm'_eq : σ 1 m' = (2 ^ (c + 1) - 1) * σ 1 u' := by
    rw [← hm'_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_cu', sigma_two_pow c]
  have hσu'_gt : u' < σ 1 u' := by have := le_sigma u' (by omega); omega
  have h15m' : 15 * m' < 8 * σ 1 m' := by
    have h2c8 : 8 ≤ 2 ^ c :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hc3)
    have hpow : 15 * 2 ^ c ≤ 8 * (2 ^ (c + 1) - 1) := by
      have : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
      omega
    have h1 : 15 * (2 ^ c * u') ≤ 8 * (2 ^ (c + 1) - 1) * u' := by
      calc 15 * (2 ^ c * u') = (15 * 2 ^ c) * u' := by ring
        _ ≤ (8 * (2 ^ (c + 1) - 1)) * u' := Nat.mul_le_mul_right u' hpow
    have h2 : 8 * (2 ^ (c + 1) - 1) * u' < 8 * (2 ^ (c + 1) - 1) * σ 1 u' :=
      Nat.mul_lt_mul_of_pos_left hσu'_gt (by omega)
    rw [hσm'_eq, ← hm'_eq]; linarith only [h1, h2]
  have hσm_ub : 8 * (p - 1) * σ 1 m < 14 * p * m := by
    have hσm_eq : σ 1 m = 7 * σ 1 (p ^ e) := by
      rw [hm_pe, isMultiplicative_sigma.map_mul_of_coprime (by simpa [hu_eq] using hcop4u),
        show σ 1 4 = 7 by decide]
    have hgeom := sigma_prime_pow_mul_pred hpp e
    have hpow : p ^ (e + 1) = p * p ^ e := by rw [pow_succ]; ring
    rw [hσm_eq, hm_pe]
    nlinarith only [hgeom, hpow]
  have hp_lt19 : p < 19 := by
    by_contra hge19
    have hp19 : 19 ≤ p := by omega
    have hcomb : 15 * (p - 1) * (m - 12) < 14 * p * m + 96 * (p - 1) := by
      have h1 : 15 * (p - 1) * (m - 12) ≤ 15 * (p - 1) * m' :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 15 * (p - 1) * m' < 8 * (p - 1) * σ 1 m' := by
        have := Nat.mul_lt_mul_of_pos_left h15m' (by omega : 0 < p - 1)
        linarith only [this]
      have h3 : 8 * (p - 1) * σ 1 m' ≤ 8 * (p - 1) * (σ 1 m + 12) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith only [h1, h2, h3, hσm_ub]
    have hm_ge : 4 * p ^ 3 ≤ m := by
      rw [hm_pe]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hpp.pos he3)
    have hp3_ge : 19 * 19 * p ≤ p ^ 3 := by
      have hsq : 19 * 19 ≤ p * p := Nat.mul_le_mul hp19 hp19
      have := Nat.mul_le_mul_right p hsq
      nlinarith only [this]
    have hm12 : 12 ≤ m := by
      have : 4 * 19 ^ 3 ≤ 4 * p ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp19 3)
      omega
    zify [show 1 ≤ p by omega, hm12] at hcomb hm_ge hp19 hp3_ge
    nlinarith only [hcomb, hm_ge, hp19, hp3_ge]
  have hp_7_or_11 : p = 7 ∨ p = 11 := by
    have hp2' := hpp.two_le
    have : p = 7 ∨ p = 11 ∨ p = 15 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hpp (by decide)
  rcases hp_7_or_11 with rfl | rfl
  · exact ⟨e, he_odd, he3, Or.inl hm_pe⟩
  · -- For p = 11, eliminate m = m' + 12.
    rcases hgap with hplus | hminus
    · exact ⟨e, he_odd, he3, Or.inr ⟨hm_pe, hplus⟩⟩
    · exfalso
      have h11mod : 11 ^ e % 8 = 3 := odd_pow_mod_eight (by decide) he_odd
      have h32 : 32 ∣ m' := by rw [hm_pe] at hminus; omega
      have hc4 : 4 ≤ c :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hm'0.ne').1 (by
          exact dvd_trans (by decide : 16 ∣ 32) h32)
      have h31m' : 31 * m' < 16 * σ 1 m' := by
        have h2c16 : 16 ≤ 2 ^ c :=
          le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hc4)
        have hpow : 31 * 2 ^ c ≤ 16 * (2 ^ (c + 1) - 1) := by
          have : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
          omega
        have h1 : 31 * (2 ^ c * u') ≤ 16 * (2 ^ (c + 1) - 1) * u' := by
          calc 31 * (2 ^ c * u') = (31 * 2 ^ c) * u' := by ring
            _ ≤ (16 * (2 ^ (c + 1) - 1)) * u' := Nat.mul_le_mul_right u' hpow
        have h2 : 16 * (2 ^ (c + 1) - 1) * u' < 16 * (2 ^ (c + 1) - 1) * σ 1 u' :=
          Nat.mul_lt_mul_of_pos_left hσu'_gt (by omega)
        rw [hσm'_eq, ← hm'_eq]; linarith only [h1, h2]
      have hm_ge : 5324 ≤ m := by
        rw [hm_pe]
        have := Nat.pow_le_pow_right (by decide : 0 < 11) he3
        have : 1331 ≤ 11 ^ e := by norm_num at this; exact this
        omega
      have hσ_lt : σ 1 m' < σ 1 m := by omega
      have h310 : 310 * m' < 160 * σ 1 m := by linarith only [h31m', hσ_lt]
      have h308 : 160 * σ 1 m < 308 * m := by
        norm_num at hσm_ub; linarith only [hσm_ub]
      linarith only [h310, h308, hm_ge, hminus]

private theorem odd_two_prime_mod4_three {m : ℕ} (ho : Odd m) (hlen : 3 ≤ m.primeFactorsList.length)
    (hnot8 : ¬ 8 ∣ m.totient)
    (hfilt : 1 ≤ (m.primeFactors.filter fun p => p ≠ 2 ∧ Odd (m.factorization p)).card) :
    (∃ p e : ℕ, p.Prime ∧ Odd p ∧ Odd e ∧ 3 ≤ e ∧ m = p ^ e) ∨
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧
      1 ≤ a ∧ 1 ≤ b ∧ 3 ≤ a + b ∧ m = p ^ a * q ^ b) := by
  have hm0 : m ≠ 0 := ho.pos.ne'
  have hcard_le2 : m.primeFactors.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ m.primeFactors.card := by omega
    exact hnot8 (dvd_trans (pow_dvd_pow 2 h3) (two_pow_card_dvd_totient ho))
  have hcard_pos : 1 ≤ m.primeFactors.card := by
    obtain ⟨p, hp, _, hpd, _⟩ := odd_prime_of_filter_pos hfilt
    exact Finset.one_le_card.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩⟩
  have hprod := Nat.prod_primeFactors_pow_factorization hm0
  by_cases hc1 : m.primeFactors.card = 1
  · obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp hc1
    have hpm : p ∈ m.primeFactors := by simp [hpf]
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hop := ho.of_dvd_nat hpd
    rw [hpf, Finset.prod_singleton] at hprod
    set e := m.factorization p
    have he_len : e = m.primeFactorsList.length := by
      rw [hprod, hpp.primeFactorsList_pow, List.length_replicate]
    obtain ⟨p0, hp0, _, hp0d, hp0odd⟩ := odd_prime_of_filter_pos hfilt
    have hp0m : p0 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp0, hp0d, hm0⟩
    have hp0eq : p0 = p := Finset.mem_singleton.mp (hpf ▸ hp0m)
    rw [hp0eq] at hp0odd
    exact Or.inl ⟨p, e, hpp, hop, hp0odd, by omega, hprod⟩
  · have hc2 : m.primeFactors.card = 2 := by omega
    obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hc2
    have hpm : p ∈ m.primeFactors := by simp [hpf]
    have hqm : q ∈ m.primeFactors := by simp [hpf]
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hqd := Nat.dvd_of_mem_primeFactors hqm
    have hop := ho.of_dvd_nat hpd
    have hoq := ho.of_dvd_nat hqd
    set a := m.factorization p
    set b := m.factorization q
    have ha1 : 1 ≤ a := hpp.factorization_pos_of_dvd hm0 hpd
    have hb1 : 1 ≤ b := hqp.factorization_pos_of_dvd hm0 hqd
    rw [hpf, Finset.prod_pair hpq] at hprod
    have hlen' := (Nat.perm_primeFactorsList_mul (pow_ne_zero a hpp.ne_zero)
      (pow_ne_zero b hqp.ne_zero)).length_eq
    rw [← hprod, hpp.primeFactorsList_pow, hqp.primeFactorsList_pow,
      List.length_append, List.length_replicate, List.length_replicate] at hlen'
    have hcop : (p ^ a).Coprime (q ^ b) := ((Nat.coprime_primes hpp hqp).2 hpq).pow a b
    have hφm : m.totient = (p ^ (a - 1) * (p - 1)) * (q ^ (b - 1) * (q - 1)) := by
      rw [hprod, Nat.totient_mul hcop, Nat.totient_prime_pow hpp ha1, Nat.totient_prime_pow hqp hb1]
    have hp_odd := Nat.odd_iff.mp hop
    have hq_odd := Nat.odd_iff.mp hoq
    have hp4 : p % 4 = 3 := by
      by_contra hne
      have h4 : 4 ∣ p - 1 := by have := hpp.two_le; omega
      have h2 : 2 ∣ q - 1 := by have := hqp.two_le; omega
      exact hnot8 (hφm ▸ mul_dvd_mul (dvd_mul_of_dvd_right h4 _) (dvd_mul_of_dvd_right h2 _))
    have hq4 : q % 4 = 3 := by
      by_contra hne
      have h2 : 2 ∣ p - 1 := by have := hpp.two_le; omega
      have h4 : 4 ∣ q - 1 := by have := hqp.two_le; omega
      exact hnot8 (hφm ▸ mul_dvd_mul (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h4 _))
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact Or.inr ⟨p, q, a, b, hpp, hqp, hlt, hp4, hq4, ha1, hb1, by omega, hprod⟩
    · exact Or.inr ⟨q, p, b, a, hqp, hpp, hgt, hq4, hp4, hb1, ha1, by omega,
        by rw [mul_comm, ← hprod]⟩

/-- `4 ∣ n` residual: the only surviving `4 ∣ n` candidates are `n = 4 * 7 ^ e`,
`n + 12 = 4 * 7 ^ e`, or `n = 4 * 11 ^ e` with `Odd e` and `3 ≤ e`. -/
def H1 : Prop :=
  ∀ n e : ℕ, A n → Odd e → 3 ≤ e →
    (n = 4 * 7 ^ e ∨ n + 12 = 4 * 7 ^ e ∨ n = 4 * 11 ^ e) → False

/-- `2 ‖ n` case: peeling the single factor `2` yields odd `u = n / 2` satisfying the shifted
totient/sigma equations `(u + 6).totient = u.totient + 12` and `σ 1 (u + 6) = σ 1 u + 4`,
with at least two prime factors (with multiplicity) on each side, not both squarefree,
1 or 2 odd-exponent primes on `u`, at least one on `u + 6`, and at most 2 distinct prime
factors on at least one side. -/
def H2 : Prop :=
  ∀ u : ℕ, Odd u → 1 < u →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    2 ≤ u.primeFactorsList.length →
    2 ≤ (u + 6).primeFactorsList.length →
    (¬ Squarefree u ∨ ¬ Squarefree (u + 6)) →
    1 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (u.primeFactors.filter fun p => Odd (u.factorization p)).card ≤ 2 →
    1 ≤ ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card →
    (u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2) →
    False

/-- Odd case with `n.primeFactors.card ≤ 2`: `n` has at most two distinct odd prime factors
and at least three prime factors with multiplicity on each side. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → A n →
    n.primeFactors.card ≤ 2 →
    3 ≤ n.primeFactorsList.length →
    3 ≤ (n + 12).primeFactorsList.length →
    (¬ Squarefree n ∨ ¬ Squarefree (n + 12)) →
    1 ≤ (n.primeFactors.filter fun p => Odd (n.factorization p)).card →
    1 ≤ ((n + 12).primeFactors.filter fun p => Odd ((n + 12).factorization p)).card →
    False

/-- Odd case with `3 ≤ n.primeFactors.card`: forces `8 ∣ n.totient`, `(n + 12).totient % 8 = 4`,
`¬ Squarefree n`, and explicit 1- or 2-prime shape on `n + 12` (with primes `≡ 3 mod 4` in the
two-prime case). -/
def H4 : Prop :=
  ∀ n : ℕ, Odd n → A n →
    3 ≤ n.primeFactors.card →
    ¬ Squarefree n →
    8 ∣ n.totient →
    (n + 12).totient % 8 = 4 →
    1 ≤ (n.primeFactors.filter fun p => Odd (n.factorization p)).card →
    (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 2 →
    ((∃ p e : ℕ, p.Prime ∧ Odd p ∧ Odd e ∧ 3 ≤ e ∧ n + 12 = p ^ e) ∨
     (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧
       1 ≤ a ∧ 1 ≤ b ∧ 3 ≤ a + b ∧ n + 12 = p ^ a * q ^ b)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.H1 := by
  intro h1 h2 h3 h4 n hA hlen1 hlen2 hrep hfilt1_ge hfilt1_le hfilt2_ge
  have ⟨_, hn1, hφ, hσ⟩ := hA
  by_cases h4n : 4 ∣ n
  · -- Case 1: 4 ∣ n.
    have h8 : n % 8 = 4 ∨ 8 ∣ n := by omega
    rcases h8 with hn4 | h8n
    · have h8n12 : 8 ∣ n + 12 := by omega
      obtain ⟨e, he_odd, he3, hshape⟩ :=
        four_dvd_core (by omega) (by omega) hn4 h8n12 (Or.inl rfl) (by omega) (by omega)
          hfilt1_ge hfilt2_ge
      rcases hshape with h7 | ⟨h11, _⟩
      · exact h1 n e hA he_odd he3 (Or.inl h7)
      · exact h1 n e hA he_odd he3 (Or.inr (Or.inr h11))
    · have hn12_4 : (n + 12) % 8 = 4 := by omega
      obtain ⟨e, he_odd, he3, hshape⟩ :=
        four_dvd_core (by omega) (by omega) hn12_4 h8n (Or.inr rfl) (by omega) (by omega)
          hfilt2_ge hfilt1_ge
      rcases hshape with h7 | ⟨_, hplus⟩
      · exact h1 n e hA he_odd he3 (Or.inr (Or.inl h7))
      · omega
  · by_cases h2n : 2 ∣ n
    · -- Case 2: 2 ‖ n.
      set u := n / 2
      have hn_eq : n = 2 * u := by omega
      have hn12_eq : n + 12 = 2 * (u + 6) := by omega
      have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
      have hu6_odd : Odd (u + 6) := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hu_odd; omega
      have hu0 : u ≠ 0 := hu_odd.pos.ne'
      have hu6_0 : u + 6 ≠ 0 := hu6_odd.pos.ne'
      have hcop1 : Nat.Coprime 2 u := hu_odd.coprime_two_left
      have hcop2 : Nat.Coprime 2 (u + 6) := hu6_odd.coprime_two_left
      have hφu : (u + 6).totient = u.totient + 12 := by
        rw [hn12_eq, hn_eq, Nat.totient_two_mul_of_odd hu6_odd, Nat.totient_two_mul_of_odd hu_odd] at hφ
        exact hφ
      have hσu : σ 1 (u + 6) = σ 1 u + 4 := by
        rw [hn12_eq, hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop2,
          isMultiplicative_sigma.map_mul_of_coprime hcop1, show σ 1 2 = 3 by decide] at hσ
        omega
      have hlen_u : 2 ≤ u.primeFactorsList.length := by
        have hp := (Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) hu0).length_eq
        rw [← hn_eq, Nat.primeFactorsList_prime Nat.prime_two, List.length_append,
          List.length_singleton] at hp
        omega
      have hlen_u6 : 2 ≤ (u + 6).primeFactorsList.length := by
        have hp := (Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) hu6_0).length_eq
        rw [← hn12_eq, Nat.primeFactorsList_prime Nat.prime_two, List.length_append,
          List.length_singleton] at hp
        omega
      have hu1 : 1 < u := by
        by_contra hle
        have hu_eq1 : u = 1 := by omega
        rw [hu_eq1] at hlen_u; simp at hlen_u
      have hrep_u : ¬ Squarefree u ∨ ¬ Squarefree (u + 6) := by
        rcases hrep with hns | hns
        · left; intro hs
          exact hns (hn_eq ▸ (Nat.squarefree_mul hcop1).mpr ⟨Nat.prime_two.squarefree, hs⟩)
        · right; intro hs
          exact hns (hn12_eq ▸ (Nat.squarefree_mul hcop2).mpr ⟨Nat.prime_two.squarefree, hs⟩)
      have hfilt_eq : ∀ x : ℕ, Odd x →
          ((2 * x).primeFactors.filter fun p => p ≠ 2 ∧ Odd ((2 * x).factorization p)) =
            (x.primeFactors.filter fun p => Odd (x.factorization p)) := by
        intro x hx
        have hx0 : x ≠ 0 := hx.pos.ne'
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
        constructor
        · rintro ⟨⟨hp, hpd, -⟩, hp2, hodd⟩
          have hpx : p ∣ x := ((Nat.coprime_primes hp Nat.prime_two).2 hp2).dvd_of_dvd_mul_left hpd
          have hfac : (2 * x).factorization p = x.factorization p := by
            rw [Nat.factorization_mul (by decide) hx0, Finsupp.add_apply,
              Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, zero_add]
          exact ⟨⟨hp, hpx, hx0⟩, hfac ▸ hodd⟩
        · rintro ⟨⟨hp, hpx, -⟩, hodd⟩
          have hp2 : p ≠ 2 := by
            rintro rfl; exact hx.not_two_dvd_nat hpx
          have hfac : (2 * x).factorization p = x.factorization p := by
            rw [Nat.factorization_mul (by decide) hx0, Finsupp.add_apply,
              Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, zero_add]
          exact ⟨⟨hp, dvd_mul_of_dvd_right hpx 2, by omega⟩, hp2, hfac.symm ▸ hodd⟩
      rw [hn_eq, hfilt_eq u hu_odd] at hfilt1_ge hfilt1_le
      rw [hn12_eq, hfilt_eq (u + 6) hu6_odd] at hfilt2_ge
      have hcard_le2 : u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2 := by
        by_contra! hgt
        have h8u : 8 ∣ u.totient :=
          dvd_trans (pow_dvd_pow 2 (by omega : 3 ≤ u.primeFactors.card)) (two_pow_card_dvd_totient hu_odd)
        have h8u6 : 8 ∣ (u + 6).totient :=
          dvd_trans (pow_dvd_pow 2 (by omega : 3 ≤ (u + 6).primeFactors.card))
            (two_pow_card_dvd_totient hu6_odd)
        omega
      exact h2 u hu_odd hu1 hφu hσu hlen_u hlen_u6 hrep_u hfilt1_ge hfilt1_le hfilt2_ge hcard_le2
    · -- Case 3: Odd n.
      have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
      have hn12_odd : Odd (n + 12) := by rw [Nat.odd_iff]; omega
      have hfilt_odd : ∀ x : ℕ, Odd x →
          (x.primeFactors.filter fun p => p ≠ 2 ∧ Odd (x.factorization p)) =
            (x.primeFactors.filter fun p => Odd (x.factorization p)) := by
        intro x hx
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hp, _, hodd⟩; exact ⟨hp, hodd⟩
        · rintro ⟨hp, hodd⟩
          have hp2 : p ≠ 2 := by
            rintro rfl; exact hx.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
          exact ⟨hp, hp2, hodd⟩
      have hfilt1_ge' : 1 ≤ (n.primeFactors.filter fun p => Odd (n.factorization p)).card := by
        rwa [← hfilt_odd n hn_odd]
      have hfilt1_le' : (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 2 := by
        rwa [← hfilt_odd n hn_odd]
      have hfilt2_ge' : 1 ≤ ((n + 12).primeFactors.filter fun p => Odd ((n + 12).factorization p)).card := by
        rwa [← hfilt_odd (n + 12) hn12_odd]
      by_cases hcard : n.primeFactors.card ≤ 2
      · exact h3 n hn_odd hA hcard hlen1 hlen2 hrep hfilt1_ge' hfilt2_ge'
      · have hcard3 : 3 ≤ n.primeFactors.card := by omega
        have h8φ : 8 ∣ n.totient :=
          dvd_trans (pow_dvd_pow 2 hcard3) (two_pow_card_dvd_totient hn_odd)
        have hφ12_mod : (n + 12).totient % 8 = 4 := by omega
        have hnot8_12 : ¬ 8 ∣ (n + 12).totient := by omega
        have hnsq_n : ¬ Squarefree n := by
          intro hsq
          have hall : (n.primeFactors.filter fun p => Odd (n.factorization p)) = n.primeFactors := by
            apply Finset.filter_eq_self.mpr
            intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            have hpos := hpp.factorization_pos_of_dvd hn_odd.pos.ne' hpd
            have hle1 := hsq.natFactorization_le_one p
            have h1 : n.factorization p = 1 := by omega
            exact h1 ▸ odd_one
          rw [hall] at hfilt1_le'
          omega
        have hshape := odd_two_prime_mod4_three hn12_odd hlen2 hnot8_12 hfilt2_ge
        exact h4 n hn_odd hA hcard3 hnsq_n h8φ hφ12_mod hfilt1_ge' hfilt1_le' hshape

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1
