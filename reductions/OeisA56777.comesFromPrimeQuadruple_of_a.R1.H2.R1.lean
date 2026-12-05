import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1 of step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2
-- Credit: @galkatz373

/-!
# Elimination of `4 ∣ n` and exact 2-adic parametric classification for OeisA56777.R1.H2

For any counterexample `n` satisfying `OeisA56777.R1.H2`, `n` has at least three distinct odd prime
factors with odd exponents, which unconditionally forces both `8 ∣ n.totient` and `8 ∣ σ 1 n`, and
hence `(n + 12).totient % 8 = 4` and `σ 1 (n + 12) % 8 = 4`.

1. **Complete elimination of `4 ∣ n`:** `8 ∣ (n + 12)` is impossible (it would force
   `8 ∣ (n + 12).totient`), so `8 ∣ n` and `(n + 12) % 8 = 4`. Our 4-divisible collapse forces
   `n + 12 = 4 * p ^ e` (`p % 4 = 3`, `Odd e`), eliminates `e = 1`, `p = 3`, all `p ≥ 19`, and
   `p = 11` (since `n + 12 > n`), leaving only `n + 12 = 4 * 7 ^ e` (`Odd e`). Then
   `8 = 1 + 7 ∣ σ 1 (7 ^ e) ∣ σ 1 (n + 12)` contradicts `σ 1 (n + 12) % 8 = 4`.
2. **Exact classification of odd `m` with `m.totient % 8 = 4` and `σ 1 m % 8 = 4`:**
   - Either `m = p ^ e` with `p % 8 = 5` and `e % 8 = 3` (`3 ≤ e`), or
   - `m = r ^ (2 * j) * s ^ d` with distinct primes `r % 4 = 3`, `s % 8 = 3`, `1 ≤ j`, `d % 4 = 1`.
3. Applying this classification to `2 ‖ n` (`u = n / 2`, `m = u + 6`) yields `H1` and `H2`;
   applying it to `Odd n` (`m = n + 12`) yields `H3` and `H4`.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1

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

private theorem two_pow_odd_primes_dvd_totient {m : ℕ} (_hm : m ≠ 0) :
    2 ^ (m.primeFactors.filter fun p => p ≠ 2).card ∣ m.totient := by
  let S := m.primeFactors.filter fun p => p ≠ 2
  have hprod := Nat.totient_mul_prod_primeFactors m
  have hsub : S ⊆ m.primeFactors := Finset.filter_subset _ _
  have hdvd_S : 2 ^ S.card ∣ ∏ p ∈ S, (p - 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have ⟨hmem, hp2⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have := hpp.eq_two_or_odd.resolve_left hp2
    have := hpp.two_le
    omega
  have hdvd_rhs : 2 ^ S.card ∣ ∏ p ∈ m.primeFactors, (p - 1) :=
    dvd_trans hdvd_S (Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p - 1) hsub)
  have hdvd_mul : 2 ^ S.card ∣ m.totient * ∏ p ∈ m.primeFactors, p := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hdvd_rhs m
  -- Peel any factor of 2 from ∏ p ∈ m.primeFactors, p: at most one factor (p = 2), while 2 ∣ m!
  by_cases h2 : 2 ∈ m.primeFactors
  · have hodd_erase : Odd (∏ p ∈ m.primeFactors.erase 2, p) := by
      have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≠ 2) → Odd (∏ p ∈ s, p) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ⟨hap, ha2⟩ := hs a (Finset.mem_insert_self a s)
          exact (hap.eq_two_or_odd'.resolve_left ha2).mul
            (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
      exact this _ fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩
    have hmul_prod : ∏ p ∈ m.primeFactors, p = 2 * ∏ p ∈ m.primeFactors.erase 2, p :=
      (Finset.mul_prod_erase m.primeFactors id h2).symm
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors h2
    obtain ⟨m2, hm2⟩ := h2m
    have hdvd_half : 2 ^ S.card ∣ m.totient * ∏ p ∈ m.primeFactors.erase 2, p := by
      have h1 : 2 * (m.totient * ∏ p ∈ m.primeFactors.erase 2, p) =
          2 * (m2 * ∏ p ∈ m.primeFactors, (p - 1)) := by
        calc 2 * (m.totient * ∏ p ∈ m.primeFactors.erase 2, p)
            = m.totient * (2 * ∏ p ∈ m.primeFactors.erase 2, p) := by ring
          _ = m.totient * ∏ p ∈ m.primeFactors, p := by rw [← hmul_prod]
          _ = m * ∏ p ∈ m.primeFactors, (p - 1) := hprod
          _ = 2 * (m2 * ∏ p ∈ m.primeFactors, (p - 1)) := by rw [hm2]; ring
      have h2eq : m.totient * ∏ p ∈ m.primeFactors.erase 2, p =
          m2 * ∏ p ∈ m.primeFactors, (p - 1) :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
      rw [h2eq]
      exact dvd_mul_of_dvd_right hdvd_rhs m2
    have hcop : Nat.Coprime (2 ^ S.card) (∏ p ∈ m.primeFactors.erase 2, p) :=
      hodd_erase.coprime_two_left.pow_left _
    exact hcop.dvd_of_dvd_mul_right hdvd_half
  · have hodd_prod : Odd (∏ p ∈ m.primeFactors, p) := by
      have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≠ 2) → Odd (∏ p ∈ s, p) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ⟨hap, ha2⟩ := hs a (Finset.mem_insert_self a s)
          exact (hap.eq_two_or_odd'.resolve_left ha2).mul
            (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
      exact this _ fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors hp, fun heq => h2 (heq ▸ hp)⟩
    have hcop : Nat.Coprime (2 ^ S.card) (∏ p ∈ m.primeFactors, p) :=
      hodd_prod.coprime_two_left.pow_left _
    exact hcop.dvd_of_dvd_mul_right hdvd_mul

private theorem two_pow_card_dvd_totient {m : ℕ} (ho : Odd m) :
    2 ^ m.primeFactors.card ∣ m.totient := by
  have h := two_pow_odd_primes_dvd_totient ho.pos.ne'
  have hfilt : (m.primeFactors.filter fun p => p ≠ 2) = m.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp hp2
    exact ho.not_two_dvd_nat (hp2 ▸ Nat.dvd_of_mem_primeFactors hp)
  rwa [hfilt] at h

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

-- Modular arithmetic of geometric sums σ 1 (p ^ e) modulo 4 and 8.

private theorem geom_mod8_of_mod8_five {p : ℕ} (hp : p % 8 = 5) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 8 =
      match n % 8 with
      | 0 => 0
      | 1 => 1
      | 2 => 6
      | 3 => 7
      | 4 => 4
      | 5 => 5
      | 6 => 2
      | _ => 3 := by
  have hp_pow : ∀ i : ℕ, p ^ i % 8 = if i % 2 = 0 then 1 else 5 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod, ih, hp]
      by_cases h2 : i % 2 = 0 <;> simp [h2, show (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 by omega]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hp_pow n]
    have hlt := Nat.mod_lt n (by decide : 0 < 8)
    have h2 : n % 2 = (n % 8) % 2 := by omega
    have hs : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    rw [h2, hs]
    interval_cases (n % 8) <;> decide

private theorem four_dvd_sigma_of_mod4_three_odd {p e : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (he : Odd e) : 4 ∣ σ 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ := he
  apply Nat.dvd_of_mod_eq_zero
  have hpow : ∀ j : ℕ, p ^ (2 * j) % 4 = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, ihj,
        Nat.pow_mod p 2 4, hp4]
  induction k with
  | zero =>
    change (∑ i ∈ Finset.range 2, p ^ i) % 4 = 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    omega
  | succ k ih =>
    change (∑ i ∈ Finset.range (2 * k + 2), p ^ i) % 4 = 0 at ih
    change (∑ i ∈ Finset.range ((2 * k + 2) + 1 + 1), p ^ i) % 4 = 0
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : p ^ (2 * k + 2) % 4 = 1 := by
      simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hpow (k + 1)
    have h2 : p ^ (2 * k + 3) % 4 = 3 := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ, Nat.mul_mod, h1, hp4]
    omega

private theorem eight_dvd_sigma_of_mod8_seven_odd {p e : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 7) (he : Odd e) : 8 ∣ σ 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ := he
  apply Nat.dvd_of_mod_eq_zero
  have hpow : ∀ j : ℕ, p ^ (2 * j) % 8 = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, ihj,
        Nat.pow_mod p 2 8, hp8]
  induction k with
  | zero =>
    change (∑ i ∈ Finset.range 2, p ^ i) % 8 = 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    omega
  | succ k ih =>
    change (∑ i ∈ Finset.range (2 * k + 2), p ^ i) % 8 = 0 at ih
    change (∑ i ∈ Finset.range ((2 * k + 2) + 1 + 1), p ^ i) % 8 = 0
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : p ^ (2 * k + 2) % 8 = 1 := by
      simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hpow (k + 1)
    have h2 : p ^ (2 * k + 3) % 8 = 7 := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ, Nat.mul_mod, h1, hp8]
    omega

private theorem eight_dvd_sigma_of_mod8_three_exp3 {p e : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3) (he3 : e % 4 = 3) : 8 ∣ σ 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ : ∃ k, e = 4 * k + 3 := ⟨e / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  have hpow : ∀ j : ℕ, p ^ (2 * j) % 8 = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, ihj,
        Nat.pow_mod p 2 8, hp8]
  induction k with
  | zero =>
    rw [show 4 * 0 + 3 + 1 = 4 by rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    have h2 : p ^ 2 % 8 = 1 := by rw [Nat.pow_mod, hp8]
    have h3 : p ^ 3 % 8 = 3 := by rw [Nat.pow_mod, hp8]
    omega
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 + 1 = (4 * k + 3 + 1) + 1 + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : p ^ (4 * k + 4) % 8 = 1 := by
      simpa [show 2 * (2 * k + 2) = 4 * k + 4 by omega] using hpow (2 * k + 2)
    have h1 : p ^ (4 * k + 5) % 8 = 3 := by
      rw [show 4 * k + 5 = (4 * k + 4) + 1 by omega, pow_succ, Nat.mul_mod, h0, hp8]
    have h2 : p ^ (4 * k + 6) % 8 = 1 := by
      simpa [show 2 * (2 * k + 3) = 4 * k + 6 by omega] using hpow (2 * k + 3)
    have h3 : p ^ (4 * k + 7) % 8 = 3 := by
      rw [show 4 * k + 7 = (4 * k + 6) + 1 by omega, pow_succ, Nat.mul_mod, h2, hp8]
    rw [show 4 * k + 3 + 1 = 4 * k + 4 by omega] at ih ⊢
    rw [show 4 * k + 4 + 1 = 4 * k + 5 by omega, show 4 * k + 5 + 1 = 4 * k + 6 by omega,
      show 4 * k + 6 + 1 = 4 * k + 7 by omega]
    omega

private theorem odd_sigma_of_even_exp {p j : ℕ} (hp : p.Prime) (hop : Odd p) :
    Odd (σ 1 (p ^ (2 * j))) := by
  rw [sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih.add_odd hop.pow).add_odd hop.pow

set_option maxHeartbeats 800000 in
private theorem no_four_dvd_core {m m' : ℕ} (_hm0 : 0 < m) (hm'0 : 0 < m')
    (hm4 : m % 8 = 4) (h8m' : 8 ∣ m') (hminus : m = m' + 12)
    (hφ : m.totient = m'.totient + 12) (hσ : σ 1 m = σ 1 m' + 12)
    (h8σ' : 8 ∣ σ 1 m')
    (hfilt_m : 1 ≤ (m.primeFactors.filter fun p => p ≠ 2 ∧ Odd (m.factorization p)).card)
    (hfilt_m' : 1 ≤ (m'.primeFactors.filter fun p => p ≠ 2 ∧ Odd (m'.factorization p)).card) :
    False := by
  obtain ⟨r, hrp, hr2, hrd, -⟩ := odd_prime_of_filter_pos hfilt_m'
  have h8φ' : 8 ∣ m'.totient := eight_dvd_totient_of_eight_dvd hm'0 h8m' ⟨r, hrp, hr2, hrd⟩
  have hnot8φ : ¬ 8 ∣ m.totient := by omega
  have hnot8σ : ¬ 8 ∣ σ 1 m := by omega
  set u := m / 4
  have hm_eq : m = 4 * u := by omega
  have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
  have hcop4u : Nat.Coprime 4 u := by
    have : Nat.Coprime (2 ^ 2) u := hu_odd.coprime_two_left.pow_left 2
    simpa using this
  have hφm : m.totient = 2 * u.totient := by
    rw [hm_eq, Nat.totient_mul hcop4u, show Nat.totient 4 = 2 by decide]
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
  -- Eliminate e = 1.
  have he3 : 3 ≤ e := by
    by_contra hlt
    have he_eq1 : e = 1 := by obtain ⟨k, hk⟩ := he_odd; omega
    have h2φm : 2 * m.totient + 4 = m := by
      rw [hφm_pe, hm_pe, he_eq1]; simp; have := hpp.two_le; omega
    have hφu'_lt : u'.totient < u' := Nat.totient_lt u' (by omega)
    have hdiff : 2 ^ c * (u' - u'.totient) = 16 := by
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
  -- Eliminate p = 3.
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
      obtain ⟨km, hkm⟩ := dvd_trans (by decide : 3 ∣ 9) h9m
      exact ⟨km - 4, by omega⟩
    have hnot9m' : ¬ 9 ∣ m' := by
      intro h9m'
      obtain ⟨km, hkm⟩ := h9m
      obtain ⟨km', hkm'⟩ := h9m'
      omega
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
    have h3mod : 3 ^ e % 8 = 3 := odd_pow_mod_eight (by decide) he_odd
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
  -- Eliminate p ≥ 19 via σ bounds.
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
  have hσm_eq : σ 1 m = 7 * σ 1 (p ^ e) := by
    rw [hm_pe, isMultiplicative_sigma.map_mul_of_coprime (by simpa [hu_eq] using hcop4u),
      show σ 1 4 = 7 by decide]
  have hσm_ub : 8 * (p - 1) * σ 1 m < 14 * p * m := by
    have hgeom := sigma_prime_pow_mul_pred hpp e
    have hpow : p ^ (e + 1) = p * p ^ e := by rw [pow_succ]; ring
    rw [hσm_eq, hm_pe]
    nlinarith only [hgeom, hpow]
  have hp_lt19 : p < 19 := by
    by_contra hge19
    have hp19 : 19 ≤ p := by omega
    have hcomb : 15 * (p - 1) * (m - 12) < 14 * p * m := by
      have h1 : 15 * (p - 1) * (m - 12) = 15 * (p - 1) * m' := by congr 1; omega
      have h2 : 15 * (p - 1) * m' < 8 * (p - 1) * σ 1 m' := by
        have := Nat.mul_lt_mul_of_pos_left h15m' (by omega : 0 < p - 1)
        linarith only [this]
      have h3 : 8 * (p - 1) * σ 1 m' ≤ 8 * (p - 1) * σ 1 m :=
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
  · -- Eliminate p = 7 via 8 ∣ σ 1 (7 ^ e) ∣ σ 1 m!
    have h8_7 : 8 ∣ σ 1 (7 ^ e) := eight_dvd_sigma_of_mod8_seven_odd hpp (by decide) he_odd
    exact hnot8σ (hσm_eq ▸ dvd_mul_of_dvd_right h8_7 7)
  · -- Eliminate p = 11 via 32 ∣ m' and 31 * m' < 16 * σ 1 m'.
    have h11mod : 11 ^ e % 8 = 3 := odd_pow_mod_eight (by decide) he_odd
    have h32 : 32 ∣ m' := by rw [hm_pe] at hminus; omega
    have hc4 : 4 ≤ c :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm'0.ne').1 (dvd_trans (by decide : 16 ∣ 32) h32)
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
    have h308 : 160 * σ 1 m < 308 * m := by norm_num at hσm_ub; linarith only [hσm_ub]
    linarith only [h310, h308, hm_ge, hminus]

private theorem odd_mod8_four_classification {m : ℕ} (ho : Odd m) (hm1 : 1 < m)
    (hφ : m.totient % 8 = 4) (hσ : σ 1 m % 8 = 4) :
    (∃ p e : ℕ, p.Prime ∧ p % 8 = 5 ∧ e % 8 = 3 ∧ m = p ^ e) ∨
    (∃ r s j d : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r % 4 = 3 ∧ s % 8 = 3 ∧
      1 ≤ j ∧ d % 4 = 1 ∧ m = r ^ (2 * j) * s ^ d) := by
  have hm0 : m ≠ 0 := ho.pos.ne'
  have hnot8φ : ¬ 8 ∣ m.totient := by omega
  have hnot8σ : ¬ 8 ∣ σ 1 m := by omega
  have hcard_le2 : m.primeFactors.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ m.primeFactors.card := by omega
    exact hnot8φ (dvd_trans (pow_dvd_pow 2 h3) (two_pow_card_dvd_totient ho))
  have hcard_pos : 1 ≤ m.primeFactors.card := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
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
    have he1 : 1 ≤ e := hpp.factorization_pos_of_dvd hm0 hpd
    have hφp : (p ^ (e - 1) * (p - 1)) % 8 = 4 := by
      rw [hprod, Nat.totient_prime_pow hpp he1] at hφ
      exact hφ
    have hp_odd := Nat.odd_iff.mp hop
    have hpow_odd : p ^ (e - 1) % 2 = 1 := Nat.odd_iff.mp hop.pow
    have hp8 : p % 8 = 5 := by
      have hp_lt := Nat.mod_lt p (by decide : 0 < 8)
      have hpe_lt := Nat.mod_lt (p ^ (e - 1)) (by decide : 0 < 8)
      rw [Nat.mul_mod] at hφp
      have hsub : (p - 1) % 8 = p % 8 - 1 := by have := hpp.two_le; omega
      rw [hsub] at hφp
      interval_cases hpm : p % 8 <;> interval_cases hpem : p ^ (e - 1) % 8 <;> omega
    have hσp : (∑ i ∈ Finset.range (e + 1), p ^ i) % 8 = 4 := by
      rw [hprod, sigma_one_apply_prime_pow hpp] at hσ
      exact hσ
    rw [geom_mod8_of_mod8_five hp8 (e + 1)] at hσp
    have he8 : e % 8 = 3 := by
      have hlt := Nat.mod_lt (e + 1) (by decide : 0 < 8)
      have h4 : (e + 1) % 8 = 4 := by
        interval_cases hmod : (e + 1) % 8 <;> simp_all
      omega
    exact Or.inl ⟨p, e, hpp, hp8, he8, hprod⟩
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
    have hcop : (p ^ a).Coprime (q ^ b) := ((Nat.coprime_primes hpp hqp).2 hpq).pow a b
    have hφm : m.totient = (p ^ (a - 1) * (p - 1)) * (q ^ (b - 1) * (q - 1)) := by
      rw [hprod, Nat.totient_mul hcop, Nat.totient_prime_pow hpp ha1, Nat.totient_prime_pow hqp hb1]
    have hσm : σ 1 m = σ 1 (p ^ a) * σ 1 (q ^ b) := by
      rw [hprod, isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hp_odd := Nat.odd_iff.mp hop
    have hq_odd := Nat.odd_iff.mp hoq
    have hp4 : p % 4 = 3 := by
      by_contra hne
      have h4 : 4 ∣ p - 1 := by have := hpp.two_le; omega
      have h2 : 2 ∣ q - 1 := by have := hqp.two_le; omega
      exact hnot8φ (hφm ▸ mul_dvd_mul (dvd_mul_of_dvd_right h4 _) (dvd_mul_of_dvd_right h2 _))
    have hq4 : q % 4 = 3 := by
      by_contra hne
      have h2 : 2 ∣ p - 1 := by have := hpp.two_le; omega
      have h4 : 4 ∣ q - 1 := by have := hqp.two_le; omega
      exact hnot8φ (hφm ▸ mul_dvd_mul (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h4 _))
    have hnot_both_odd : ¬ (Odd a ∧ Odd b) := by
      rintro ⟨hoa, hob⟩
      have h4a := four_dvd_sigma_of_mod4_three_odd hpp hp4 hoa
      have h4b := four_dvd_sigma_of_mod4_three_odd hqp hq4 hob
      have h16 : 16 ∣ σ 1 m := hσm ▸ mul_dvd_mul h4a h4b
      exact hnot8σ (dvd_trans (by decide : 8 ∣ 16) h16)
    have hnot_both_even : ¬ (Even a ∧ Even b) := by
      rintro ⟨⟨ja, hja⟩, ⟨jb, hjb⟩⟩
      have hae : a = 2 * ja := by omega
      have hbe : b = 2 * jb := by omega
      have ho_σ : Odd (σ 1 m) := by
        rw [hσm, hae, hbe]
        exact (odd_sigma_of_even_exp hpp hop).mul (odd_sigma_of_even_exp hqp hoq)
      have := Nat.odd_iff.mp ho_σ
      omega
    have finish : ∀ {r s x d : ℕ}, r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 4 = 3 →
        1 ≤ x → Even x → Odd d → m = r ^ x * s ^ d →
        ∃ r' s' j d' : ℕ, r'.Prime ∧ s'.Prime ∧ r' ≠ s' ∧ r' % 4 = 3 ∧ s' % 8 = 3 ∧
          1 ≤ j ∧ d' % 4 = 1 ∧ m = r' ^ (2 * j) * s' ^ d' := by
      intro r s x d hr hs hrs hr4 hs4 hx1 hxe hdo hmeq
      obtain ⟨j, hj⟩ := hxe
      have hxj : x = 2 * j := by omega
      have hj1 : 1 ≤ j := by omega
      have hcop' : (r ^ x).Coprime (s ^ d) := ((Nat.coprime_primes hr hs).2 hrs).pow x d
      have hσ' : σ 1 m = σ 1 (r ^ x) * σ 1 (s ^ d) := by
        rw [hmeq, isMultiplicative_sigma.map_mul_of_coprime hcop']
      have hnot8s : ¬ 8 ∣ σ 1 (s ^ d) := fun h8 => hnot8σ (hσ' ▸ dvd_mul_of_dvd_right h8 _)
      have hs8 : s % 8 = 3 := by
        by_contra hne
        have hs7 : s % 8 = 7 := by omega
        exact hnot8s (eight_dvd_sigma_of_mod8_seven_odd hs hs7 hdo)
      have hd4 : d % 4 = 1 := by
        by_contra hne
        have hd3 : d % 4 = 3 := by obtain ⟨k, hk⟩ := hdo; omega
        exact hnot8s (eight_dvd_sigma_of_mod8_three_exp3 hs hs8 hd3)
      exact ⟨r, s, j, d, hr, hs, hrs, hr4, hs8, hj1, hd4, hxj ▸ hmeq⟩
    rcases Nat.even_or_odd a with hae | hao
    · have hbo : Odd b := Nat.not_even_iff_odd.mp fun hbe => hnot_both_even ⟨hae, hbe⟩
      exact Or.inr (finish hpp hqp hpq hp4 hq4 ha1 hae hbo hprod)
    · have hbe : Even b := Nat.not_odd_iff_even.mp fun hbo => hnot_both_odd ⟨hao, hbo⟩
      exact Or.inr (finish hqp hpp hpq.symm hq4 hp4 hb1 hbe hao (by rw [mul_comm, ← hprod]))

/-- `2 ‖ n`, prime-power case: `u = n / 2` is odd with `u + 6 = p ^ e`, `p % 8 = 5`, `e % 8 = 3`,
`(u + 6).totient = u.totient + 12`, `σ 1 (u + 6) = σ 1 u + 4`, and at least 3 odd-exponent primes on `u`. -/
def H1 : Prop :=
  ∀ u p e : ℕ, Odd u → 1 < u →
    p.Prime → p % 8 = 5 → e % 8 = 3 → u + 6 = p ^ e →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    False

/-- `2 ‖ n`, two-prime case: `u = n / 2` is odd with `u + 6 = r ^ (2 * j) * s ^ d`,
distinct primes `r % 4 = 3`, `s % 8 = 3`, `1 ≤ j`, `d % 4 = 1`,
`(u + 6).totient = u.totient + 12`, `σ 1 (u + 6) = σ 1 u + 4`, and at least 3 odd-exponent primes on `u`. -/
def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    False

/-- Odd `n`, prime-power case: `n + 12 = p ^ e` with `p % 8 = 5`, `e % 8 = 3`, `A n`,
and at least 3 odd-exponent primes on `n`. -/
def H3 : Prop :=
  ∀ n p e : ℕ, Odd n → A n →
    p.Prime → p % 8 = 5 → e % 8 = 3 → n + 12 = p ^ e →
    3 ≤ (n.primeFactors.filter fun q => Odd (n.factorization q)).card →
    False

/-- Odd `n`, two-prime case: `n + 12 = r ^ (2 * j) * s ^ d` with distinct primes `r % 4 = 3`,
`s % 8 = 3`, `1 ≤ j`, `d % 4 = 1`, `A n`, and at least 3 odd-exponent primes on `n`. -/
def H4 : Prop :=
  ∀ n r s j d : ℕ, Odd n → A n →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → n + 12 = r ^ (2 * j) * s ^ d →
    3 ≤ (n.primeFactors.filter fun q => Odd (n.factorization q)).card →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.H2 := by
  intro h1 h2 h3 h4 n hA hlen1 hlen2 hrep hfilt1_3 hfilt2_ge hfilt2_le
  have ⟨_, hn1, hφ, hσ⟩ := hA
  have hn0 : n ≠ 0 := by omega
  -- Unconditionally: 8 ∣ n.totient and 8 ∣ σ 1 n.
  have hsub_odd : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)) ⊆
      (n.primeFactors.filter fun p => p ≠ 2) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hcard_odd3 : 3 ≤ (n.primeFactors.filter fun p => p ≠ 2).card :=
    le_trans hfilt1_3 (Finset.card_le_card hsub_odd)
  have h8φn : 8 ∣ n.totient :=
    dvd_trans (pow_dvd_pow 2 hcard_odd3) (two_pow_odd_primes_dvd_totient hn0)
  have h8σn : 8 ∣ σ 1 n :=
    dvd_trans (pow_dvd_pow 2 hfilt1_3)
      (OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.A056777Squarefree.two_pow_card_odd_exponents_dvd_sigma hn0)
  have hφ12_mod : (n + 12).totient % 8 = 4 := by omega
  have hσ12_mod : σ 1 (n + 12) % 8 = 4 := by omega
  by_cases h4n : 4 ∣ n
  · -- Case 1: 4 ∣ n is completely eliminated!
    have hnot8_12 : ¬ 8 ∣ n + 12 := by
      intro h8_12
      obtain ⟨r, hrp, hr2, hrd, -⟩ := odd_prime_of_filter_pos hfilt2_ge
      have := eight_dvd_totient_of_eight_dvd (by omega) h8_12 ⟨r, hrp, hr2, hrd⟩
      omega
    have hn12_4 : (n + 12) % 8 = 4 := by omega
    have h8n : 8 ∣ n := by omega
    exact no_four_dvd_core (by omega) (by omega) hn12_4 h8n rfl hφ hσ h8σn hfilt2_ge (by omega)
  · by_cases h2n : 2 ∣ n
    · -- Case 2: 2 ‖ n.
      set u := n / 2
      have hn_eq : n = 2 * u := by omega
      have hn12_eq : n + 12 = 2 * (u + 6) := by omega
      have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
      have hu6_odd : Odd (u + 6) := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hu_odd; omega
      have hu0 : u ≠ 0 := hu_odd.pos.ne'
      have hcop1 : Nat.Coprime 2 u := hu_odd.coprime_two_left
      have hcop2 : Nat.Coprime 2 (u + 6) := hu6_odd.coprime_two_left
      have hφu : (u + 6).totient = u.totient + 12 := by
        rw [hn12_eq, hn_eq, Nat.totient_two_mul_of_odd hu6_odd, Nat.totient_two_mul_of_odd hu_odd] at hφ
        exact hφ
      have hσu : σ 1 (u + 6) = σ 1 u + 4 := by
        rw [hn12_eq, hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop2,
          isMultiplicative_sigma.map_mul_of_coprime hcop1, show σ 1 2 = 3 by decide] at hσ
        omega
      have hfilt_eq : ((2 * u).primeFactors.filter fun p => p ≠ 2 ∧ Odd ((2 * u).factorization p)) =
          (u.primeFactors.filter fun p => Odd (u.factorization p)) := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
        constructor
        · rintro ⟨⟨hp, hpd, -⟩, hp2, hodd⟩
          have hpu : p ∣ u := ((Nat.coprime_primes hp Nat.prime_two).2 hp2).dvd_of_dvd_mul_left hpd
          have hfac : (2 * u).factorization p = u.factorization p := by
            rw [Nat.factorization_mul (by decide) hu0, Finsupp.add_apply,
              Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, zero_add]
          exact ⟨⟨hp, hpu, hu0⟩, hfac ▸ hodd⟩
        · rintro ⟨⟨hp, hpu, -⟩, hodd⟩
          have hp2 : p ≠ 2 := by rintro rfl; exact hu_odd.not_two_dvd_nat hpu
          have hfac : (2 * u).factorization p = u.factorization p := by
            rw [Nat.factorization_mul (by decide) hu0, Finsupp.add_apply,
              Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, zero_add]
          exact ⟨⟨hp, dvd_mul_of_dvd_right hpu 2, by omega⟩, hp2, hfac.symm ▸ hodd⟩
      rw [hn_eq, hfilt_eq] at hfilt1_3
      have hu1 : 1 < u := by
        by_contra hle
        have hu_eq1 : u = 1 := by omega
        rw [hu_eq1] at hfilt1_3; simp at hfilt1_3
      have h8φu : 8 ∣ u.totient := by
        rw [hn_eq, Nat.totient_two_mul_of_odd hu_odd] at h8φn; exact h8φn
      have h8σu : 8 ∣ σ 1 u := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop1, show σ 1 2 = 3 by decide] at h8σn
        exact (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left h8σn
      have hφu6 : (u + 6).totient % 8 = 4 := by omega
      have hσu6 : σ 1 (u + 6) % 8 = 4 := by omega
      rcases odd_mod8_four_classification hu6_odd (by omega) hφu6 hσu6 with
        ⟨p, e, hpp, hp8, he8, heq⟩ | ⟨r, s, j, d, hr, hs, hrs, hr4, hs8, hj1, hd4, heq⟩
      · exact h1 u p e hu_odd hu1 hpp hp8 he8 heq hφu hσu hfilt1_3
      · exact h2 u r s j d hu_odd hu1 hr hs hrs hr4 hs8 hj1 hd4 heq hφu hσu hfilt1_3
    · -- Case 3: Odd n.
      have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
      have hn12_odd : Odd (n + 12) := by rw [Nat.odd_iff]; omega
      have hfilt_odd : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)) =
          (n.primeFactors.filter fun p => Odd (n.factorization p)) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hp, _, hodd⟩; exact ⟨hp, hodd⟩
        · rintro ⟨hp, hodd⟩
          have hp2 : p ≠ 2 := by
            rintro rfl; exact hn_odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
          exact ⟨hp, hp2, hodd⟩
      rw [hfilt_odd] at hfilt1_3
      rcases odd_mod8_four_classification hn12_odd (by omega) hφ12_mod hσ12_mod with
        ⟨p, e, hpp, hp8, he8, heq⟩ | ⟨r, s, j, d, hr, hs, hrs, hr4, hs8, hj1, hd4, heq⟩
      · exact h3 n p e hn_odd hA hpp hp8 he8 heq hfilt1_3
      · exact h4 n r s j d hn_odd hA hr hs hrs hr4 hs8 hj1 hd4 heq hfilt1_3

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
