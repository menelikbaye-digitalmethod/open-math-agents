import OMAStatements.S_oeis_a328934
import Mathlib

namespace OMA.P_oeis_a328934

open ArithmeticFunction
open OMA.S_oeis_a328934

private def witness : ℕ := 34594560

private theorem prime5 : Nat.Prime 5 := by decide
private theorem prime7 : Nat.Prime 7 := by decide
private theorem prime11 : Nat.Prime 11 := by decide
private theorem prime13 : Nat.Prime 13 := by decide

private theorem sigma_mul {a b t : ℕ} (h : a.Coprime b) :
    sigma t (a * b) = sigma t a * sigma t b :=
  isMultiplicative_sigma.map_mul_of_coprime h

private theorem sigma_prime {p t : ℕ} (hp : p.Prime) :
    sigma t p = 1 + p ^ t := by
  nth_rw 1 [← pow_one p]
  rw [sigma_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private theorem sigma_odd_part (t : ℕ) :
    sigma t 135135 =
      (∑ i ∈ Finset.range 4, 3 ^ (i * t)) *
        (1 + 5 ^ t) * (1 + 7 ^ t) * (1 + 11 ^ t) * (1 + 13 ^ t) := by
  rw [show (135135 : ℕ) = 3 ^ 3 * (5 * (7 * (11 * 13))) by decide,
    sigma_mul (by decide : (3 ^ 3 : ℕ).Coprime (5 * (7 * (11 * 13)))),
    sigma_mul (by decide : (5 : ℕ).Coprime (7 * (11 * 13))),
    sigma_mul (by decide : (7 : ℕ).Coprime (11 * 13)),
    sigma_mul (by decide : (11 : ℕ).Coprime 13),
    sigma_apply_prime_pow Nat.prime_three,
    sigma_prime prime5, sigma_prime prime7, sigma_prime prime11, sigma_prime prime13]
  ring

private theorem sigma_three_free_part (t : ℕ) :
    sigma t 1281280 =
      (∑ i ∈ Finset.range 9, 2 ^ (i * t)) *
        (1 + 5 ^ t) * (1 + 7 ^ t) * (1 + 11 ^ t) * (1 + 13 ^ t) := by
  rw [show (1281280 : ℕ) = 2 ^ 8 * (5 * (7 * (11 * 13))) by decide,
    sigma_mul (by decide : (2 ^ 8 : ℕ).Coprime (5 * (7 * (11 * 13)))),
    sigma_mul (by decide : (5 : ℕ).Coprime (7 * (11 * 13))),
    sigma_mul (by decide : (7 : ℕ).Coprime (11 * 13)),
    sigma_mul (by decide : (11 : ℕ).Coprime 13),
    sigma_apply_prime_pow Nat.prime_two,
    sigma_prime prime5, sigma_prime prime7, sigma_prime prime11, sigma_prime prime13]
  ring

private theorem two_divisibility (t : ℕ) (ht : 1 ≤ t) :
    (2 : ℕ) ^ 8 ∣ 2 ^ t * sigma t 135135 := by
  by_cases h : 8 ≤ t
  · exact (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
  have ht' : t < 8 := by omega
  rw [sigma_odd_part]
  interval_cases t <;> norm_num [Finset.sum_range_succ]

private theorem three_divisibility (t : ℕ) (ht : 1 ≤ t) :
    (3 : ℕ) ^ 3 ∣ 3 ^ t * sigma t 1281280 := by
  by_cases h : 3 ≤ t
  · exact (pow_dvd_pow 3 h).trans (dvd_mul_right _ _)
  have ht' : t < 3 := by omega
  rw [sigma_three_free_part]
  interval_cases t <;> norm_num [Finset.sum_range_succ]

/-- The nonconstant terms of the prime-power divisor sum have a common factor p^t. -/
private theorem sigma_project {p e m t : ℕ} (hp : p.Prime) (hc : (p ^ e).Coprime m)
    (hd : p ^ e ∣ p ^ t * sigma t m) :
    sigma t (p ^ e * m) ≡ sigma t m [MOD p ^ e] := by
  rw [sigma_mul hc, sigma_apply_prime_pow hp, Finset.sum_range_succ']
  simp only [zero_mul, pow_zero, Nat.succ_mul, pow_add, ← Finset.sum_mul]
  have he : p ^ e ∣ (∑ j ∈ Finset.range e, p ^ (j * t)) * (p ^ t * sigma t m) :=
    dvd_mul_of_dvd_right hd _
  have hm := Nat.modEq_zero_iff_dvd.mpr he
  simpa only [mul_assoc, add_mul, one_mul, zero_add] using
    hm.add (Nat.ModEq.refl (sigma t m))

private theorem sigma_shift {m modulus t r : ℕ} (hc : m.Coprime modulus)
    (hr : modulus.totient ∣ r) :
    sigma (t + r) m ≡ sigma t m [MOD modulus] := by
  rw [sigma_apply, sigma_apply]
  apply Nat.ModEq.sum
  intro d hd
  have hc' := hc.coprime_dvd_left (Nat.mem_divisors.mp hd).1
  obtain ⟨j, rfl⟩ := hr
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using
    (Nat.ModEq.pow_totient hc').pow j |>.mul_left (d ^ t)

private theorem period_at_factor {p e m t : ℕ} (hp : p.Prime)
    (hc : (p ^ e).Coprime m) (hr : (p ^ e).totient ∣ 5760)
    (ht : p ^ e ∣ p ^ t * sigma t m)
    (ht' : p ^ e ∣ p ^ (t + 5760) * sigma (t + 5760) m) :
    sigma (t + 5760) (p ^ e * m) ≡ sigma t (p ^ e * m) [MOD p ^ e] :=
  (sigma_project hp hc ht').trans ((sigma_shift hc.symm hr).trans (sigma_project hp hc ht).symm)

private theorem period_at_prime {p m t : ℕ} (hp : p.Prime)
    (hc : p.Coprime m) (hr : p.totient ∣ 5760) (ht : 1 ≤ t) :
    sigma (t + 5760) (p * m) ≡ sigma t (p * m) [MOD p] := by
  rw [← pow_one p]
  apply period_at_factor hp
  · simpa using hc
  · simpa using hr
  · exact (pow_dvd_pow p ht).trans (dvd_mul_right _ _)
  · exact (pow_dvd_pow p (by omega : 1 ≤ t + 5760)).trans (dvd_mul_right _ _)

private theorem pair_period (t : ℕ) (ht : 1 ≤ t) :
    sigma (t + 5760) witness ≡ sigma t witness [MOD witness] := by
  have h2 : sigma (t + 5760) witness ≡ sigma t witness [MOD 256] := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide]
    rw [show witness = 2 ^ 8 * 135135 by decide]
    exact period_at_factor Nat.prime_two (by decide)
      (by rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 8)]; decide)
      (two_divisibility t ht) (two_divisibility (t + 5760) (by omega))
  have h3 : sigma (t + 5760) witness ≡ sigma t witness [MOD 27] := by
    rw [show (27 : ℕ) = 3 ^ 3 by decide]
    rw [show witness = 3 ^ 3 * 1281280 by decide]
    exact period_at_factor Nat.prime_three (by decide)
      (by rw [Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 3)]; decide)
      (three_divisibility t ht) (three_divisibility (t + 5760) (by omega))
  have h5 : sigma (t + 5760) witness ≡ sigma t witness [MOD 5] := by
    rw [show witness = 5 * 6918912 by decide]
    exact period_at_prime prime5 (by decide) (by rw [Nat.totient_prime prime5]; decide) ht
  have h7 : sigma (t + 5760) witness ≡ sigma t witness [MOD 7] := by
    rw [show witness = 7 * 4942080 by decide]
    exact period_at_prime prime7 (by decide) (by rw [Nat.totient_prime prime7]; decide) ht
  have h11 : sigma (t + 5760) witness ≡ sigma t witness [MOD 11] := by
    rw [show witness = 11 * 3144960 by decide]
    exact period_at_prime prime11 (by decide) (by rw [Nat.totient_prime prime11]; decide) ht
  have h13 : sigma (t + 5760) witness ≡ sigma t witness [MOD 13] := by
    rw [show witness = 13 * 2661120 by decide]
    exact period_at_prime prime13 (by decide) (by rw [Nat.totient_prime prime13]; decide) ht
  have combine {a b : ℕ} (hcop : a.Coprime b)
      (ha : sigma (t + 5760) witness ≡ sigma t witness [MOD a])
      (hb : sigma (t + 5760) witness ≡ sigma t witness [MOD b]) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ha, hb⟩
  have hall := combine (by decide : (256 * 27 * 5 * 7 * 11 : ℕ).Coprime 13)
    (combine (by decide : (256 * 27 * 5 * 7 : ℕ).Coprime 11)
      (combine (by decide : (256 * 27 * 5 : ℕ).Coprime 7)
        (combine (by decide : (256 * 27 : ℕ).Coprime 5)
          (combine (by decide : (256 : ℕ).Coprime 27) h2 h3) h5) h7) h11) h13
  rw [show (256 * 27 * 5 * 7 * 11 * 13 : ℕ) = witness by decide] at hall
  exact hall

private theorem sigma_zero_five_free : sigma 0 6918912 = 288 := by
  rw [show (6918912 : ℕ) = 2 ^ 8 * (3 ^ 3 * (7 * (11 * 13))) by decide,
    sigma_mul (by decide : (2 ^ 8 : ℕ).Coprime (3 ^ 3 * (7 * (11 * 13)))),
    sigma_mul (by decide : (3 ^ 3 : ℕ).Coprime (7 * (11 * 13))),
    sigma_mul (by decide : (7 : ℕ).Coprime (11 * 13)),
    sigma_mul (by decide : (11 : ℕ).Coprime 13),
    sigma_zero_apply_prime_pow Nat.prime_two, sigma_zero_apply_prime_pow Nat.prime_three,
    sigma_prime prime7, sigma_prime prime11, sigma_prime prime13]
  norm_num

private theorem sigma_zero_witness : sigma 0 witness = 576 := by
  rw [show witness = 5 * 6918912 by decide,
    sigma_mul (by decide : (5 : ℕ).Coprime 6918912), sigma_prime prime5, sigma_zero_five_free]
  norm_num

/-- A hypothetical period from zero would equate the residues 1 and 3 modulo 5. -/
private theorem no_period_from_zero :
    ¬ ∃ p : ℕ, 0 < p ∧ ∀ t : ℕ, 0 ≤ t →
      sigma (t + p) witness % witness = sigma t witness % witness := by
  rintro ⟨p, hp, h⟩
  have hrep (j : ℕ) : sigma (j * p) witness ≡ sigma 0 witness [MOD witness] := by
    induction j with
    | zero => rw [Nat.zero_mul]
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (show sigma (j * p + p) witness ≡ sigma (j * p) witness [MOD witness]
        from h (j * p) (Nat.zero_le _)).trans ih
  have hmod : sigma (4 * p) witness ≡ sigma 0 witness [MOD 5] :=
    (hrep 4).of_dvd (by decide)
  have hproj : sigma (4 * p) witness ≡ sigma (4 * p) 6918912 [MOD 5] := by
    rw [show witness = 5 * 6918912 by decide]
    have hd : (5 : ℕ) ^ 1 ∣ 5 ^ (4 * p) * sigma (4 * p) 6918912 :=
      (pow_dvd_pow 5 (by omega : 1 ≤ 4 * p)).trans (dvd_mul_right _ _)
    simpa only [pow_one] using sigma_project prime5 (e := 1) (by decide) hd
  have hshift : sigma (4 * p) 6918912 ≡ sigma 0 6918912 [MOD 5] := by
    simpa only [zero_add] using
      sigma_shift (t := 0) (r := 4 * p) (by decide : (6918912 : ℕ).Coprime 5)
        (by rw [Nat.totient_prime prime5]; exact dvd_mul_right 4 p)
  have hfalse := hmod.symm.trans (hproj.trans hshift)
  rw [sigma_zero_witness, sigma_zero_five_free] at hfalse
  exact (by decide : ¬ 576 ≡ 288 [MOD 5]) hfalse

private theorem witness_preperiod : preperiod witness = 1 := by
  let S : Set ℕ := {m | ∃ p : ℕ, 0 < p ∧ ∀ t : ℕ, m ≤ t →
    sigma (t + p) witness % witness = sigma t witness % witness}
  have h1 : 1 ∈ S := ⟨5760, by decide, pair_period⟩
  have h0 : 0 ∉ S := no_period_from_zero
  change sInf S = 1
  have hle := Nat.sInf_le h1
  have hne : sInf S ≠ 0 := fun h => h0 (h ▸ Nat.sInf_mem ⟨1, h1⟩)
  omega

private theorem witness_max_exp : maxExp witness = 8 := by
  let f : ℕ →₀ ℕ :=
    Finsupp.single 2 8 + Finsupp.single 3 3 + Finsupp.single 5 1 +
      Finsupp.single 7 1 + Finsupp.single 11 1 + Finsupp.single 13 1
  have hf : witness.factorization = f := by
    rw [show witness = 2 ^ 8 * 3 ^ 3 * 5 * 7 * 11 * 13 by decide]
    rw [Nat.factorization_mul (a := 2 ^ 8 * 3 ^ 3 * 5 * 7 * 11) (b := 13)
          (by decide) (by decide),
      Nat.factorization_mul (a := 2 ^ 8 * 3 ^ 3 * 5 * 7) (b := 11)
        (by decide) (by decide),
      Nat.factorization_mul (a := 2 ^ 8 * 3 ^ 3 * 5) (b := 7) (by decide) (by decide),
      Nat.factorization_mul (a := 2 ^ 8 * 3 ^ 3) (b := 5) (by decide) (by decide),
      Nat.factorization_mul (a := 2 ^ 8) (b := 3 ^ 3) (by decide) (by decide),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      prime5.factorization, prime7.factorization, prime11.factorization, prime13.factorization]
  unfold maxExp
  rw [hf]
  apply le_antisymm
  · apply Finset.sup_le
    intro p _
    simp only [f, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · have h2 : 2 ∈ witness.primeFactors :=
      Nat.prime_two.mem_primeFactors (by decide) (by decide)
    calc
      8 = f 2 := by simp [f, Finsupp.add_apply, Finsupp.single_apply]
      _ ≤ _ := Finset.le_sup h2

private theorem witness_smaller :
    witness < 2 ^ (8 - 1) * primorialFirst (8 - 1) := by
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    rw [show (5 : ℕ) = Nat.count Nat.Prime 13 by decide]
    exact Nat.nth_count prime13
  have h6 : Nat.nth Nat.Prime 6 = 17 := by
    rw [show (6 : ℕ) = Nat.count Nat.Prime 17 by decide]
    exact Nat.nth_count (by decide : Nat.Prime 17)
  norm_num [witness, primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, h5, h6]

end OMA.P_oeis_a328934

open OMA.P_oeis_a328934 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328934.main) := by
  intro h
  have hle := (h 8 (by decide)).2 (show witness ∈ _ from
    ⟨by decide, witness_preperiod, witness_max_exp⟩)
  exact (Nat.not_le_of_lt witness_smaller) hle
