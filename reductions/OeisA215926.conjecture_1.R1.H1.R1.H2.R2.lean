import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1

-- Reduction OeisA215926.conjecture_1.R1.H1.R1.H2.R2 of step OeisA215926.conjecture_1.R1.H1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R2

open ArithmeticFunction
open OMA.R_OeisA215926_conjecture_1_R1_H1_R1 (isSquare_of_odd_sigma sigma_prime_pow_mul)

/-- Exclude cofactors when the least prime has exponent two. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → Odd p → Odd m → IsSquare m →
    4 ≤ m.primeFactors.card → (∀ q ∈ m.primeFactors, p < q) →
    1 + (1 + p + p ^ 2) * sigma 1 m ≠ 2 * (p ^ 2 * m)

/-- For higher even exponents, recover the exponent from the cofactor's divisor sum. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → Odd p → Odd m → IsSquare m →
    4 ≤ m.primeFactors.card → (∀ q ∈ m.primeFactors, p < q) →
    let d := sigma 1 m + 1 - p
    let e := d.factorization p
    4 ≤ e → Even e →
    d / p ^ e ≠ p * sigma 1 m - 2 * (p - 1) * m

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1.H2 := by
  intro hTwo hLarge k hk hsq hcard h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hne : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := k.primeFactors.min' hne
  have hpMem : p ∈ k.primeFactors := Finset.min'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hpo := hk.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpMem)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  let e := k.factorization p
  have he : 0 < e := hp.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hpMem)
  have heEven : Even e := by
    dsimp [e]
    obtain ⟨a, ha⟩ := hsq
    have ha0 : a ≠ 0 := by rintro rfl; simp [ha] at hk0
    rw [ha, Nat.factorization_mul ha0 ha0, Finsupp.add_apply]
    exact ⟨a.factorization p, rfl⟩
  let m := k / p ^ e
  have hmpos : 0 < m := Nat.ordCompl_pos p hk0
  have hsplit : p ^ e * m = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hpnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hk0
  have hmo : Odd m := hk.of_dvd_nat (hsplit ▸ dvd_mul_left m (p ^ e))
  have hcop : (p ^ e).Coprime m := (Nat.coprime_ordCompl hp hk0).pow_left _
  have hsigma : sigma 1 k = sigma 1 (p ^ e) * sigma 1 m := by
    calc
      sigma 1 k = sigma 1 (p ^ e * m) := congrArg (sigma 1) hsplit.symm
      _ = _ := isMultiplicative_sigma.map_mul_of_coprime hcop
  have hkSigmaOdd : Odd (sigma 1 k) := ⟨k - 1, by omega⟩
  have hmSigmaOdd : Odd (sigma 1 m) :=
    hkSigmaOdd.of_dvd_nat (hsigma.symm ▸ dvd_mul_left (sigma 1 m) (sigma 1 (p ^ e)))
  have hmsq := isSquare_of_odd_sigma hmo hmSigmaOdd
  have hpNotMem : p ∉ m.primeFactors := fun hm => hpnd (Nat.dvd_of_mem_primeFactors hm)
  have hpow : 0 < p ^ e := pow_pos hp.pos _
  have hsupport : k.primeFactors = insert p m.primeFactors := by
    rw [← hsplit, Nat.primeFactors_mul hpow.ne' hmpos.ne',
      Nat.primeFactors_pow p he.ne', hp.primeFactors, Finset.singleton_union]
  have hmCard : 4 ≤ m.primeFactors.card := by
    rw [hsupport, Finset.card_insert_of_notMem hpNotMem] at hcard
    omega
  have hsmall : ∀ q ∈ m.primeFactors, p < q := by
    intro q hq
    have hq' : q ∈ k.primeFactors := by rw [hsupport]; exact Finset.mem_insert_of_mem hq
    have hle : p ≤ q := Finset.min'_le _ _ hq'
    exact lt_of_le_of_ne hle (fun hpq => hpNotMem (by simpa only [hpq] using hq))
  have heq : 1 + sigma 1 (p ^ e) * sigma 1 m = 2 * (p ^ e * m) := by
    rw [← hsigma, hsplit]
    exact h
  by_cases hExp : e = 2
  · apply hTwo p m hp hpo hmo hmsq hmCard hsmall
    simpa [hExp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ] using heq
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < m.primeFactors.card by omega)
  let S := sigma 1 m
  have hpS : p < S := by
    have hqm := Nat.le_of_dvd hmpos (Nat.dvd_of_mem_primeFactors hq)
    have hmS : m ≤ S := by
      dsimp [S]
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl _, hmpos.ne'⟩)
    exact (hsmall q hq).trans_le (hqm.trans hmS)
  let d := S + 1 - p
  let c := p * S - 2 * (p - 1) * m
  have hgeom := sigma_prime_pow_mul p e hp
  rw [pow_succ] at hgeom
  have heqZ : (1 : ℤ) + (sigma 1 (p ^ e) : ℤ) * (S : ℤ) =
      2 * ((p : ℤ) ^ e * (m : ℤ)) := by exact_mod_cast heq
  have hfactor :
      (p : ℤ) ^ e * ((p : ℤ) * S - 2 * ((p : ℤ) - 1) * m) = (S : ℤ) + 1 - p := by
    linear_combination ((p : ℤ) - 1) * heqZ - (S : ℤ) * hgeom
  have hcZ : 0 < (p : ℤ) * S - 2 * ((p : ℤ) - 1) * m := by
    have hpSZ : (p : ℤ) < S := by exact_mod_cast hpS
    by_contra! hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p : ℤ) ^ e by positivity) hn
    rw [hfactor] at hnonpos
    linarith
  have hp1 : 1 ≤ p := by omega
  have hcLt : 2 * (p - 1) * m < p * S := by
    have hcZ' := sub_pos.mp hcZ
    exact_mod_cast (show (2 * ((p - 1 : ℕ) : ℤ) * m) < (p : ℤ) * S by
      rw [Nat.cast_sub hp1]
      exact hcZ')
  have hcpos : 0 < c := Nat.sub_pos_of_lt hcLt
  have hdEq : d = p ^ e * c := by
    have hpd : p ≤ S + 1 := by omega
    dsimp [d, c]
    zify [hpd, hcLt.le, hp1]
    exact hfactor.symm
  have hcnd : ¬ p ∣ c := by
    intro hpc
    have hcSum : c + 2 * (p - 1) * m = p * S := Nat.sub_add_cancel hcLt.le
    have hdvd := Nat.dvd_sub (dvd_mul_right p S) hpc
    rw [← hcSum, Nat.add_sub_cancel_left] at hdvd
    rcases hp.dvd_mul.mp hdvd with hdiv | hdiv
    · rcases hp.dvd_mul.mp hdiv with hdiv | hdiv
      · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)) hdiv
      · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1) (by omega)) hdiv
    · exact hpnd hdiv
  have hv : d.factorization p = e := by
    rw [hdEq, Nat.factorization_mul hpow.ne' hcpos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hcnd, add_zero]
  have he4 : 4 ≤ e := by
    obtain ⟨a, ha⟩ := heEven
    omega
  have hExcluded := hLarge p m hp hpo hmo hmsq hmCard hsmall
  change 4 ≤ d.factorization p → Even (d.factorization p) →
    d / p ^ d.factorization p ≠ c at hExcluded
  rw [hv] at hExcluded
  apply hExcluded he4 heEven
  rw [hdEq, Nat.mul_div_cancel_left _ hpow]

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R2
