import OMAStatements.S_oeis_a189827
import Mathlib

open Polynomial

namespace OMA.R_oeis_a189827_R1

private theorem primeTwoInt : Prime (2 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)

private theorem irreduciblePowerMinusTwo (m : ℕ) (hm : 0 < m) :
    Irreducible (X ^ m - C 2 : Polynomial ℤ) := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hI : I.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2 primeTwoInt
  have hm' : m ≠ 0 := hm.ne'
  apply Polynomial.irreducible_of_eisenstein_criterion hI
  · rw [leadingCoeff_X_pow_sub_C hm]
    change (1 : ℤ) ∉ Ideal.span {(2 : ℤ)}
    rw [Ideal.mem_span_singleton]
    decide
  · intro i hi
    rw [degree_X_pow_sub_C hm] at hi
    have hil : i < m := by exact_mod_cast hi
    have hij : i ≠ m := hil.ne
    change (X ^ m - C 2 : Polynomial ℤ).coeff i ∈ Ideal.span {(2 : ℤ)}
    rw [Ideal.mem_span_singleton]
    by_cases hi₀ : i = 0
    · subst i
      simp only [coeff_sub, coeff_X_pow, hij, if_false, coeff_C, if_true, zero_sub]
      decide
    · simp only [coeff_sub, coeff_X_pow, coeff_C, hij, hi₀, if_false, sub_zero, dvd_zero]
  · rw [degree_X_pow_sub_C hm]
    exact_mod_cast hm
  · change (X ^ m - C 2 : Polynomial ℤ).coeff 0 ∉ (Ideal.span {(2 : ℤ)}) ^ 2
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [coeff_sub, coeff_X_pow, coeff_C, (Ne.symm hm'), if_false, if_true, zero_sub]
    decide
  · exact (monic_X_pow_sub_C _ hm').isPrimitive

private theorem admissibleLinear (e p : ℕ) (hp : p.Prime) :
    ∃ z : ℤ, ¬ (p : ℤ) ∣ z * ((3 : ℤ) ^ e * z + (-2)) := by
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  by_cases hplus : (p : ℤ) ∣ (3 : ℤ) ^ e - 2
  · refine ⟨-1, ?_⟩
    intro hminus
    simp only [mul_neg_one, neg_one_mul, dvd_neg] at hminus
    have hf : (p : ℤ) ∣ 4 := by
      have hh := hplus.add hminus
      have hneg := (dvd_neg.mpr hh)
      rwa [show -((3 : ℤ) ^ e - 2 + (-(3 : ℤ) ^ e + -2)) = 4 by ring] at hneg
    have h2 : (p : ℤ) ∣ 2 := by
      have hf' : (p : ℤ) ∣ (2 : ℤ) * 2 := by simpa using hf
      exact (hprime.dvd_mul.mp hf').elim id id
    have hp2 : p = 2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (by exact_mod_cast h2)).symm
    subst p
    have hpow : (2 : ℤ) ∣ (3 : ℤ) ^ e := by
      have h := hplus.add (dvd_refl (2 : ℤ))
      simpa using h
    have hthree := primeTwoInt.dvd_of_dvd_pow hpow
    norm_num at hthree
  · exact ⟨1, by simpa [sub_eq_add_neg] using hplus⟩

private theorem primeLinearPair (H : ∀ f g : Polynomial ℤ, Irreducible f → Irreducible g →
    0 < f.leadingCoeff → 0 < g.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ (p : ℤ) ∣ f.eval z * g.eval z) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ (f.eval (x : ℤ)).toNat.Prime ∧ (g.eval (x : ℤ)).toNat.Prime) (e B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime := by
  let g : Polynomial ℤ := C ((3 : ℤ) ^ e) * X + C (-2)
  have hpos : 0 < (3 : ℤ) ^ e := by positivity
  have hcop : IsCoprime (3 : ℤ) (-2) := ⟨1, 1, by norm_num⟩
  have hir : Irreducible g := irreducible_C_mul_X_add_C hpos.ne'
    (hcop.pow_left (m := e)).isRelPrime
  have hlead : 0 < g.leadingCoeff := by
    dsimp [g]
    rwa [add_comm, leadingCoeff_add_of_degree_lt (degree_C_lt_degree_C_mul_X hpos.ne'),
      leadingCoeff_C_mul_X]
  have hadm (p : ℕ) (hp : p.Prime) :
      ∃ z : ℤ, ¬ (p : ℤ) ∣ (X : Polynomial ℤ).eval z * g.eval z := by
    simpa [g] using admissibleLinear e p hp
  obtain ⟨p, hp, hprime, hg⟩ := H X g irreducible_X hir (by simp) hlead hadm B
  refine ⟨p, hp, by simpa using hprime, ?_⟩
  change (Int.toNat ((C ((3 : ℤ) ^ e) * X + C (-2) : Polynomial ℤ).eval (p : ℤ))).Prime at hg
  simp only [eval_add, eval_mul, eval_C, eval_X] at hg
  rw [← sub_eq_add_neg] at hg
  change Nat.Prime ((((3 : ℕ) : ℤ) ^ e * (p : ℤ) - ((2 : ℕ) : ℤ)).toNat) at hg
  rw [← Int.natCast_pow, ← Int.natCast_mul] at hg
  simpa only [Int.toNat_sub, Int.toNat_natCast] using hg

private theorem primePowerPair (H : ∀ f g : Polynomial ℤ, Irreducible f → Irreducible g →
    0 < f.leadingCoeff → 0 < g.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ (p : ℤ) ∣ f.eval z * g.eval z) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ (f.eval (x : ℤ)).toNat.Prime ∧ (g.eval (x : ℤ)).toNat.Prime) (m B : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (p ^ m - 2).Prime := by
  let g : Polynomial ℤ := X ^ m - C 2
  have hlead : 0 < g.leadingCoeff := by
    change 0 < (X ^ m - C 2 : Polynomial ℤ).leadingCoeff
    rw [leadingCoeff_X_pow_sub_C hm]
    decide
  have hadm (p : ℕ) (hp : p.Prime) :
      ∃ z : ℤ, ¬ (p : ℤ) ∣ (X : Polynomial ℤ).eval z * g.eval z := by
    refine ⟨1, ?_⟩
    have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    simpa [g] using hprime.not_dvd_one
  obtain ⟨p, hp, hprime, hg⟩ := H X g irreducible_X (irreduciblePowerMinusTwo m hm) (by simp) hlead hadm B
  refine ⟨p, hp, by simpa using hprime, ?_⟩
  change (Int.toNat ((X ^ m - C 2 : Polynomial ℤ).eval (p : ℤ))).Prime at hg
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hg
  change Nat.Prime (((p : ℤ) ^ m - ((2 : ℕ) : ℤ)).toNat) at hg
  rw [← Int.natCast_pow] at hg
  simpa only [Int.toNat_sub, Int.toNat_natCast] using hg

private theorem divisorCountPrimePow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p ^ m).divisors.card = m + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem divisorCountPrime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa using divisorCountPrimePow hp 1

/-- The simultaneous linear prime values needed for even targets. -/
def H1 : Prop :=
  ∀ e B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime

/-- The simultaneous prime and even-power-minus-two values needed for odd targets. -/
def H2 : Prop :=
  ∀ e : ℕ, 0 < e → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p ^ (2 * e) - 2).Prime

/-- The two polynomial pairs yield every even and odd target, respectively. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a189827.main := by
  intro hl hn k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_cases hEven : Even k
  · obtain ⟨j, hj⟩ := hEven
    let e := j - 2
    have hke : k = 2 * e + 4 := by dsimp [e]; omega
    obtain ⟨p, hp, hprime, hother⟩ := hl e (max (B + 2) 3)
    have hB : B + 2 < p := (le_max_left _ _).trans_lt hp
    have h3 : 3 < p := (le_max_right _ _).trans_lt hp
    have hcop := ((Nat.coprime_primes Nat.prime_three hprime).2 (by omega)).pow_left e
    have hpw : p ≤ 3 ^ e * p := by
      have hpow : 1 ≤ (3 : ℕ) ^ e := Nat.succ_le_of_lt (by positivity)
      simpa using Nat.mul_le_mul_right p hpow
    let n := 3 ^ e * p - 1
    refine ⟨n, ⟨by dsimp [n]; omega, ?_⟩, by dsimp [n]; omega⟩
    dsimp [n]
    rw [show 3 ^ e * p - 1 - 1 = 3 ^ e * p - 2 by omega,
      show 3 ^ e * p - 1 + 1 = 3 ^ e * p by omega, divisorCountPrime hother,
      hcop.card_divisors_mul, divisorCountPrimePow Nat.prime_three, divisorCountPrime hprime]
    omega
  · have hOdd : Odd k := (Nat.not_even_iff_odd).mp hEven
    obtain ⟨j, hj⟩ := hOdd
    let m := 2 * (j - 1)
    have hkm : k = m + 3 := by dsimp [m]; omega
    have he : 0 < j - 1 := by omega
    have hm : 0 < m := by dsimp [m]; omega
    obtain ⟨p, hp, hprime, hother⟩ := hn (j - 1) he (B + 2)
    change (p ^ m - 2).Prime at hother
    have hpw : p ≤ p ^ m := by
      simpa using Nat.pow_le_pow_right hprime.pos (show 1 ≤ m by omega)
    let n := p ^ m - 1
    refine ⟨n, ⟨by dsimp [n]; omega, ?_⟩, by dsimp [n]; omega⟩
    dsimp [n]
    rw [show p ^ m - 1 - 1 = p ^ m - 2 by omega,
      show p ^ m - 1 + 1 = p ^ m by omega, divisorCountPrime hother, divisorCountPrimePow hprime]
    omega

/-- The two-polynomial form of Schinzel's Hypothesis H suffices. The
irreducibility and admissibility of both families have been verified above. -/
theorem fromSchinzel (H : ∀ f g : Polynomial ℤ, Irreducible f → Irreducible g →
    0 < f.leadingCoeff → 0 < g.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ (p : ℤ) ∣ f.eval z * g.eval z) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ (f.eval (x : ℤ)).toNat.Prime ∧ (g.eval (x : ℤ)).toNat.Prime) :
    type_of% @OMA.S_oeis_a189827.main := by
  apply main (primeLinearPair H)
  intro e he B
  exact primePowerPair H (2 * e) B (by omega)

end OMA.R_oeis_a189827_R1
