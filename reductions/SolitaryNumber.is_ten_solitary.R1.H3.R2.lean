import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1

/-!
# Reduction by the 5-adic valuation of a divisor sum

Multiples of 225 are treated by an abundancy bound. The 5-adic valuation of
 the square cofactor's divisor sum determines the power of 5 in the remaining case.
-/

-- Reduction SolitaryNumber.is_ten_solitary.R1.H3.R2 of step SolitaryNumber.is_ten_solitary.R1.H3
-- Credit: @Alewawa

namespace OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The quotient of a positive multiple of 225 with abundancy at most 9/5
is coprime to 195. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Nat.abundancyIndex (225 * n) ≤ (9 : ℚ) / 5 → Nat.Coprime 195 n

/-- The square cofactor cannot satisfy the divisor-sum identity with odd 5-adic valuation. -/
def H2 : Prop :=
  ∀ b : ℕ, Nat.Coprime b 30 →
    let s := σ 1 (b ^ 2)
    let e := s.factorization 5
    Odd e → 25 * s ≠ 36 * b ^ 2 + s / 5 ^ e

theorem main : H1 → H2 → OMA.R_SolitaryNumber_is_ten_solitary_R1.H3 := by
  intro h1 h2 m hmOdd hmSquare heq
  have h5m : 5 ∣ m := by omega
  have p5 : Nat.Prime 5 := by decide
  obtain ⟨r, hr⟩ := hmSquare
  have hm : m = r ^ 2 := by simpa [pow_two] using hr
  have hr0 : r ≠ 0 := by
    intro h
    exact hmOdd.pos.ne' (by simp [hm, h])
  have h5r : 5 ∣ r := by
    rw [hm, pow_two] at h5m
    exact ((Nat.Prime.dvd_mul p5).mp h5m).elim id id
  by_cases h3m : 3 ∣ m
  · have h3r : 3 ∣ r := by
      rw [hm, pow_two] at h3m
      exact ((Nat.Prime.dvd_mul Nat.prime_three).mp h3m).elim id id
    have h15r : 15 ∣ r := by omega
    have h225m : 225 ∣ m := by
      rw [hm]
      exact pow_dvd_pow_of_dvd h15r 2
    obtain ⟨n, hn⟩ := h225m
    have hn0 : 0 < n :=
      Nat.pos_of_ne_zero fun hz => hmOdd.pos.ne' (by simp [hn, hz])
    have hab : Nat.abundancyIndex (225 * n) ≤ (9 : ℚ) / 5 := by
      rw [← hn, Nat.abundancyIndex, ← sigma_one_apply,
        div_le_div_iff₀ (by exact_mod_cast hmOdd.pos) (by norm_num)]
      exact le_of_eq (by exact_mod_cast (show σ 1 m * 5 = 9 * m by omega))
    have hc := h1 n hn0 hab
    have hc225 : Nat.Coprime 225 n :=
      (hc.coprime_dvd_left (by decide : 15 ∣ 195)).pow_left 2
    have h13 : ¬ 13 ∣ n := (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mp
      (hc.coprime_dvd_left (by decide : 13 ∣ 195))
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime hc225] at heq
    have h403 : σ 1 225 = 403 := by decide
    rw [h403] at heq
    exact h13 (by omega)
  set a := r.factorization 5
  set b := r / 5 ^ a
  have ha : 0 < a := p5.factorization_pos_of_dvd hr0 h5r
  have hrSplit : 5 ^ a * b = r := Nat.ordProj_mul_ordCompl_eq_self r 5
  have hb5 : Nat.Coprime 5 b := Nat.coprime_ordCompl p5 hr0
  have hbm : b ∣ m := by
    rw [hm, pow_two, ← hrSplit]
    exact dvd_mul_of_dvd_left (dvd_mul_left b (5 ^ a)) _
  have hb2 : Nat.Coprime 2 b :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (Nat.not_even_iff_odd.mpr hmOdd) (even_iff_two_dvd.mpr (h.trans hbm))
  have hb3 : Nat.Coprime 3 b :=
    Nat.prime_three.coprime_iff_not_dvd.mpr fun h => h3m (h.trans hbm)
  have hb30 : Nat.Coprime b 30 := (hb2.mul_left (hb3.mul_left hb5)).symm
  have hmSplit : m = 5 ^ (2 * a) * b ^ 2 := by
    rw [hm, ← hrSplit, mul_pow, ← pow_mul, Nat.mul_comm a 2]
  rw [hmSplit, isMultiplicative_sigma.map_mul_of_coprime (hb5.pow _ _)] at heq
  set s := σ 1 (b ^ 2)
  have hgeom : σ 1 (5 ^ (2 * a)) * 4 + 1 = 5 ^ (2 * a + 1) := by
    rw [sigma_one_apply_prime_pow p5]
    exact geom_sum_mul_add (4 : ℕ) (2 * a + 1)
  set e := 2 * a - 1
  have he : e + 1 = 2 * a := by omega
  have heOdd : Odd e := ⟨a - 1, by omega⟩
  have hpow : 5 ^ (2 * a) = 5 ^ e * 5 := by rw [← he, pow_succ]
  have hgeom' : σ 1 (5 ^ (2 * a)) * 4 + 1 = 5 ^ e * 25 := by
    rw [hgeom, pow_succ, hpow]
    ring
  have hs : (5 ^ e * 25) * s = 5 ^ e * (36 * b ^ 2) + s := by
    rw [← hgeom']
    conv_rhs at heq => rw [hpow]
    nlinarith only [heq]
  have hd : 5 ^ e ∣ s := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right (5 ^ e) (36 * b ^ 2))).mpr
    rw [← hs, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨q, hq⟩ := hd
  have hqs : 25 * s = 36 * b ^ 2 + q := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ e)
    calc
      5 ^ e * (25 * s) = (5 ^ e * 25) * s := by rw [mul_assoc]
      _ = 5 ^ e * (36 * b ^ 2) + s := hs
      _ = 5 ^ e * (36 * b ^ 2 + q) := by rw [Nat.mul_add, ← hq]
  have hbpow := hb5.pow_right 2
  have hq5 : ¬ 5 ∣ q := by
    intro h
    have h' : 5 ∣ b ^ 2 := by omega
    exact (p5.coprime_iff_not_dvd.mp hbpow) h'
  have hsFac : s.factorization 5 = e := by
    rw [hq, Nat.factorization_mul (by positivity) (by
      intro h
      exact hq5 (h ▸ dvd_zero 5))]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self p5,
      Nat.factorization_eq_zero_of_not_dvd hq5, add_zero]
  apply h2 b hb30 (hsFac.symm ▸ heOdd)
  change 25 * s = 36 * b ^ 2 + s / 5 ^ s.factorization 5
  rw [hsFac, hqs]
  congr 1
  rw [hq, Nat.mul_div_cancel_left _ (by positivity)]

end OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2
