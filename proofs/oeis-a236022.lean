import OMAStatements.S_oeis_a236022

-- Problem: A236022: composite numbers sorted by gamma(n) = log_2(n+1) - log_tau(n)(sigma(n))
-- Upstream: formal-conjectures statements/oeis-a236022.lean:0 (declaration OMA.S_oeis_a236022.main)
-- Credit: @renatocastro33
-- Refutation: 4383653 = 109 * 131 * 307 and 5379938 = 2 * 41 * 65609 both have 8 divisors, and
-- 4383654 ^ 3 * sigma(5379938) = 5379939 ^ 3 * sigma(4383653), so their gamma values are equal.

namespace A236022

open ArithmeticFunction

theorem sigma_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h1 : p.Coprime q) (h2 : (p * q).Coprime r) :
    sigma 1 (p * q * r) = (p + 1) * (q + 1) * (r + 1) := by
  have hs (x : ℕ) (hx : x.Prime) : sigma 1 x = x + 1 := by
    rw [sigma_one_apply, Nat.Prime.sum_divisors hx]
  rw [isMultiplicative_sigma.map_mul_of_coprime h2, isMultiplicative_sigma.map_mul_of_coprime h1,
    hs p hp, hs q hq, hs r hr]

theorem card_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h1 : p.Coprime q) (h2 : (p * q).Coprime r) : (p * q * r).divisors.card = 8 := by
  have hc (x : ℕ) (hx : x.Prime) : x.divisors.card = 2 := by
    rw [Nat.Prime.divisors hx, Finset.card_pair hx.one_lt.ne]
  rw [h2.card_divisors_mul, h1.card_divisors_mul, hc p hp, hc q hq, hc r hr]

theorem sigma_m : sigma 1 4383653 = 4472160 := by
  have h := sigma_three (p := 109) (q := 131) (r := 307) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem sigma_n : sigma 1 5379938 = 8266860 := by
  have h := sigma_three (p := 2) (q := 41) (r := 65609) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem card_m : (4383653 : ℕ).divisors.card = 8 :=
  card_three (p := 109) (q := 131) (r := 307) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem card_n : (5379938 : ℕ).divisors.card = 8 :=
  card_three (p := 2) (q := 41) (r := 65609) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem gamma_eq : OMA.S_oeis_a236022.gamma 4383653 = OMA.S_oeis_a236022.gamma 5379938 := by
  unfold OMA.S_oeis_a236022.gamma
  rw [sigma_m, sigma_n, card_m, card_n]
  have hl : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have key : 3 * Real.log 4383654 + Real.log 8266860 =
      3 * Real.log 5379939 + Real.log 4472160 := by
    have e : ((4383654 : ℝ) ^ 3 * 8266860) = 5379939 ^ 3 * 4472160 := by norm_num
    have := congrArg Real.log e
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  simp only [Real.logb]
  push_cast
  rw [show (4383653 : ℝ) + 1 = 4383654 by norm_num, show (5379938 : ℝ) + 1 = 5379939 by norm_num, hl]
  field_simp
  linarith

end A236022

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a236022.main) := by
  intro h
  have := h 4383653 5379938 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    A236022.gamma_eq
  norm_num at this
