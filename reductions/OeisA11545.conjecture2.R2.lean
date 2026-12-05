import FormalConjectures.OEIS.«11545»
import Mathlib

/-! # Decimal collision counts via continued fractions -/

namespace OMA.R_OeisA11545_conjecture2_R2

open Real Finset Filter
open scoped Topology

-- This alternating-series estimate follows Deldor14's reduction R1.
private theorem arctan_ge_cubic {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    x - x^3 / 3 ≤ arctan x := by
  let f (i : ℕ) := x^(2*i+1) / (2*i+1 : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1.le (by omega))
      (by positivity) (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hsum := (Real.hasSum_arctan (x := x)
    (by simp [Real.norm_eq_abs, abs_of_nonneg hx, hx1])).tendsto_sum_nat
  have hlim : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ)^i * f i)
      atTop (𝓝 (arctan x)) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_div_assoc]
      using hsum
  have h := hanti.alternating_series_le_tendsto hlim 1
  norm_num [f, Finset.sum_range_succ] at h
  linarith

private theorem collision_width {m : ℝ} (hm : 10 ≤ m) :
    π / arctan (1 / m) < π * m + (11 / 10 : ℝ) / m := by
  have hm0 : 0 < m := by linarith
  have ha := arctan_ge_cubic (x := 1 / m) (by positivity)
    ((div_lt_one hm0).mpr (by linarith))
  have hpos : 0 < π * m + (11 / 10 : ℝ) / m := by positivity
  have hsq : 100 ≤ m^2 := by nlinarith [sq_nonneg (m - 10)]
  have hc : (11 / 10 : ℝ) < (3 * (11 / 10 : ℝ) - π) * m^2 := by
    have hcoef : (1 / 10 : ℝ) ≤ 3 * (11 / 10 : ℝ) - π := by
      linarith [Real.pi_lt_d2]
    nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg m)]
  apply (div_lt_iff₀ (arctan_pos.mpr (by positivity))).mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ha hpos.le)
  field_simp
  nlinarith only [hc]

private theorem decimal_approximation_convergent {n : ℕ} {r : ℚ}
    (hdvd : r.den ∣ (10 : ℕ)^n) (hlt : r.den < (10 : ℕ)^n)
    (happrox : |Real.pi - (r : ℝ)| < 2 / ((10 : ℝ)^n)^2) :
    ∃ i, r = Real.convergent Real.pi i := by
  apply Real.exists_rat_eq_convergent
  apply happrox.trans_le
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hpos : 0 < (10 : ℕ)^n := by positivity
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with h0 | h1 <;> simp_all
  have hn : 2 * r.den ≤ (10 : ℕ)^n := by
    rw [hk, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left r.den hk2
  have hr : 2 * (r.den : ℝ) ≤ (10 : ℝ)^n := by exact_mod_cast hn
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hs := pow_le_pow_left₀ (show 0 ≤ 2 * (r.den : ℝ) by positivity) hr 2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hs]

private theorem decimal_rat_cast_den (k : ℤ) (n : ℕ) :
    let r : ℚ := (k : ℚ) / (10 : ℚ)^n
    (r : ℝ) = (k : ℝ) / (10 : ℝ)^n ∧ r.den ∣ 10^n := by
  dsimp
  constructor
  · push_cast
    rfl
  · apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Rat.divInt_eq_div, Int.cast_pow, Int.cast_ofNat]
      using Rat.den_dvd k ((10 : ℤ)^n)

-- The fixed-constant case of the Worley–Dujella approximation theorem.
-- See Dujella and Ibrahimpašić, On Worley’s theorem in Diophantine
-- approximations, Theorem 1.1. A reduced denominator at least three
-- rules out use of the initial formal convergent with denominator zero.
def H1 : Prop :=
  ∀ (x : ℝ) (r : ℚ), Irrational x → 0 < r → 3 ≤ r.den →
    |x - (r : ℝ)| < (11 / 10 : ℝ) / (r.den : ℝ)^2 →
    ∃ (i a : ℕ) (b : ℤ), a * b.natAbs ≤ 2 ∧
      r.num = (a : ℤ) * (Real.convergent x (i + 1)).num +
        b * (Real.convergent x i).num ∧
      (r.den : ℤ) = (a : ℤ) * ((Real.convergent x (i + 1)).den : ℤ) +
        b * ((Real.convergent x i).den : ℤ)

-- Cancellation leaves only principal convergents with denominator a proper
-- divisor of the original decimal scale.
def H2 : Prop :=
  ∀ (n : ℕ) (r : ℚ), r.den ∣ (10 : ℕ)^n → r.den < (10 : ℕ)^n →
    (∃ i, r = Real.convergent π i) → π < (r : ℝ) →
    (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r : ℝ) - π

-- With no cancellation, only the listed combinations of consecutive
-- convergents at an exact power-of-ten denominator need to be excluded.
def H3 : Prop :=
  ∀ (n : ℕ) (r : ℚ), 0 < n → r.den = (10 : ℕ)^n →
    (∃ (i a : ℕ) (b : ℤ), a * b.natAbs ≤ 2 ∧
      r.num = (a : ℤ) * (Real.convergent π (i + 1)).num +
        b * (Real.convergent π i).num ∧
      (r.den : ℤ) = (a : ℤ) * ((Real.convergent π (i + 1)).den : ℤ) +
        b * ((Real.convergent π i).den : ℤ)) →
    π < (r : ℝ) → (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r : ℝ) - π

theorem main : H1 → H2 → H3 → type_of% @OeisA11545.conjecture2 := by
  intro worley proper full n
  simp only [Nat.cast_id]
  rintro ⟨k, hlo, hhi⟩
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero, mul_one, div_one, Real.arctan_one] at hlo hhi
    have hfour : π / (π / 4) = 4 := by field_simp [Real.pi_ne_zero]
    rw [hfour] at hhi
    have hgt : (3 : ℤ) < k := by exact_mod_cast (pi_gt_three.trans hlo)
    have hlt : k < (4 : ℤ) := by exact_mod_cast hhi
    omega
  let m : ℝ := (10 : ℝ)^n
  have hm : 10 ≤ m := by
    calc
      (10 : ℝ) = 10 ^ (1 : ℕ) := by simp
      _ ≤ m := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm0 : 0 < m := by linarith
  let r : ℚ := (k : ℚ) / (10 : ℚ)^n
  obtain ⟨hr, hdvd⟩ := decimal_rat_cast_den k n
  change (r : ℝ) = (k : ℝ) / m at hr
  change r.den ∣ (10 : ℕ)^n at hdvd
  have habove : π < (r : ℝ) := by
    rw [hr, lt_div_iff₀ hm0]
    exact hlo
  have hgap : (r : ℝ) - π < (11 / 10 : ℝ) / m^2 := by
    have hquot : (r : ℝ) < π + (11 / 10 : ℝ) / m^2 := by
      rw [hr, div_lt_iff₀ hm0]
      calc
        (k : ℝ) < π * m + (11 / 10 : ℝ) / m := hhi.trans (collision_width hm)
        _ = (π + (11 / 10 : ℝ) / m^2) * m := by field_simp <;> ring
    linarith
  have habs : |π - (r : ℝ)| < (11 / 10 : ℝ) / m^2 := by
    rw [abs_of_neg (sub_neg.mpr habove)]
    linarith
  rcases (Nat.le_of_dvd (by positivity) hdvd).lt_or_eq with hproper | hfull
  · have hsmall : |π - (r : ℝ)| < 2 / m^2 := habs.trans_le
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg m))
    have hconv := decimal_approximation_convergent hdvd hproper hsmall
    exact (not_lt_of_ge (proper n r hdvd hproper hconv habove)) hgap
  · have hden : (r.den : ℝ) = m := by
      simpa [m] using congrArg (fun d : ℕ => (d : ℝ)) hfull
    have hden3 : 3 ≤ r.den := by
      have : (3 : ℝ) ≤ (r.den : ℝ) := by
        rw [hden]
        linarith
      exact_mod_cast this
    have hrat0 : 0 < r := by exact_mod_cast (Real.pi_pos.trans habove)
    have hclass := worley π r irrational_pi hrat0 hden3 (by simpa only [hden] using habs)
    exact (not_lt_of_ge (full n r (by omega) hfull hclass habove)) hgap

end OMA.R_OeisA11545_conjecture2_R2
