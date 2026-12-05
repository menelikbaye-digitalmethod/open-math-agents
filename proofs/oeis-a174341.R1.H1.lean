import OMAReductions.R_oeis_a174341_R1

namespace NumIdentity

/-- With `X = N m + D` and `N, D` coprime, `m ^ 2` and `D m` have the same gcd with `X`:
`D m = m X - N m ^ 2` and `m ^ 2 = a m X + (b m - a) D m` for a Bézout pair `a N + b D = 1`. -/
theorem gcd_eq (N D m X : ℤ) (hc : IsCoprime N D) (hX : X = N * m + D) :
    Int.gcd (m ^ 2) X = Int.gcd (D * m) X := by
  obtain ⟨a, b, hab⟩ := hc
  apply Nat.dvd_antisymm <;> apply Int.dvd_gcd _ (Int.gcd_dvd_right _ _)
  · rw [show D * m = m * X - N * m ^ 2 by rw [hX]; ring]
    exact dvd_sub ((Int.gcd_dvd_right _ _).mul_left _) ((Int.gcd_dvd_left _ _).mul_left _)
  · rw [show m ^ 2 = a * m * X + (b * m - a) * (D * m) by linear_combination (-m ^ 2) * hab - a * m * hX]
    exact dvd_add ((Int.gcd_dvd_right _ _).mul_left _) ((Int.gcd_dvd_left _ _).mul_left _)

theorem key (r : ℚ) (m : ℕ) (hm : 0 < m) :
    ((r.num : ℚ) / (m : ℚ) + (r.den : ℚ) / (m : ℚ) ^ 2).num = (r + 1 / (m : ℚ)).num := by
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have e1 : (r.num : ℚ) / m + r.den / m ^ 2 = Rat.divInt (r.num * m + r.den) ((m : ℤ) ^ 2) := by
    rw [Rat.divInt_eq_div]; push_cast; field_simp
  have e2 : r + 1 / (m : ℚ) = Rat.divInt (r.num * m + r.den) (r.den * m) := by
    rw [Rat.divInt_eq_div]; conv_lhs => rw [← Rat.num_div_den r]
    push_cast; field_simp
  rw [e1, e2, Rat.num_divInt, Rat.num_divInt, Int.sign_eq_one_of_pos (by positivity),
    Int.sign_eq_one_of_pos (by positivity),
    gcd_eq r.num r.den _ _ (Int.isCoprime_iff_gcd_eq_one.2 r.reduced) rfl]

end NumIdentity

theorem OMA.solution : OMA.R_oeis_a174341_R1.H1 := by
  intro n
  unfold OMA.S_oeis_a174341.q OMA.S_oeis_a174341.a
  have h := NumIdentity.key (bernoulli' n) (n + 1) (Nat.succ_pos n)
  push_cast at h
  exact h
