import OMAStatements.S_wp_find_the_value_of_the_de_bruijn_newman_constant

-- Reduction wp-find-the-value-of-the-de-bruijn-newman-constant.R1 of Find the value of the De Bruijn–Newman constant.
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1

/-- Rodgers-Tao (Newman conjecture): for every `t < 0` the function
`H_t(z) = ∫₀^∞ e^{t u²} Φ(u) cos(z u) du` has a non-real zero. -/
def H1 : Prop :=
  ∀ t : ℝ, t < 0 → ∃ z : ℂ,
    (∫ u in Set.Ioi (0 : ℝ), (((Real.exp (t * u ^ 2) : ℝ) : ℂ) *
      (((∑' n : ℕ, ((2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
        3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)))) : ℝ) : ℂ)) *
      Complex.cos (z * u)) = 0 ∧ z.im ≠ 0

/-- The Riemann Hypothesis, in Mathlib's formulation. -/
def H2 : Prop := RiemannHypothesis

/-- Riemann's integral representation of the xi function: `H_0(z)` is a nonzero multiple
of `ξ(1/2 + i z/2)`, where `ξ(s) = (1/2) (s (s-1) Λ₀(s) + 1)` is the entire completed
zeta function (true with constant `1/8`). -/
def H3 : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
    (∫ u in Set.Ioi (0 : ℝ), (((Real.exp (0 * u ^ 2) : ℝ) : ℂ) *
      (((∑' n : ℕ, ((2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
        3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)))) : ℝ) : ℂ)) *
      Complex.cos (z * u)) =
    c * ((1 / 2 : ℂ) * ((1 / 2 + Complex.I * z / 2) * ((1 / 2 + Complex.I * z / 2) - 1) *
      completedRiemannZeta₀ (1 / 2 + Complex.I * z / 2) + 1))

open OMA.S_wp_find_the_value_of_the_de_bruijn_newman_constant

theorem xi_eq_of_ne (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1) =
      (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta s) := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have e1 : s * (s - 1) * (1 / s) = s - 1 := by
    calc s * (s - 1) * (1 / s) = (s - 1) * (s * (1 / s)) := by ring
      _ = (s - 1) * 1 := by rw [mul_one_div_cancel h0]
      _ = s - 1 := mul_one _
  have e2 : s * (s - 1) * (1 / (1 - s)) = -s := by
    calc s * (s - 1) * (1 / (1 - s)) = -s * ((1 - s) * (1 / (1 - s))) := by ring
      _ = -s * 1 := by rw [mul_one_div_cancel h1']
      _ = -s := mul_one _
  have e3 : s * (s - 1) * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) =
      s * (s - 1) * completedRiemannZeta₀ s - s * (s - 1) * (1 / s)
        - s * (s - 1) * (1 / (1 - s)) := by ring
  rw [completedRiemannZeta_eq, e3, e1, e2]
  ring

theorem completedRiemannZeta_eq_zero_of_xi_eq_zero {s : ℂ}
    (h : (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1) = 0) :
    s ≠ 0 ∧ s ≠ 1 ∧ completedRiemannZeta s = 0 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at h
  have h1 : s ≠ 1 := by
    rintro rfl
    norm_num at h
  refine ⟨h0, h1, ?_⟩
  rw [xi_eq_of_ne s h0 h1] at h
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2 : s * (s - 1) * completedRiemannZeta s = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · norm_num at h'
    · exact h'
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 h0
    · exact absurd h4 h1'
  · exact h3

theorem completedRiemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s ≠ 0 := by
  have h0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [riemannZeta_def_of_ne_zero h0] at hz
  intro hc
  rw [hc, zero_div] at hz
  exact hz rfl

theorem re_eq_half_of_xi_eq_zero (hRH : RiemannHypothesis) {s : ℂ}
    (h : (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1) = 0) :
    s.re = 1 / 2 := by
  obtain ⟨h0, h1, hL⟩ := completedRiemannZeta_eq_zero_of_xi_eq_zero h
  refine hRH s ?_ ?_ h1
  · rw [riemannZeta_def_of_ne_zero h0, hL, zero_div]
  · rintro ⟨n, hn⟩
    have hre : (1 - s) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by
      rw [hn]
      push_cast
      ring
    have h3 : completedRiemannZeta (1 - s) ≠ 0 := by
      apply completedRiemannZeta_ne_zero_of_one_lt_re
      rw [hre, Complex.ofReal_re]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [completedRiemannZeta_one_sub] at h3
    exact h3 hL

theorem half_add_I_mul_re (z : ℂ) : (1 / 2 + Complex.I * z / 2).re = 1 / 2 - z.im / 2 := by
  have key : (1 / 2 + Complex.I * z / 2) =
      (((1 / 2 - z.im / 2 : ℝ)) : ℂ) + ((z.re / 2 : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    linear_combination ((z.im : ℂ) / 2) * Complex.I_sq
  rw [key, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_find_the_value_of_the_de_bruijn_newman_constant.main := by
  intro hRT hRH hXi
  obtain ⟨c, hc, hXi'⟩ := hXi
  have hRT' : ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := hRT
  have hXi'' : ∀ z : ℂ, H 0 z = c * ((1 / 2 : ℂ) * ((1 / 2 + Complex.I * z / 2) *
      ((1 / 2 + Complex.I * z / 2) - 1) * completedRiemannZeta₀ (1 / 2 + Complex.I * z / 2) + 1)) :=
    hXi'
  have hzero : ∀ z : ℂ, H 0 z = 0 → z.im = 0 := by
    intro z hz
    rw [hXi'' z] at hz
    have hxi := (mul_eq_zero.mp hz).resolve_left hc
    have hre := re_eq_half_of_xi_eq_zero hRH hxi
    rw [half_add_I_mul_re] at hre
    linarith
  have hlb : ∀ t ∈ {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0}, (0 : ℝ) ≤ t := by
    intro t ht
    by_contra hneg
    obtain ⟨z, hz, hzim⟩ := hRT' t (not_le.mp hneg)
    exact hzim (ht z hz)
  have hmem : (0 : ℝ) ∈ {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0} := hzero
  show sInf {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0} = 0
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem) (le_csInf ⟨0, hmem⟩ hlb)

end OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1
