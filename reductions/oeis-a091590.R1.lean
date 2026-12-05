import OMAStatements.S_oeis_a091590
import Mathlib

/-!
# Reduction of OEIS A091590: separate arithmetic denominator growth from Euclidean length

The harmonic number and continued-fraction length are exactly those of the official statement.
`H1` isolates the growth of its reduced rational denominator along decimal indices.
`H2` is the individualized continued-fraction problem, normalized by the logarithm of that
denominator. No generic average-case theorem about rational continued fractions is assumed.
The reduction proves that these limits compose, and conversely that, conditional on `H1`,
`H2` is equivalent to the original limit. It also verifies eventual nonvanishing of the
logarithmic denominator used in this normalization.

Source: https://oeis.org/A091590 (Cloitre's conjecture, 2002).
-- Credit: @marbin2050
-/

namespace OMA.R_oeis_a091590_R1

open Filter Topology Real OMA.S_oeis_a091590

/-- Arithmetic growth of the reduced denominator of the harmonic number. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => log ((H (10 ^ n)).den : ℝ) / (10 : ℝ) ^ n) atTop (𝓝 1)

/-- The Euclidean-length conjecture along the particular harmonic rationals. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (a n : ℝ) / log ((H (10 ^ n)).den : ℝ)) atTop
    (𝓝 (12 * log 2 / π ^ 2))

lemma eventually_log_den_ne_zero (h₁ : H1) :
    ∀ᶠ n : ℕ in atTop, log ((H (10 ^ n)).den : ℝ) ≠ 0 := by
  filter_upwards [h₁.eventually_ne one_ne_zero] with n hn
  intro hz
  exact hn (by simp [hz])

lemma eventually_den_ge_two (h₁ : H1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (H (10 ^ n)).den := by
  filter_upwards [eventually_log_den_ne_zero h₁] with n hn
  by_contra h
  have hd : (H (10 ^ n)).den = 1 := by
    have := Rat.den_pos (H (10 ^ n))
    omega
  exact hn (by simp [hd])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091590.main := by
  intro h₁ h₂
  have ht := h₂.mul h₁
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_log_den_ne_zero h₁] with n hn
  exact div_mul_div_cancel₀ hn

/-- Under the arithmetic hypothesis, changing the normalization loses no information. -/
theorem normalized_length_iff (h₁ : H1) : H2 ↔ type_of% @OMA.S_oeis_a091590.main := by
  refine ⟨main h₁, ?_⟩
  intro ht
  have hd := ht.div h₁ one_ne_zero
  simp only [div_one] at hd
  apply hd.congr'
  exact Filter.Eventually.of_forall fun n =>
    div_div_div_cancel_right₀ (by positivity : (10 : ℝ) ^ n ≠ 0) _ _

end OMA.R_oeis_a091590_R1
