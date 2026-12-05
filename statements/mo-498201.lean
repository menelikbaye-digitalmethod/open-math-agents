import Mathlib

/-!
# Partial fractions for the reciprocal logarithmic derivative of xi

Source: https://mathoverflow.net/questions/498201/partial-fraction-expansion-for-frac-xi-xis
Credit: @romechenko

We use the real-on-the-real-axis normalization from the first addition
to the post, `Ξ(z) = ξ(1/2 + iz)`. The ratio `Ξ/Ξ'` equals
`-i ξ/ξ'` evaluated at `1/2 + iz`. We pair the two nonzero poles at
each positive height, keep the pole at zero, and state the expansion with
vanishing linear term. Common zeros of `Ξ` and `Ξ'` are removable for
this ratio, with value zero.
-/

namespace OMA.S_mo_498201

open Filter
open scoped BigOperators

/-- Riemann's entire xi function in the critical-line coordinate. -/
noncomputable def Xi (z : ℂ) : ℂ :=
  let s := (1 : ℂ) / 2 + Complex.I * z
  (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

def IsPole (z : ℂ) : Prop :=
  deriv Xi z = 0 ∧ Xi z ≠ 0

noncomputable def pairedTerm (a b : ℝ) (z : ℂ) : ℂ :=
  (b : ℂ) / (z - (a : ℂ)) + (b : ℂ) / (z + (a : ℂ))

theorem main :
    RiemannHypothesis →
    ∃ (a b : ℕ → ℝ) (b₀ : ℝ),
      StrictMono a ∧ (∀ j, 0 < a j) ∧ Tendsto a atTop atTop ∧
      0 < b₀ ∧ Xi 0 / deriv (deriv Xi) 0 = -(b₀ : ℂ) ∧
      (∀ j, 0 < b j ∧ Xi (a j) / deriv (deriv Xi) (a j) = -(b j : ℂ)) ∧
      (∀ z : ℂ, IsPole z ↔ z = 0 ∨ ∃ j, z = (a j : ℂ) ∨ z = -(a j : ℂ)) ∧
      (∀ z : ℂ, ¬ IsPole z → Summable fun j => ‖pairedTerm (a j) (b j) z‖) ∧
      ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ¬ IsPole z) →
        TendstoUniformlyOn
          (fun n z => -(b₀ : ℂ) / z - ∑ j ∈ Finset.range n, pairedTerm (a j) (b j) z)
          (fun z => Xi z / deriv Xi z) atTop K := by
  sorry

end OMA.S_mo_498201
