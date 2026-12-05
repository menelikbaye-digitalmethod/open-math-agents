import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R3
import Mathlib

/-!
# A density threshold with an implied constant

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H1.R3.H3` (a statement whose density threshold is `q * exp (-c * (log (log q)) ^ A)`)
to:

1. `H1` (absorbing the constant): for every real `C`, `c > 0` and `A > 0`, eventually
   `C * N * exp (-c * (log (log N)) ^ A) ≤ N * exp (-(c / 2) * (log (log N)) ^ A)`, because
   `(log (log N)) ^ A → ∞`.
2. `H2`: the same statement with the threshold `C * q * exp (-c * (log (log q)) ^ A)` for some
   real constant `C`.

`main` takes `A` and `c / 2`: a set above the new threshold is above the threshold of `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R3_H3_R2

open Filter Real Finset Erdos142
open scoped BigOperators

/-- A constant factor in the density threshold is absorbed by halving the constant in the exponent. -/
def H1 : Prop :=
  ∀ C c A : ℝ, 0 < c → 0 < A → ∀ᶠ N : ℕ in atTop,
    C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤
      (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A)

/-- The statement with an implied constant in the density threshold. -/
def H2 : Prop :=
∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
    ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
      ∀ E : Finset (ZMod q),
        let α : ℝ := (E.card : ℝ) / (q : ℝ)
        let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        C * (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
        (∃ ξ : ZMod q → ZMod q,
          (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
          c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
        ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R3.H3 := by
  intro h1 h2 c₁ K₁ hc₁
  obtain ⟨A, c, C, hA, hc, hev⟩ := h2 c₁ K₁ hc₁
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  filter_upwards [hev, h1 C c A hc (by linarith)] with q hq hC
  intro _ E α f hlt
  exact hq E (lt_of_le_of_lt hC hlt)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R3_H3_R2
