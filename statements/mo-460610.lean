import Mathlib

open scoped BigOperators

/-!
# A question on the averages of Kloosterman sums

Source: https://mathoverflow.net/questions/460610
Credit: @vick33

The dyadic condition is read as `Q < a ≤ 2 * Q` for each summation index `a`,
with `Q` real. The two moduli are required to be coprime.
-/

namespace OMA.S_mo_460610

/-- The classical Kloosterman sum, written using least nonnegative representatives. -/
noncomputable def kloostermanSum (m n q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((m * a + n * ((a : ZMod q)⁻¹).val : ℕ) : ℂ) / (q : ℂ))

/-- Is there a uniform power saving for the dyadic average? -/
theorem main :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 < Q →
      let interval := Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊
      ‖∑ h ∈ interval, ∑ q₁ ∈ interval,
        ∑ q₂ ∈ interval.filter (fun q₂ => Nat.Coprime q₁ q₂),
          kloostermanSum (q₁ + h) 1 q₂ * kloostermanSum (q₂ + h) 1 q₁‖ ≤
        C * Q ^ (4 - δ) := by
  sorry

end OMA.S_mo_460610

