import Mathlib

/-!
# Integral involving exponential and Marcum-Q function

Source: MathOverflow question mo-181698, https://mathoverflow.net/questions/181698.

Claim (from the answer by BinhDDT): with Q₁ the first-order Marcum Q-function,
∫₀^∞ exp(-a x²) Q₁(b x, c x) dx
  = ∑_{k ≥ 0} ∑_{l ≥ 0}
      b^(2k+2l) c^(2l) Γ(1/2 + k + 2l) /
      (2^(k+2l+1) l! Γ(l+k+1) (a + (b²+c²)/2)^(1/2+k+2l)).

Here Q₁(α, β) = ∫_β^∞ t exp(-(t² + α²)/2) I₀(α t) dt, and
I₀(z) = ∑_{n ≥ 0} (z/2)^(2n) / (n!)².

The source states no parameter domain. The assumptions a > 0, b > 0, c > 0 are added here.
The double series is stated as an unconditional sum over ℕ × ℕ; its terms are
nonnegative on this domain.

-- Credit: @max-otc
-/

namespace OMA.S_mo_181698

theorem main :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      let I₀ : ℝ → ℝ := fun z =>
        ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2
      let Q₁ : ℝ → ℝ → ℝ := fun α β =>
        ∫ t in Set.Ioi β, t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t)
      HasSum
        (fun p : ℕ × ℕ =>
          let k := p.1
          let l := p.2
          b ^ (2 * k + 2 * l) * c ^ (2 * l)
              * Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) /
            ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ)
              * Real.Gamma ((l : ℝ) + (k : ℝ) + 1)
              * (a + (b ^ 2 + c ^ 2) / 2) ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ))))
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x)) := by
  sorry

end OMA.S_mo_181698
