import Mathlib

/-!
# The exponents in a Moser iteration

Source: https://mathoverflow.net/questions/424659
Credit: @futurum-dev

In the Moser iteration on a bounded open subset of real N-space, write S = 2N/(N−2)
and a = S/2. Starting at r₀ = S, set rₖ₊₁ = a(rₖ + 2 − q). The question asks if
the two exponents (∑ᵢ₌₁ᵏ aⁱ)/rₖ and aᵏr₀/rₖ can blow up as rₖ tends to infinity,
and asks for the geometric sum. The domain and weak solution do not enter either exponent.

Both exponents have finite positive limits. Writing F for the fixed point of the
recurrence and D = r₀ − F, the limits are a/((a−1)D) and r₀/D, respectively.
-/

namespace OMA.S_mo_424659

open Filter Topology

theorem main :
    ∀ (N : ℕ) (_hN : 2 < N),
    let S := 2 * (N : ℝ) / ((N : ℝ) - 2)
    let a := S / 2
    ∀ (γ p q : ℝ), 1 < γ → γ + 2 < S → γ + 2 < p → p < a * (γ + 2) →
      γ + 2 < q → q < min p S →
    ∀ (r : ℕ → ℝ), r 0 = S → (∀ k, r (k + 1) = a * (r k + 2 - q)) →
    let F := a * (q - 2) / (a - 1)
    let D := S - F
    0 < D ∧
    (∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1)) ∧
    Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, a ^ (i + 1)) / r k)
      atTop (𝓝 (a / ((a - 1) * D))) ∧
    Tendsto (fun k : ℕ => a ^ k * r 0 / r k) atTop (𝓝 (S / D)) := by
  sorry

end OMA.S_mo_424659
