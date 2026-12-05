import FormalConjectures.Wikipedia.ElliottHalberstamConjecture

-- Reduction ElliottHalberstamConjecture.elliott_halberstam.R1 of step ElliottHalberstamConjecture.elliott_halberstam
-- Credit: @Oceanswave

/-!
# Discrete Exponent, Integer Log-Power, and Constant-Free Asymptotic Reduction for Elliott–Halberstam

Eliminates all three real parameters `(θ, A, C)` and all small-`x` boundary values from the
Elliott–Halberstam conjecture:
1. Monotonicity of `∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, E x q` in `θ` (using `0 ≤ E x q` for `q ≥ 1`)
   reduces arbitrary `θ < 1` to discrete rational exponents `1 - 1 / ((k : ℝ) + 2)`.
2. Since `1 < Real.log x` for `x ≥ 3`, monotonicity of `(Real.log x) ^ A` reduces arbitrary
   `A > 0` to natural exponents `m : ℕ`.
3. Eliminates the multiplicative constant `C > 0` and finite prefix `3 ≤ x < X₀` by absorbing
   the finite prefix sum into `C ≥ 1`, reducing to a unit-constant asymptotic bound for `x ≥ X₀`.
-/

open ElliottHalberstamConjecture

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1

def H1 : Prop :=
  (∀ k m : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊, E x q ≤
      (x : ℝ) / Real.log (x : ℝ) ^ m) →
  (∀ (θ : ℝ), θ < 1 → ∀ (A : ℝ), 0 < A →
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A)

def H2 : Prop :=
  ∀ k m : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊, E x q ≤
      (x : ℝ) / Real.log (x : ℝ) ^ m

theorem main : H1 → H2 → type_of% @ElliottHalberstamConjecture.elliott_halberstam :=
  fun h1 h2 => h1 h2

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1
