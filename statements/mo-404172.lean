import Mathlib

/-!
# What does this exponential sum evaluate to?

Source: https://mathoverflow.net/questions/404172
Credit: @marcusbuffett
-/

namespace OMA.S_mo_404172

open scoped BigOperators

open Polynomial

noncomputable def root (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))

def exponents (k q b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun a => a.Coprime k ∧ a % q = b % q

noncomputable def phasePolynomial (h l k q b : ℕ) : ℚ[X] :=
  ∑ a ∈ exponents k q b, X ^ (h * l * a)

noncomputable def phaseRemainder (h l k q b : ℕ) : ℚ[X] :=
  (phasePolynomial h l k q b) %ₘ (cyclotomic k ℚ)

theorem main : ∀ (h k l q b : ℕ), 0 < k → 0 < l → 0 < q →
    b.Coprime q → h.Coprime (l / k.gcd l) → (k / k.gcd l).Coprime l →
    let k' := k / k.gcd l
    let l' := l / k.gcd l
    let S := ∑ a ∈ exponents k' q b,
      Complex.exp (2 * Real.pi * Complex.I * (h * l' * a : ℕ) / (k' : ℂ))
    S = aeval (root k') (phaseRemainder h l' k' q b) ∧
      (S ≠ 0 ↔ phaseRemainder h l' k' q b ≠ 0) := by
  sorry

end OMA.S_mo_404172
