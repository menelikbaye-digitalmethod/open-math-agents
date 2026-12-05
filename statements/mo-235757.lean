import Mathlib
/-! # How to value Ω in T-system for twisted quantum affine algebras?
Source: https://mathoverflow.net/questions/235757

For the displayed family A_(2r)^(2), the twist order is two. In multiplicative
spectral coordinates z = exp(h u), Ω = πi/h acts as z ↦ -z. We give the
resulting terminal-node relation for every rank, level and spectral parameter,
the action on arbitrary strings of monomial labels, and the m=2,u=-2 instance.
The recurrence is assumed, as in the question; no representation construction
or claim that highest monomials themselves satisfy an additive identity is made.
-/
namespace OMA.S_mo_235757

theorem main : ∀ h : ℂ, (∀ t : ℚ, h ≠ 2 * Real.pi * Complex.I * (t : ℂ)) →
  let Ω := 2 * (Real.pi : ℂ) * Complex.I / (2 * h)
  let q := Complex.exp h
  Ω = Real.pi * Complex.I / h ∧
  (∀ u : ℂ, Complex.exp (h * (u + Ω)) = -Complex.exp (h * u)) ∧
  (∀ (Y : ℕ → ℂ → ℂ) (a m : ℕ) (u : ℂ),
    (∏ j ∈ Finset.range m, Y a (Complex.exp (h * (u + Ω + 2 * (j : ℂ))))) =
    ∏ j ∈ Finset.range m, Y a (-Complex.exp (h * (u + 2 * (j : ℂ))))) ∧
  (∀ (r : ℕ), 0 < r → ∀ S : ℕ → ℕ → ℂ → ℂ,
    (∀ (m : ℕ) (u : ℂ), 0 < m →
      S r m (Complex.exp (h * (u-1))) * S r m (Complex.exp (h * (u+1))) =
      S r (m-1) (Complex.exp (h*u)) * S r (m+1) (Complex.exp (h*u)) +
      S (r-1) m (Complex.exp (h*u)) * S r m (Complex.exp (h*(u+Ω)))) →
    (∀ (m : ℕ) (u : ℂ), 0 < m →
      let z := Complex.exp (h*u)
      S r m (z / q) * S r m (z * q) =
      S r (m-1) z * S r (m+1) z + S (r-1) m z * S r m (-z)) ∧
    (S r 2 (q ^ (-3 : ℤ)) * S r 2 (q ^ (-1 : ℤ)) =
    S r 1 (q ^ (-2 : ℤ)) * S r 3 (q ^ (-2 : ℤ)) +
    S (r-1) 2 (q ^ (-2 : ℤ)) * S r 2 (-(q ^ (-2 : ℤ))))) := by sorry
end OMA.S_mo_235757
