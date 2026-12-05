import Mathlib

/-!
# Is it possible to use the Laplace Transform to calculate eigenvalues?

Source: https://mathoverflow.net/questions/401582
Credit: @marcusbuffett
-/

namespace OMA.S_mo_401582

open scoped BigOperators

noncomputable def moment (mass : ℝ →₀ ℝ) (k : ℕ) : ℝ :=
  mass.sum (fun r w => w * r^k)

noncomputable def quadraticValue (mass : ℝ →₀ ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  mass.sum (fun r w => w * ((1 - r) / h) * r^(2*k))

/-- For a diagonalized real symmetric quadratic, an atom at the descent
multiplier r = 1 - hλ has mass equal to the squared norm of the initial
projection onto the λ eigenspace. The even moments are the squared iterate
norms. The quadratic evaluations recover the odd moments by subtraction.
The first d norm and objective evaluations identify every visible eigenvalue
and its aggregate spectral mass among models of dimension at most d. -/
theorem main :
    ∀ (h : ℝ) (d : ℕ) (a b : ℝ →₀ ℝ), h ≠ 0 →
      a.support.card ≤ d → b.support.card ≤ d →
      (∀ k < d, moment a (2*k) = moment b (2*k) ∧
        quadraticValue a h k = quadraticValue b h k) →
      a = b := by
  sorry

end OMA.S_mo_401582
