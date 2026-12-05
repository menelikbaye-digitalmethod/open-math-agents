import Mathlib

/-!
# A177775: a(n) is odd iff n is a power of 2

Source: https://oeis.org/A177775
Credit: @marcusbuffett

The g.f. `A(x) = x + x^2 - 4x^3 + 39x^4 - ...` (offset 1, `a(1) = a(2) = 1`) satisfies
`[x^n] A^{n}(x) = [x^n] A^{n-1}(x)` for `n > 2`, where `A^{n+1}(x) = A^{n}(A(x))` denotes
iteration with `A^0(x) = x`. These conditions determine `A` among integer power series with
`A(0) = 0`, `a(1) = a(2) = 1`.

Conjecture (Paul D. Hanna, May 19 2026): `a(n)` is odd iff `n` is a power of 2.
-/

namespace OMA.S_oeis_a177775

open PowerSeries

/-- Compositional iterates: `A^0(x) = x` and `A^{k+1}(x) = A^k(A(x))`. -/
noncomputable def iterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => X
  | k + 1 => (iterate A k).subst A

/-- `A` is the g.f. of A177775. -/
def IsGF (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 0 ∧ coeff 1 A = 1 ∧ coeff 2 A = 1 ∧
    ∀ n, 2 < n → coeff n (iterate A n) = coeff n (iterate A (n - 1))

theorem main : (∃ A : PowerSeries ℤ, IsGF A) ∧
    ∀ A : PowerSeries ℤ, IsGF A → ∀ n : ℕ, 1 ≤ n →
      (Odd (coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a177775
