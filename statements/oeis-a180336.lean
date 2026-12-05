import Mathlib

/-!
# A cubic Fermat solution in `ℤ[√(-2)]` (OEIS A180336)

Source: https://oeis.org/A180336
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

The sequence concerns positive squarefree integers `l` for which `x^3 + y^3 + z^3 = 0` has a
solution in numbers of the form `N + M*sqrt(-l)` with integer coefficients. Its parametric formula
uses positive integers `k` and `m`. For `k = 2` and `m = 3`, the radicand is
`4*k*m^3 - k^4 = 200`, whose squarefree part is `2` and whose square-root square factor is `10`.
The displayed formula then gives the following elements of `ℤ[√(-2)]`:

`A = 1178 + 2860√(-2)`, `B = -684 + 1710√(-2)`, and `C = -3122 + 2000√(-2)`.

Formalized: these three nonzero elements satisfy `A^3 + B^3 + C^3 = 0`. NOT formalized: the general
parametric identity, the squarefree-kernel characterization, the restriction `k,m <= 5*l`, or the
conjectured necessity of the sequence's form.
-/

namespace OMA.S_oeis_a180336

/-- The first element of the explicit cubic solution in `ℤ[√(-2)]`. -/
def A : ℤ√(-2 : ℤ) := ⟨1178, 2860⟩

/-- The second element of the explicit cubic solution in `ℤ[√(-2)]`. -/
def B : ℤ√(-2 : ℤ) := ⟨-684, 1710⟩

/-- The third element of the explicit cubic solution in `ℤ[√(-2)]`. -/
def C : ℤ√(-2 : ℤ) := ⟨-3122, 2000⟩

/-- The displayed nonzero elements are a cubic Fermat solution in `ℤ[√(-2)]`. -/
theorem main :
    A ^ 3 + B ^ 3 + C ^ 3 = 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 := by
  sorry

end OMA.S_oeis_a180336
