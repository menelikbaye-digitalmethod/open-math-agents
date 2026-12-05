import Mathlib

/-! # Finite Field Varieties and the de Rham Complex of Kähler Differentials
https://mathoverflow.net/questions/102819

In the affine-line complex `k[t] → k[t] dt`, the kernel consists of polynomials
supported in degrees divisible by `p`. A one-form is exact precisely when all
its coefficients in degrees `-1 mod p` vanish. Thus those monomials give the
basis of first cohomology; there are no forms in higher degrees.
-/
namespace OMA.S_mo_102819
open Polynomial

theorem main : ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)),
    (derivative f = 0 ↔ ∀ n, ¬ p ∣ n → f.coeff n = 0) ∧
    ((∃ g, derivative g = f) ↔ ∀ n, p ∣ n + 1 → f.coeff n = 0) := by sorry

end OMA.S_mo_102819
