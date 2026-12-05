import Mathlib

/-!
# Mathar's recurrence for total semiperimeter of 3-Fuss–Catalan polyominoes

Mansour and Ramírez, “Enumerations on polyominoes determined by Fuss-Catalan words,”
Australas. J. Combin. 81 (2021), 447–457, Section 4, equation (10) and Theorem 4.1,
give the semiperimeter enumerator for 3-Fuss words with n columns (the n of Table 2) as
p/n times the coefficient of z^(n−1) in Φ(p,z)^n.
Here w=v−1 in their kernel equation, so w=xΦ(p,w) and the enumerator is pw.
Their Corollary 4.2 takes the derivative at p=1 to obtain total semiperimeter.
The coefficient variable below is z and the outer polynomial variable is p.

Sources: https://oeis.org/A361961, https://ajc.maths.uq.edu.au/pdf/81/ajc_v81_p447.pdf.
Credit: R. J. Mathar (conjecture), Toufik Mansour and José L. Ramírez (enumerator).
-/

namespace OMA.S_oeis_a361961

open Polynomial

noncomputable def kernel : Polynomial (Polynomial ℚ) :=
  let y : Polynomial ℚ := 1 + X
  X*C y + C X*(X^2*C y + X^3*C (y^2) + X^4*C (y^3))

/-- The perimeter polynomial differentiated at one, for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℚ :=
  ((derivative (X * kernel^n)).eval 1).coeff (n-1) / n

theorem main : ∀ k : ℕ, let n : ℚ := k + 3
    3*n*(396221*n-410120)*(3*n-1)*(3*n+1)*a (k+3)
    + 4*(-86981513*n^4+457143117*n^3-996839467*n^2+906061905*n-279161658)*a (k+2)
    + 32*(2*n-5)*(4*n-9)*(4*n-7)*(2282347*n-1795413)*a (k+1) = 0 := by sorry

end OMA.S_oeis_a361961
