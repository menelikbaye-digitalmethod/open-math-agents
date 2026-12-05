import Mathlib
/-!
# Explicit straightening of the flag minors in the displayed SL(4) contraction
Source: https://mathoverflow.net/questions/402350
Credit: @RGerhardt-Pressmind.

The common full determinant is suppressed. d_I is a flag minor of the
generic matrix X, using the first |I| rows and columns I in increasing order.
Digits in d_I are one-based; X uses zero-based Fin 3 by Fin 4 indices.
Each right hand monomial consists of semistandard columns of heights 3,2,1,1.
Terms already semistandard need no rewrite. The equations hold over every
commutative ring, independently of the coefficients of the symmetric cubic.
-/
namespace OMA.S_mo_402350
theorem main : ∀ {R : Type} [CommRing R] (X : Fin 3 → Fin 4 → R),
    let d1 := X 0 0
    let d12 := X 0 0*X 1 1 - X 0 1*X 1 0
    let d123 := X 0 0*X 1 1*X 2 2 - X 0 0*X 1 2*X 2 1 - X 0 1*X 1 0*X 2 2 + X 0 1*X 1 2*X 2 0 + X 0 2*X 1 0*X 2 1 - X 0 2*X 1 1*X 2 0
    let d124 := X 0 0*X 1 1*X 2 3 - X 0 0*X 1 3*X 2 1 - X 0 1*X 1 0*X 2 3 + X 0 1*X 1 3*X 2 0 + X 0 3*X 1 0*X 2 1 - X 0 3*X 1 1*X 2 0
    let d13 := X 0 0*X 1 2 - X 0 2*X 1 0
    let d134 := X 0 0*X 1 2*X 2 3 - X 0 0*X 1 3*X 2 2 - X 0 2*X 1 0*X 2 3 + X 0 2*X 1 3*X 2 0 + X 0 3*X 1 0*X 2 2 - X 0 3*X 1 2*X 2 0
    let d14 := X 0 0*X 1 3 - X 0 3*X 1 0
    let d2 := X 0 1
    let d23 := X 0 1*X 1 2 - X 0 2*X 1 1
    let d234 := X 0 1*X 1 2*X 2 3 - X 0 1*X 1 3*X 2 2 - X 0 2*X 1 1*X 2 3 + X 0 2*X 1 3*X 2 1 + X 0 3*X 1 1*X 2 2 - X 0 3*X 1 2*X 2 1
    let d24 := X 0 1*X 1 3 - X 0 3*X 1 1
    let d3 := X 0 2
    let d4 := X 0 3
    d234*d12*d2*d2 = d124*d23*d2*d2 + (-1)*d123*d24*d2*d2 ∧
    d234*d12*d1*d2 = d124*d13*d2*d2 + (-1)*d123*d14*d2*d2 + (-1)*d124*d12*d2*d3 + d123*d12*d2*d4 ∧
    d234*d12*d1*d1 = d124*d13*d1*d2 + (-1)*d123*d14*d1*d2 + (-1)*d124*d12*d1*d3 + d123*d12*d1*d4 ∧
    d134*d12*d2*d2 = d124*d13*d2*d2 + (-1)*d123*d14*d2*d2 ∧
    d134*d12*d1*d2 = d124*d13*d1*d2 + (-1)*d123*d14*d1*d2 ∧
    d134*d12*d1*d1 = d124*d13*d1*d1 + (-1)*d123*d14*d1*d1 := by
  sorry
end OMA.S_mo_402350
