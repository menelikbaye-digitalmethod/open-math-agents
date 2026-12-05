import Mathlib

namespace OMA.S_mo_304070

def mul (K : Type) [Field K] (u v : Fin 4 → K) : Fin 4 → K :=
  ![u 0*v 0, u 0*v 1+u 1*v 0, u 0*v 2+u 2*v 0,
    u 0*v 3+u 3*v 0+u 1*v 2+u 2*v 1]

def pairing (K : Type) [Field K] (u v : Fin 4 → K) : K :=
  u 0*v 3+u 3*v 0+u 1*v 2+u 2*v 1

/-- Source: https://mathoverflow.net/questions/304070
The four coefficients model K[x,y]/(x²,y²), a commutative local Frobenius
example with embedding dimension 2 and radical cube zero. Its coefficient-of-
xy pairing is symmetric, associative with multiplication, and nondegenerate.
The quotient-ring identification and radical properties are not formalized;
this one example does not address the asymptotic counting question. -/
theorem main : ∀ (K : Type) [Field K],
    (∀ u v : Fin 4 → K, pairing K u v = pairing K v u) ∧
    (∀ u v w : Fin 4 → K, pairing K (mul K u v) w = pairing K u (mul K v w)) ∧
    (∀ u : Fin 4 → K, (∀ v, pairing K u v = 0) → u = 0) := by
  sorry

end OMA.S_mo_304070