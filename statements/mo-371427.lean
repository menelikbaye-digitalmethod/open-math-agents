import Mathlib

/-! # Derivations for symmetric functions
Source: https://mathoverflow.net/questions/371427

We use the rational power-sum presentation of the usual graded algebra Λ:
`MvPolynomial ℕ ℚ` with `X k` representing `p_(k+1)`, a generator of
weight `k+1`. Derivations are not required to preserve the grading.
-/
namespace OMA.S_mo_371427

theorem main :
    Function.Bijective (fun D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ) =>
      fun k : ℕ => D (MvPolynomial.X k)) := by
  sorry

end OMA.S_mo_371427
