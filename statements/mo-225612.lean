import Mathlib

/-!
# Gromov-Witten invariants for arithmetic surfaces counting sections passing through points
Source: https://mathoverflow.net/questions/225612

Counterexample to finiteness: take the affine line over `Spec ℤ` (so `N = 1`).
Its sections, in affine coordinate rings, are the `ℤ`-algebra maps from
`ℤ[X]` back to `ℤ`. The origin in the fiber over `p` is cut out by `(p,X)`.
A section passes through it precisely when its value on `X` reduces to zero.
-/
namespace OMA.S_mo_225612

theorem main :
    ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, Nat.Prime p) →
      ({s : Polynomial ℤ →ₐ[ℤ] ℤ | ∀ p ∈ P, (s Polynomial.X : ZMod p) = 0}).Infinite := by
  sorry

end OMA.S_mo_225612
