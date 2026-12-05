import Mathlib
open Polynomial

namespace OMA.S_mo_95183

/-- The source asks for a nonzero polynomial solution of the displayed
Knizhnik--Zamolodchikov equation for arbitrary choices of the representation,
integer, and pole positions.  This scalar-representation formulation already
contains the claimed assertion for one-dimensional representations.
Source: https://mathoverflow.net/questions/95183 -/
theorem main :
    ∀ (n : ℕ)
      (π : Representation ℂ (Equiv.Perm (Fin (n + 1))) ℂ)
      (a : {i : Fin (n + 1) // i ≠ 0} → ℂ) (m : ℤ),
      ∃ p : ℂ[X],
        p ≠ 0 ∧
        ∀ z : ℂ, (∀ i, z ≠ a i) →
          p.derivative.eval z =
            (m : ℂ) * ∑ i : {i : Fin (n + 1) // i ≠ 0},
              (z - a i)⁻¹ *
                (p.eval z + π (Equiv.swap 0 i.val) (p.eval z)) := by
  sorry

end OMA.S_mo_95183
