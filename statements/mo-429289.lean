import Mathlib

/-!
# Recover cyclotomic integer with bounded coefficients from its known associate

Source: https://mathoverflow.net/questions/429289
Credit: @marcusbuffett
-/

namespace OMA.S_mo_429289

open scoped Matrix
open Polynomial

/-- Cyclotomic integers in their polynomial residue presentation. -/
abbrev CycloInt (n : ℕ) := AdjoinRoot (cyclotomic n ℤ)

/-- For a fixed nonzero cyclotomic integer, precompute the determinant and adjugate of multiplication by that integer. The bounded coefficient vectors of its associates are exactly those passing the resulting linear congruences and absolute norm test. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (p q : CycloInt n), p ≠ 0 →
    let b := AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)
    let P := Algebra.leftMulMatrix b p
    let Q := Algebra.leftMulMatrix b q
    Associated p q ↔
      (∀ i, P.det ∣ (P.adjugate *ᵥ b.repr q) i) ∧ Q.det.natAbs = P.det.natAbs := by sorry

end OMA.S_mo_429289
