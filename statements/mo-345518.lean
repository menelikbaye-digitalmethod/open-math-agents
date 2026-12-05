import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Fields that are not finite extensions of proper subfields (p-adic numbers)

Source: https://mathoverflow.net/questions/345518

A field `F` is said to be *not a finite extension of any proper subfield* if every subfield
`K ≤ F` with `[F : K] < ∞` satisfies `K = F`. Prime fields and real closed fields (by
Artin-Schreier) have this property.

The source asks whether the field of `p`-adic numbers `ℚ_[p]` also enjoys this property:
for every prime `p` and every subfield `K` of `ℚ_[p]` such that `ℚ_[p]` is a finite-dimensional
vector space over `K`, must `K = ⊤`?
-/

namespace OMA.S_mo_345518

/-- For every prime `p`, the `p`-adic number field `ℚ_[p]` is not a finite extension of any
proper subfield. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Subfield ℚ_[p]), Module.Finite K ℚ_[p] → K = ⊤ := by
  sorry

end OMA.S_mo_345518
