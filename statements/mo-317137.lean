import Mathlib

namespace OMA.S_mo_317137

open Polynomial

/-- The function field of the cover with equation y^n = a over the rational function field. -/
abbrev CoverField (n : ℕ) (a : RatFunc ℂ) :=
  AdjoinRoot (X ^ n - C a)

/-- MathOverflow 317137 asks for an eigenfunction with simple poles precisely on a free orbit.
Move its image to infinity by a change of coordinate on the base. By Kummer theory every
connected cyclic cover has an equation y^n = a(x) with irreducible defining polynomial.
The fiber at infinity is free exactly when n divides the order of a there, or equivalently
its negative, the integer degree. The deck transformations send y to ζy and their characters
are the powers indexed by k. For such an eigenfunction f, its n-th power descends to the
base. Regularity at every finite point and simple poles at every point over the unramified
infinity are therefore equivalent to this power being a polynomial of degree exactly n. -/
theorem main : ∀ (n : ℕ) (a : RatFunc ℂ), 0 < n → a ≠ 0 →
    Irreducible (X ^ n - C a) → (n : ℤ) ∣ a.intDegree →
    ∀ k : Fin n, ∃ f : CoverField n a,
      (∀ ζ : rootsOfUnity n (RatFunc ℂ),
        autAdjoinRootXPowSubC n a ζ f = ((ζ.val.val) ^ (k : ℕ)) • f) ∧
      ∃ q : Polynomial ℂ, q.natDegree = n ∧
        f ^ n = algebraMap (RatFunc ℂ) (CoverField n a)
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) := by
  sorry

end OMA.S_mo_317137
