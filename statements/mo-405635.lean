import Mathlib
/-! # Lifting isogeny over étale cover
https://mathoverflow.net/questions/405635 -/
namespace OMA.S_mo_405635
noncomputable def coord {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (s : Ωˣ) := Algebra.adjoin k ({(s : Ω), (↑s⁻¹ : Ω)} : Set Ω)
/-- Inside a common algebraic closure, adjoining `s` with `s^m=t` realizes the power isogeny.
`B` is the integral coordinate ring of the cover with the given Kummer function field.
Containment gives the lift by restriction of functions. -/
theorem main : ∀ (p m : ℕ) [Fact p.Prime] (_ : 0 < m) (_ : m.Coprime p)
    (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [Algebra k Ω]
    (s t z : Ωˣ) (_ : Transcendental k (s : Ω)) (_ : s^m = t)
    (i : ℤ) (_ : z^m = t^i)
    (F : IntermediateField k Ω) (_ : (coord (k := k) s).toSubring ≤ F.toSubfield.toSubring)
    [Algebra (coord (k := k) s) F] (_ : ∀ a, (algebraMap (coord (k := k) s) F a : Ω) = a)
    [IsFractionRing (coord (k := k) s) F] [IsIntegrallyClosed (coord (k := k) s)]
    (B : Subalgebra k Ω) (_ : coord (k := k) t ≤ B) (_ : ∀ b ∈ B, IsIntegral (coord (k := k) t) b)
    (_ : IntermediateField.adjoin k (B : Set Ω) = IntermediateField.adjoin k ({(t : Ω), (z : Ω)} : Set Ω)),
    B ≤ coord (k := k) s := by sorry
end OMA.S_mo_405635
