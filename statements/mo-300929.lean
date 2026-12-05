import Mathlib
/-! # When spreading out a scheme, does the choice of max ideal matter?
https://mathoverflow.net/questions/300929

The BASE of the spreading-out is Λ = ℤ, not ℤ[1/2]. The total space is
Spec A, A = ℤ[1/2], a finite-type ℤ-algebra. The two maximal ideals below
are ideals of the base ℤ. The residue-field points of its fibers are
ring maps from A to ℤ/m (automatically compatible with ℤ).
The general field assertion also rules out geometric points in characteristic 2.
Thus even nonemptiness can depend on the maximal ideal of the base.
-/
namespace OMA.S_mo_300929

theorem main : let A := Localization.Away (2 : ℤ)
  let m₂ := RingHom.ker (Int.castRingHom (ZMod 2))
  let m₃ := RingHom.ker (Int.castRingHom (ZMod 3))
  Algebra.FiniteType ℤ A ∧ m₂.IsMaximal ∧ m₃.IsMaximal ∧ m₂ ≠ m₃ ∧
  (∀ (K : Type) [Field K], Subsingleton (A →+* K) ∧
    (Nonempty (A →+* K) ↔ (2 : K) ≠ 0)) ∧
  Nonempty (A →+* ℂ) ∧
  IsEmpty (A →+* (ℤ ⧸ m₂)) ∧ Nonempty (A →+* (ℤ ⧸ m₃)) := by sorry
end OMA.S_mo_300929
