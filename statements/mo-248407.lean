import Mathlib

/-! # Local diffeomorphism (étale maps) in terms of infinitesimal tubular neighborhood?
https://mathoverflow.net/questions/248407
-/
namespace OMA.S_mo_248407

/-- On affine test schemes, the filler of the square is a compatible ring map. -/
def Lifts {A B T R : Type} [CommRing A] [CommRing B] [CommRing T] [CommRing R]
    (f : A →+* B) (p : T →+* R) : Prop :=
  ∀ (a : A →+* T) (b : B →+* R), p.comp a = b.comp f →
    ∃! c : B →+* T, p.comp c = b ∧ c.comp f = a

/-- Proposed equivalence: the tangent-bundle square is cartesian (tested on
R-points via the dual numbers) iff all nilpotent thickenings lift uniquely. -/
theorem main : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B),
    (∀ (R : Type) [CommRing R], Lifts f (TrivSqZeroExt.fstHom R R R).toRingHom) ↔
    (∀ {T R : Type} [CommRing T] [CommRing R] (p : T →+* R),
      Function.Surjective p → (∃ n : ℕ, RingHom.ker p ^ n = ⊥) → Lifts f p) := by sorry
end OMA.S_mo_248407
