import Mathlib

/-!
# Surjections to free commutative dgas

Source: https://mathoverflow.net/questions/240144
Credit: @marcusbuffett
-/

namespace OMA.S_mo_240144

open scoped BigOperators

open Polynomial

abbrev K := ZMod 2

-- The two conventions for odd squares give these underlying algebras for
-- the free disk on x of degree 2 and y = d x of degree 1.
abbrev StrictDisk := TrivSqZeroExt K[X] K[X]

abbrev GradedDisk := MvPolynomial Bool K

noncomputable def strictDifferential (t : StrictDisk) : StrictDisk :=
  TrivSqZeroExt.inr (derivative t.fst)

noncomputable def gradedDifferential (t : GradedDisk) : GradedDisk :=
  MvPolynomial.X true * MvPolynomial.pderiv false t

def DiskLift (B : Type) [CommRing B] [Algebra K B] (d : B → B) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (δ : Derivation K A A) (φ : A →ₐ[K] B),
      Function.Surjective φ ∧ (∀ a, δ (δ a) = 0) ∧
      (∀ a, φ (δ a) = d (φ a)) ∧
      (∀ a, δ a = 0 → ∃ c : K, ∃ b : A, a = algebraMap K A c + δ b)

-- In characteristic two a graded differential obeys the ordinary Leibniz
-- rule. If the unit is a quasi-isomorphism, every cycle is a constant
-- modulo boundaries in the underlying direct sum.
theorem main : ¬ DiskLift StrictDisk strictDifferential ∧
    ¬ DiskLift GradedDisk gradedDifferential := by
  sorry

end OMA.S_mo_240144
