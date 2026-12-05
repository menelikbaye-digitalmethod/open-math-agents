import Mathlib

/-! # When is a coherent subsheaf determined by its global sections
https://mathoverflow.net/questions/266467

We use the two standard affine charts of the projective line over ℚ and the finite surjection from two disjoint copies of it. On each chart a subalgebra of the direct image is a diagonal-polynomial subalgebra of the product ring. These are automatically coherent (submodules of a finite module over a Noetherian ring). On the intersection the coordinates are inverse: a polynomial pair on one chart extends to the localization of the other chart precisely when some power of the other coordinate times the transformed pair belongs to its chart algebra. The coefficient test below expresses exactly this clearing of denominators. -/
namespace OMA.S_mo_266467
abbrev R := Polynomial ℚ
abbrev B := R × R
abbrev C := Subalgebra R B
/-- In Laurent coordinates, q(t) = t^d p(1/t). -/
def flip (d : ℕ) (p q : R) : Prop := ∀ i : ℤ,
  (if 0 ≤ i then q.coeff i.toNat else 0) =
  (if i ≤ d then p.coeff ((d : ℤ)-i).toNat else 0)
def extendsTo (D : C) (p : B) : Prop := ∃ d : ℕ, ∃ q : B, q ∈ D ∧ flip d p.1 q.1 ∧ flip d p.2 q.2
def compatible (U V : C) : Prop := (∀ p ∈ U, extendsTo V p) ∧ (∀ p ∈ V, extendsTo U p)
/-- The global functions on the projective line are the constants. -/
def globals (U V : C) : Set (ℚ × ℚ) := {a | (Polynomial.C a.1, Polynomial.C a.2) ∈ U ∧ (Polynomial.C a.1, Polynomial.C a.2) ∈ V}
theorem main : ∀ A : Subalgebra ℚ (ℚ × ℚ), ∃ U V : C, compatible U V ∧ globals U V = (A : Set _) ∧ ∀ U' V' : C, compatible U' V' → globals U' V' = (A : Set _) → U' ≤ U ∧ V' ≤ V := by sorry
end OMA.S_mo_266467
