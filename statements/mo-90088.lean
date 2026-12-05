import Mathlib
/-! # Endomorphism rings of elliptic curves and congruences of j
https://mathoverflow.net/questions/90088
-/
namespace OMA.S_mo_90088
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- The integral short model y² = x³ + ax, considered over Q₇ and its residue field. -/
def model {R : Type} [CommRing R] (a : R) : WeierstrassCurve R := ⟨0,0,0,a,0⟩
/-- Number of points including the point at infinity. -/
def points (a : ZMod 7) : ℕ := 1 + ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter (fun z => z.2^2 = z.1^3 + a*z.1)).card
/-- Rational two-torsion consists of infinity and the points with y = 0. -/
def two (a : ZMod 7) : ℕ := 1 + ((Finset.univ : Finset (ZMod 7)).filter (fun x => x^3 + a*x = 0)).card
/-- Even exact equality of the integral j-invariants does not distinguish the two cases of the rational two-torsion criterion in the question. -/
theorem main : ∃ a b : ℤ, (model (a : ZMod 7)).Δ ≠ 0 ∧ (model (b : ZMod 7)).Δ ≠ 0 ∧ points a = 8 ∧ points b = 8 ∧ ∃ (ha : (model (a : ℚ_[7])).IsElliptic) (hb : (model (b : ℚ_[7])).IsElliptic), (model (a : ℚ_[7])).j = 1728 ∧ (model (b : ℚ_[7])).j = 1728 ∧ two a = 4 ∧ two b = 2 := by sorry
end OMA.S_mo_90088
