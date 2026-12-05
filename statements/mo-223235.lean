import Mathlib

/-! # Involutions of binary sextic forms
https://mathoverflow.net/questions/223235

Root-coordinate interpretation on the distinct-root affine chart: the Hermite
product runs over the fifteen unordered splittings into three unordered pairs.
Each factor tests collinearity of the three quadratics in the plane of quadratics.
-/
namespace OMA.S_mo_223235
abbrev Ordering := Equiv.Perm (Fin 6)
def matchings : Finset Ordering := Finset.univ.filter fun p =>
  p 0 < p 1 ∧ p 2 < p 3 ∧ p 4 < p 5 ∧ p 0 < p 2 ∧ p 2 < p 4
noncomputable def rowQ (x y : ℂ) : Fin 3 → ℂ := ![x*y,x+y,1]
noncomputable def triples (z : Fin 6 → ℂ) (p : Ordering) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![rowQ (z (p 0)) (z (p 1)), rowQ (z (p 2)) (z (p 3)), rowQ (z (p 4)) (z (p 5))]
noncomputable def hermite (z : Fin 6 → ℂ) : ℂ := ∏ p ∈ matchings, (triples z p).det
/-- Action of an invertible trace-zero matrix on affine points, in homogeneous coordinates. -/
def Swaps (a b c x y : ℂ) : Prop := (a*x+b = y*(c*x-a)) ∧ (a*y+b = x*(c*y-a))
theorem main : ∀ z : Fin 6 → ℂ, Function.Injective z →
  (hermite z = 0 ↔ ∃ a b c : ℂ, a^2+b*c ≠ 0 ∧ ∃ p ∈ matchings,
    Swaps a b c (z (p 0)) (z (p 1)) ∧ Swaps a b c (z (p 2)) (z (p 3)) ∧
    Swaps a b c (z (p 4)) (z (p 5))) := by sorry
end OMA.S_mo_223235
