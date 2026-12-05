import Mathlib
/-! # Question about lower homology class of cobordism
https://mathoverflow.net/questions/168786

Test both proposed assertions on the oriented cobordism consisting of two
positively oriented intervals. The false component is incoming (endpoint
signs minus, plus); the true component is outgoing (endpoint signs plus,
minus on M₁). Each boundary piece is a discrete two-point space, so its
real H₀ is its space of zero-chains. The two point classes are a basis.
-/
namespace OMA.S_mo_168786
open scoped unitInterval
abbrev W := Bool × I
abbrev Z := W →₀ ℝ
noncomputable def incl (b : Bool) (c : Bool → ℝ) : Z :=
  Finsupp.single (b, (0 : I)) (c false) + Finsupp.single (b, (1 : I)) (c true)
noncomputable def bd (p : C(I,W)) : Z :=
  Finsupp.single (p 1) 1 - Finsupp.single (p 0) 1
noncomputable def boundary (Y : C(I,W) →₀ ℝ) : Z := Y.sum (fun p r => r • bd p)
/-- The disjunction lets its negation refute both questions separately.
The constant-one vector sums the two point basis classes. -/
theorem main : (∀ c : Bool → ℝ, ∃ d : Bool → ℝ, ∃ Y, boundary Y = incl false c - incl true d) ∨
  (∃ Y, boundary Y = incl false (fun _ => 1) - incl true (fun _ => 1)) := by sorry
end OMA.S_mo_168786
