import Mathlib
/-! # What exactly goes wrong with f_! outside of locally compact spaces?
https://mathoverflow.net/questions/401805

Point base change for the rational inclusion, with constant integer coefficients:
the unit section on the singleton fiber should be represented by a germ of a
properly supported locally constant section. We test this surjectivity assertion.
-/
namespace OMA.S_mo_401805
abbrev Dom (U : Set ℝ) := {q : ℚ // (q : ℝ) ∈ U}
def suppMap {U : Set ℝ} (s : LocallyConstant (Dom U) ℤ) (x : {q : Dom U // s q ≠ 0}) : U := ⟨(x.val.val : ℝ), x.val.property⟩
theorem main : ∃ (U : Set ℝ) (_ : IsOpen U) (h : (0 : ℝ) ∈ U) (s : LocallyConstant (Dom U) ℤ), IsProperMap (suppMap s) ∧ s ⟨0, by simpa using h⟩ = 1 := by sorry
end OMA.S_mo_401805
