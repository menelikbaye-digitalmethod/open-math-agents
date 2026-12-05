import Mathlib

/-! # A question about induced representation of p-adic group
https://mathoverflow.net/questions/497497

Counterexample to any conclusion that one of the factors must vanish. Take G to be the square roots of unity in the 3-adic field, H = G, and W the trivial complex line. Its smooth dual is the linear dual (with trivial action); the induction law is therefore F(hg) = F(g). We give witnesses for every normalization of Haar measure.
-/
namespace OMA.S_mo_497497

abbrev G := ↥(rootsOfUnity 2 ℚ_[3])
noncomputable instance : MeasurableSpace G := borel G
instance : BorelSpace G := ⟨rfl⟩

open MeasureTheory in
theorem main : ∃ (f : G → ℂ) (v : ℂ), IsLocallyConstant f ∧ HasCompactSupport f ∧ f ≠ 0 ∧ v ≠ 0 ∧
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (F : G → Module.Dual ℂ ℂ),
      IsLocallyConstant F → (∀ h g, F (h * g) = F g) → ∫ g, f g * F g v ∂μ = 0 := by sorry

end OMA.S_mo_497497
