import Mathlib
/-! # Collection of charged line segments in 2D — perpendicular-bisector special case
https://mathoverflow.net/questions/60766

Use the planar restriction of the Coulomb field, absorbing the positive Coulomb constant into the constant line density q. Choose the upward branch at the midpoint. -/
namespace OMA.S_mo_60766
noncomputable def field (a q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((∫ t in -a..a, q * (p.1-t) / Real.sqrt ((p.1-t)^2+p.2^2)^3),
   (∫ t in -a..a, q * p.2 / Real.sqrt ((p.1-t)^2+p.2^2)^3))
noncomputable def direction (a q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let v := field a q p
  let r := Real.sqrt (v.1^2+v.2^2)
  (v.1/r,v.2/r)
def segment (a : ℝ) : Set (ℝ × ℝ) := Set.Icc (-a) a ×ˢ {0}
def outward (s : ℝ) : ℝ × ℝ := (0,s)
def backward (y s : ℝ) : ℝ × ℝ := (0,y-s)
theorem main : ∀ a q : ℝ, 0 < a → 0 < q →
  outward 0 ∈ segment a ∧
  (∀ s : ℝ, 0 < s → direction a q (outward s) = (0,1) ∧
    HasDerivAt outward (direction a q (outward s)) s) ∧
  (∀ y : ℝ, 0 < y → backward y 0 = (0,y) ∧ backward y y = outward 0 ∧
    ∀ s ∈ Set.Ico 0 y, backward y s ∉ segment a ∧
      HasDerivAt (backward y) (-(direction a q (backward y s))) s) := by sorry
end OMA.S_mo_60766
