import Mathlib
/-! # Universal cover of the configuration space of points on a surface
https://mathoverflow.net/questions/458567

The proposed assertion specialized to the closed oriented two-torus with one
marked point, the origin. The one-point configuration space is T itself and
its standard universal covering projection is reduction modulo the lattice.
-/
namespace OMA.S_mo_458567
abbrev T := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
def proj (x : ℝ × ℝ) : T := (x.1, x.2)
def Iso (f g : T ≃ₜ T) (rel : Bool) := ∃ F : unitInterval → T ≃ₜ T,
  Continuous (fun p : unitInterval × T => F p.1 p.2) ∧ F 0 = f ∧ F 1 = g ∧
  (rel = true → ∀ t, F t 0 = f 0)
abbrev G := {f : T ≃ₜ T // Iso (Homeomorph.refl T) f false}
instance : TopologicalSpace G := TopologicalSpace.induced (fun f : G => (⟨f.val, f.val.continuous⟩ : C(T,T))) inferInstance
-- Left composition with f⁻¹ identifies isotopies constant on the marked
-- point from f to g with isotopies rel origin from id to f⁻¹g.
abbrev H := Quot (fun f g : G => Iso f.val g.val true)
instance : TopologicalSpace H := TopologicalSpace.coinduced (Quot.mk _ : G → H) inferInstance
theorem main : ∃ e : H ≃ₜ (ℝ × ℝ), ∀ f : G, proj (e (Quot.mk _ f)) = f.val 0 := by sorry
end OMA.S_mo_458567
