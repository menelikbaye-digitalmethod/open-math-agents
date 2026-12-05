import Mathlib
/-!
# A motivic complex
Source: https://mathoverflow.net/questions/52430

Necessary restriction of the proposed presheaf with transfers to the graphs
of ordinary maps of the smooth affine line over ℚ. In coordinate-ring
direction pullbacks compose covariantly. They must be the usual rational
pullbacks on dominant maps, and pull back globally invertible regular
functions in the usual way even on nondominant maps.
-/
namespace OMA.S_mo_52430
open Polynomial
abbrev A := Polynomial ℚ
abbrev K := FractionRing A
abbrev E := A →ₐ[ℚ] A
noncomputable def u (p : A) (h : p ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap A K p) (fun hz => h ((IsFractionRing.injective A K) (hz.trans (map_zero _).symm)))

theorem main : ∃ F : E → (Kˣ →* Kˣ),
    (∀ f g : E, ∀ z, F (f.comp g) z = F f (F g z)) ∧
    (∀ (f : E) (hf : Function.Injective f) (p : A) (hp : p ≠ 0),
      F f (u p hp) = u (f p) (fun hz => hp (hf (hz.trans (map_zero f).symm)))) ∧
    (∀ (f : E) (c : ℚ) (hc : c ≠ 0), F f (u (C c) (C_ne_zero.mpr hc)) = u (C c) (C_ne_zero.mpr hc)) := by sorry
end OMA.S_mo_52430
