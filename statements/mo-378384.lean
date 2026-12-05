import Mathlib
/-! # Isotopy classes of small codimension embeddings
https://mathoverflow.net/questions/378384

Horizontal and vertical semicircular bands in the standard oriented two-torus.
The diffeomorphism of the complementary manifolds with boundary is exhibited
as the restriction of the ambient coordinate-interchange diffeomorphism.
-/
namespace OMA.S_mo_378384
open Set
abbrev Torus := Circle × Circle
def semicircle : Set Circle := {z | 0 ≤ (z : ℂ).re}
def horizontal : Set Torus := Set.univ ×ˢ semicircle
def vertical : Set Torus := semicircle ×ˢ Set.univ
theorem main : Prod.swap '' horizontal = vertical ∧
  Prod.swap '' (interior horizontal)ᶜ = (interior vertical)ᶜ ∧
  ¬ (∃ H : C(unitInterval × Torus, Torus),
  (∀ x, H (0,x) = x) ∧ (∀ t : unitInterval, ∃ e : Torus ≃ₜ Torus, ∀ x, H (t,x) = e x) ∧
  (fun x => H (1,x)) '' horizontal = vertical) := by sorry
end OMA.S_mo_378384
