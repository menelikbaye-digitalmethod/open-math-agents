import Mathlib

/-! # Necessity of compactness for smooth Sobolev approximation
Source: https://mathoverflow.net/questions/250494

Without compactness the approximation theorem can fail, even at p = dim M = 1.
Take the smooth manifolds M = (-1,1) and N = ℝ \ {0}, with the inclusion
N → ℝ as embedding. We use the ambient definition of W^{1,1}(M,N): an
integrable function with integrable weak derivative and almost everywhere
values in N. There is such a function separated in L¹ from every continuous
N-valued map, hence also from every smooth N-valued map. In particular no
W^{1,1} smooth approximation exists.
-/

open MeasureTheory Set
open scoped ContDiff
namespace OMA.S_mo_250494

def WeakW11 (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (Ioo (-1) 1) ∧ ∃ g : ℝ → ℝ,
  IntegrableOn g (Ioo (-1) 1) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo (-1) 1 →
    (∫ x in Ioo (-1 : ℝ) 1, f x * deriv φ x) =
      -(∫ x in Ioo (-1 : ℝ) 1, g x * φ x)

theorem main :
    ∃ f : ℝ → ℝ, WeakW11 f ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-1) 1), f x ∈ ({0} : Set ℝ)ᶜ) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ → ℝ,
        ContinuousOn h (Ioo (-1) 1) →
        MapsTo h (Ioo (-1) 1) ({0} : Set ℝ)ᶜ →
        IntegrableOn h (Ioo (-1) 1) →
        ε ≤ ∫ x in Ioo (-1 : ℝ) 1, ‖f x - h x‖ := by sorry

end OMA.S_mo_250494
