import Mathlib

/-!
# The generalized biconjugation criterion

Emanuel Laude, Andreas Themelis and Panagiotis Patrinos,
*Dualities for non-Euclidean smoothness and strong convexity under the light
of generalized conjugacy*, Lemma 2.5.
https://arxiv.org/abs/2112.08886

For a real-valued coupling of two nonempty sets, an extended real-valued
function is a supremum of coupling sections shifted by real constants
exactly when it equals its biconjugate, or equivalently is a right conjugate.
The empty family gives the identically negative infinite function.
-/

namespace OMA.S_arxiv_2112_08886

variable {X Y : Type*}

noncomputable def leftConj (Φ : X → Y → ℝ) (f : X → EReal) (y : Y) : EReal :=
  ⨆ x, (Φ x y : EReal) - f x

noncomputable def rightConj (Φ : X → Y → ℝ) (g : Y → EReal) (x : X) : EReal :=
  ⨆ y, (Φ x y : EReal) - g y

noncomputable def envelope (Φ : X → Y → ℝ) (S : Set (Y × ℝ)) (x : X) : EReal :=
  ⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)

def leftConvex (Φ : X → Y → ℝ) (f : X → EReal) : Prop :=
  ∃ S : Set (Y × ℝ), f = envelope Φ S

theorem main :
    ∀ {X Y : Type} [Nonempty X] [Nonempty Y] (Φ : X → Y → ℝ) (f : X → EReal),
      (leftConvex Φ f ↔ rightConj Φ (leftConj Φ f) = f) ∧
        (rightConj Φ (leftConj Φ f) = f ↔ ∃ g : Y → EReal, f = rightConj Φ g) := by
  sorry

end OMA.S_arxiv_2112_08886
