import Mathlib

/-! # Pullback connection and diffeomorphism of the base
Source: https://mathoverflow.net/questions/355217

These are pointwise formulas in arbitrary local coordinates and bundle frames.
`p` represents the base map, `A` is the connection form in the frame near `p x`,
and `C` its form near `x`. The pulled-back frame near `x` is the frame
from near `p x` pulled back by `p`. `a` represents α from that frame to the
frame near `x`; `b` is its inverse. Take `s` and `t` to be the local
representatives of the section near `p x` and `x`, respectively. The formulas
hold even for independent representatives, and use only derivatives at the
points in question. The pointwise criterion characterizes when α intertwines
the pullback connection with the original connection, on all pullback sections.
In particular, even when the derivative of the family of fiber maps vanishes,
the connection forms must still match under the identification. The last
assertion uses the trivial real line with identity fiber identification (so
the total identification in the product coordinates has identity derivative).
-/
namespace OMA.S_mo_355217
section
variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A connection applied to a section and a tangent vector in a local frame. -/
noncomputable def cov (A : B → B → V →L[ℝ] V) (s : B → V) (x v : B) : V :=
  fderiv ℝ s x v + A x v (s x)

/-- The connection form in the pullback frame. -/
noncomputable def pull (A : B → B → V →L[ℝ] V) (p : B → B) (x v : B) : V →L[ℝ] V :=
  A (p x) (fderiv ℝ p x v)
end

theorem main :
 (∀ {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A C : B → B → V →L[ℝ] V) (p : B → B) (a : B → V ≃L[ℝ] V) (x v : B),
    let u := fun y => (a y : V →L[ℝ] V)
    let b := fun y => ((a y).symm : V →L[ℝ] V)
    DifferentiableAt ℝ u x → DifferentiableAt ℝ b x → DifferentiableAt ℝ p x →
    (∀ (s t : B → V), DifferentiableAt ℝ s (p x) → DifferentiableAt ℝ t x →
      cov (pull A p) (s ∘ p) x v = cov A s (p x) (fderiv ℝ p x v) ∧
      cov (pull A p) (fun y => b y (t y)) x v = b x (fderiv ℝ t x v) + fderiv ℝ b x v (t x) + pull A p x v (b x (t x))) ∧
    (∀ (g : B → V), DifferentiableAt ℝ g x →
      cov C (fun y => u y (g y)) x v - u x (cov (pull A p) g x v) =
        fderiv ℝ u x v (g x) + C x v (u x (g x)) - u x (pull A p x v (g x))) ∧
    ((∀ (g : B → V), DifferentiableAt ℝ g x →
         cov C (fun y => u y (g y)) x v = u x (cov (pull A p) g x v)) ↔
      ∀ w : V, fderiv ℝ u x v w + C x v (u x w) = u x (pull A p x v w))) ∧
 (∃ (p : ℝ ≃ ℝ) (s : ℝ → ℝ) (x v : ℝ), ContDiff ℝ ⊤ (p : ℝ → ℝ) ∧ ContDiff ℝ ⊤ (p.symm : ℝ → ℝ) ∧ ContDiff ℝ ⊤ s ∧
    let A : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ w => w • ContinuousLinearMap.id ℝ ℝ
    cov (pull A (p : ℝ → ℝ)) (s ∘ p) x v ≠ cov (pull A (p : ℝ → ℝ)) s x v ∧
    cov A s x v ≠ cov A (s ∘ p) x v ∧
    cov A (s ∘ p) x v ≠ cov (pull A (p : ℝ → ℝ)) (s ∘ p) x v) := by sorry
end OMA.S_mo_355217
