import Mathlib

/-!
# A formally self-adjoint differential operator with no positive shift

Source: https://mathoverflow.net/questions/407866

The proposed lower bound already fails for the second derivative on the trivial real
line bundle over the circle, taking the compact set to be the whole circle.
Smooth sections are represented by smooth periodic real functions on the covering line.
Integration over a period gives the pairing, and P is formally self-adjoint for this pairing.
-/

open scoped ContDiff

namespace OMA.S_mo_407866

noncomputable def period : ℝ := 2 * Real.pi

def sectionOnCircle (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f period

noncomputable def P (f : ℝ → ℝ) := deriv (deriv f)

noncomputable def pairing (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..period, f x * g x

theorem main :
    (∀ f g, sectionOnCircle f → sectionOnCircle g → pairing (P f) g = pairing f (P g)) ∧
    ¬ (∃ k : ℝ, 0 < k ∧ ∀ f, sectionOnCircle f →
      0 ≤ pairing (fun x => P f x + k * f x) f) := by
  sorry

end OMA.S_mo_407866
