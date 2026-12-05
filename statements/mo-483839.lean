import Mathlib

/-!
# Function that is (essentially) a self-convolution but not a multiple of a self-convolution

Source: https://mathoverflow.net/questions/483839
Credit: @Aryan-Poonacha

Is there such a thing as a continuous, compactly supported, nice function $F$ such that $F(t) (1+i t)$ is real-valued, but not itself nice?

I use the source's equivalent characterization of niceness by a nonnegative Fourier
transform. The positive sign in the exponential indexes the same values in reverse order.
The separately linked question is omitted. There was no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_483839

open MeasureTheory

def Nice (F : ℝ → ℂ) : Prop :=
  ∀ u : ℝ, ∃ r : ℝ, 0 ≤ r ∧
    (∫ t : ℝ, Complex.exp ((u*t : ℝ) * Complex.I) * F t) = (r : ℂ)

theorem main : ∃ F : ℝ → ℂ, Continuous F ∧ HasCompactSupport F ∧ Nice F ∧
    (∀ t : ℝ, ∃ r : ℝ, F t * (1 + Complex.I * (t : ℂ)) = (r : ℂ)) ∧
    ¬ Nice (fun t : ℝ => F t * (1 + Complex.I * (t : ℂ))) := by
  sorry

end OMA.S_mo_483839
