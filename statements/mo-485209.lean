import Mathlib

/-!
# A solution to a delay differential equation with periodic modulation

Source: https://mathoverflow.net/questions/485209
Credit: @harryxo

Solve the initial-value problem
$f'(t)=-i\cos(\Omega t) f(t)-\Gamma f(t-d)\Theta(t-d)+e^{ikt}$, $f(0)=0$.
The formula uses the integrating factor obtained by exponentiating
$i\int_0^t\cos(\Omega s)\,ds$. Each successive quadrature extends
the interval on which the formula is exact by one delay.

Formalization notes
* The parameters are real, the solution is complex-valued, and the delay is positive.
* The equation is on the nonnegative half-line. The derivative at the initial time is
  taken from the right.
* The Heaviside term is written as a conditional. Its value at the jump is independent
  of the convention because the factor there is $f(0)=0$.
* The approximations are extended by zero to negative times, since this is the history
  selected by the Heaviside factor.
-/

namespace OMA.S_mo_485209

noncomputable def phase (Ω t : ℝ) : ℂ :=
  ∫ s in 0..t, Complex.I * (Real.cos (Ω * s) : ℂ)

noncomputable def forcing (k t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k * t : ℝ))

noncomputable def step (Ω Γ d k : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 0
  | n + 1 => fun t =>
      Complex.exp (-phase Ω t) *
        ∫ s in 0..max t 0, Complex.exp (phase Ω s) *
          (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))

noncomputable def solution (Ω Γ d k t : ℝ) : ℂ :=
  step Ω Γ d k (⌈t / d⌉₊ + 1) t

def Solves (Ω Γ d k : ℝ) (f : ℝ → ℂ) : Prop :=
  f 0 = 0 ∧ ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt f
      (-(Complex.I * (Real.cos (Ω * t) : ℂ)) * f t -
        (Γ : ℂ) * (if d ≤ t then f (t - d) else 0) + forcing k t)
      (Set.Ici 0) t

theorem main : ∀ (Ω Γ d k : ℝ), 0 < d →
    Solves Ω Γ d k (solution Ω Γ d k) ∧
      ∀ f, Solves Ω Γ d k f → Set.EqOn f (solution Ω Γ d k) (Set.Ici 0) := by
  sorry

end OMA.S_mo_485209
