import Mathlib

/-!
# Integrating a series expansion of $\mbox{frac}(x)\lfloor x\rfloor$ coming from Fourier series of sawtooth function

Source: https://mathoverflow.net/questions/224192
Credit: @Aryan-Poonacha

Ask: I guess my first question is whether or not formally plugging in $t$ into (2) is indeed the integral $\int_{0}^{t}f(x)\lfloor x \rfloor$ for $t\in \mathbb{R}\setminus \mathbb{Z}. $
I use (2) exactly as printed, including its signs, powers and constant term.
The second question asks about its discrepancy at integers and is left out.
The question had no accepted answer on 2026-11-29 UTC. The answer and proof
here are this submission’s own.
-/

namespace OMA.S_mo_224192

noncomputable def index (j : ℕ) : ℝ := (j:ℝ) + 1

noncomputable def pairTerm (t k m : ℝ) : ℝ :=
  Real.sin (2*Real.pi*(k-m)*t)/(4*Real.pi*(k-m)*k*m) +
  Real.sin (2*Real.pi*(k+m)*t)/(4*Real.pi*(k+m)*k*m)

noncomputable def displayed (t : ℝ) : ℝ :=
  t^2/4 - t/4 + (t-1)/(2*Real.pi^2) *
    (∑' j : ℕ, Real.cos (2*index j*Real.pi*t)/(index j)^2) -
  1/(4*Real.pi^3) * (∑' j : ℕ, Real.sin (2*index j*Real.pi*t)/(index j)^3) -
  t/(2*Real.pi^2) * (∑' j : ℕ, 1/(index j)^2) +
  1/(8*Real.pi^3) * (∑' j : ℕ, Real.sin (4*Real.pi*index j*t)/(index j)^2) -
  2/Real.pi^2 * (∑' p : ℕ × ℕ, pairTerm t (index p.1 + index p.2) (index p.1))

theorem main : ¬ (∀ t : ℝ, (∀ n : ℤ, t ≠ (n:ℝ)) →
    displayed t = ∫ x in (0:ℝ)..t, Int.fract x * (⌊x⌋ : ℝ)) := by
  sorry

end OMA.S_mo_224192
