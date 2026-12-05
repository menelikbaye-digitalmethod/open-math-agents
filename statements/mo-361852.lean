import Mathlib

/-!
# (Dis)continuity of periodic functions with non-summable Fourier series
Source: https://mathoverflow.net/questions/361852
Credit: @Aryan-Poonacha
Can we prove that $f$ is necessarily discontinuous and even unbounded at $0$ with these assumptions?
Yes. I read the question and its displayed comments on 2026-11-29 UTC. There was no
accepted answer. The answer to the general question and the proof are this submission's
own. Christian Remling discussed the special asymptotic setting in comments on
2020-06-01. There are no further asks.
The coordinate t = x/(2π) identifies each periodic coordinate with the unit additive circle of volume one.
Unbounded at zero means unbounded on every neighborhood of the torus origin.
-/
namespace OMA.S_mo_361852

open MeasureTheory AddCircle
open scoped BigOperators Topology

theorem main : ∀ (d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → AddCircle (1 : ℝ)) → ℝ) (hf : MemLp f 2 volume)
    (c : (Fin d → ℤ) → ℝ)
    (hc : ∀ n : Fin d → ℤ,
      (∫ x : Fin d → AddCircle (1 : ℝ),
        (f x : ℂ) * ∏ j : Fin d, (fourier (-(n j)) (x j) : ℂ)) = (c n : ℂ))
    (hsq : Summable (fun n => (c n) ^ 2))
    (hpos : ∀ n, 0 < c n)
    (hrad : ∀ n m : Fin d → ℤ,
      (∑ j, (n j).natAbs ^ 2) = (∑ j, (m j).natAbs ^ 2) → c n = c m)
    (hdiv : ¬ Summable c)
    (hdec : ∀ n m : Fin d → ℤ,
      (∑ j, (m j).natAbs ^ 2) ≤ (∑ j, (n j).natAbs ^ 2) → c n ≤ c m),
    (¬ ContinuousAt f 0) ∧
      (∀ U ∈ 𝓝 (0 : Fin d → AddCircle (1 : ℝ)),
        ∀ B : ℝ, ∃ x ∈ U, B < |f x|) := by
  sorry

end OMA.S_mo_361852
