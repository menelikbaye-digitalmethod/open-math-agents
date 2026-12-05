import Mathlib

/-!
# A301718: Coordination sequence for node of type V2 in "kre" 2-D tiling (or net): a(n) ~ 28*n/5

Source: https://oeis.org/A301718
Credit: @marcusbuffett

Entry (N. J. A. Sloane, Mar 26 2018), offset 0. Data: 1, 5, 11, 17, 23, 28, 33, 39, 45, 51, ...
Conjecture (Stefano Spezia, Mar 29 2023): a(n) ~ 28*n/5.

The entry records the generating function (x^4+2*x^3+x^2+2*x+1)*(x+1)^2 / ((1-x)*(1-x^5))
(N. J. A. Sloane, Mar 28 2018), with "Linear recurrence and g.f. confirmed by Shutov/Maleev link"
(Ray Chandler, Aug 30 2023; https://doi.org/10.1515/zkri-2020-0002). Its denominator is
(1-x)(1-x^5) and its numerator has degree six, so the first seven terms and the recurrence
a(n+7) = a(n+6) + a(n+2) - a(n+1) specify the sequence at every index; `shell` below is that
definition, the same one used for this sequence in the formalization of the partial-sum entry
https://oeis.org/A301719. The asymptotic claim is stated as the ratio a(n) / (28 n / 5)
tending to 1.
-/

namespace OMA.S_oeis_a301718

/-- A301718(n): the coordination sequence, from its first seven terms and the recurrence given
by its generating function. -/
def shell : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 11
  | 3 => 17
  | 4 => 23
  | 5 => 28
  | 6 => 33
  | n + 7 => shell (n + 6) + shell (n + 2) - shell (n + 1)

open Filter Topology in
/-- Spezia's conjecture: a(n) ~ 28*n/5. -/
theorem main :
    Tendsto (fun n : ℕ => (shell n : ℝ) / (28 * (n : ℝ) / 5)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a301718
