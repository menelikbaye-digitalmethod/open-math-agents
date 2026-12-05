import Mathlib

/-!
# Limit of the real part of a geometric sequence

Source: https://mathoverflow.net/questions/334192
Credit: @jarrettbranch

The question asks to show that `lim_{n→∞} |Re(((1+i√7)/2)^n)| = ∞`, which *turned out to be
surprisingly hard*. (With `z = (1+i√7)/2 = √2 e^{iθ}`, `|Re(z^n)| = 2^{n/2} |cos(nθ)|`. Writing
`z^n = (a_n + i b_n √7)/2^n` leads to the equation `2^d = a^2 + 7b^2`.)

Conventions:
* `z = (1 + i√7)/2 ∈ ℂ`. `main` states that `|Re(z^n)| → ∞` as `n → ∞`, i.e. it tends to `atTop`
  in `ℝ`.
-/

namespace OMA.S_mo_334192

/-- `z = (1 + i√7)/2`. -/
noncomputable def z : ℂ := (1 + Complex.I * (Real.sqrt 7 : ℂ)) / 2

/-- The statement of mo-334192: `|Re(z^n)| → ∞`. -/
theorem main : Filter.Tendsto (fun n : ℕ => |(z ^ n).re|) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_334192
