import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Function on `ℤ/p^kℤ` with small Fourier transform?

Source: https://mathoverflow.net/questions/441860 (asked in February 2023).
Credit: @yhay81

For `f : ℤ/p^kℤ → ℂ` the question uses the Fourier transform
`f̂(ξ) = ∑_x f(x) e(-ξ x / p^k)`, `e(t) = e^{2π i t}`, and asks for an explicit
`f : ℤ/p^kℤ → {-1, 1}` with `|f̂(ξ)| ≪ p^{k/2}` for all `ξ`. It says that for `k = 1` there are
lots of choices: "we can let `f(ξ) = (ξ/p)` for `ξ ≠ 0`, and `f(ξ) = 1` (say) for `ξ = 0`".

Stated here: that `k = 1` example with an explicit constant: for an odd prime `p`, the function
`f` equal to the Legendre symbol `(x/p)` for `x ≠ 0` and to `1` at `x = 0` satisfies
`|f̂(ξ)| ≤ √p + 1` for every `ξ ∈ ℤ/pℤ`. The Legendre symbol is Mathlib's `quadraticChar`, and
`e(j/p)` is `ZMod.stdAddChar j = exp(2π i j / p)`.

Not stated here: the other `k = 1` examples (such as `((x³ + a x + b)/p)`) and the question
itself, an explicit construction for `k > 1`.
-/

namespace OMA.S_mo_441860

/-- `f(x) = (x/p)` for `x ≠ 0` and `f(0) = 1`. -/
noncomputable def fLeg (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℂ :=
  if x = 0 then 1 else ((quadraticChar (ZMod p) x : ℤ) : ℂ)

/-- `|f̂(ξ)| ≤ √p + 1` for all `ξ`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ ξ : ZMod p,
      ‖∑ x : ZMod p, fLeg p x * ZMod.stdAddChar (-(ξ * x))‖ ≤ Real.sqrt p + 1 := by
  sorry

end OMA.S_mo_441860
