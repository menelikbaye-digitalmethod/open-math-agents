import Mathlib

/-!
# How to estimate an integral by the variation and upper bound of the integrand?

Source: https://mathoverflow.net/questions/448418
Credit: @marcusbuffett
-/

open Set
open scoped BigOperators

namespace OMA.S_mo_448418

noncomputable def variation (f : ℝ → ℝ) (x δ : ℝ) : ℝ :=
  sSup ((fun y => |f x - f y|) '' Icc x (x + δ))

/-- On each mesh cell intersecting the middle interval, use the smaller
of the cumulative variation estimate and the global bound. The final
cell is weighted by its actual length. -/
theorem main :
    ∀ (f : ℝ → ℝ), Continuous f →
    ∀ (a c δ : ℝ) (k n : ℕ),
      0 < δ → (k : ℝ) * δ ≤ c → c ≤ a → k ≤ n → c ≤ (n : ℝ) * δ →
      let M := sSup ((fun x => |f x|) '' Icc 0 a)
      let u (i : ℕ) := min c ((i : ℝ) * δ)
      |∫ x in (k : ℝ) * δ..c, f x - f 0| ≤
        ∑ i ∈ Finset.Ico k n, (u (i + 1) - u i) *
          min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
  sorry

end OMA.S_mo_448418
