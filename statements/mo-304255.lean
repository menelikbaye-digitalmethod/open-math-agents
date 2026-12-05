import Mathlib

/-!
# A subadditive bijection on the positive reals

Source: https://mathoverflow.net/questions/304255
Credit: @MBMMurad

The question: "Does there exist a subadditive bijection f of the positive reals (0,∞) such that
liminf_{x→0+} f(x) = 0 and limsup_{x→0+} f(x) = 1?" It was cross-posted from Math.SE (question
2827433). No answer has been posted on MathOverflow; on Math.SE the only answer (a Hamel basis
construction) is not accepted, and a comment on it points out a gap in its subadditivity check.

Formalization notes:
* `f : ℝ → ℝ` maps `(0, ∞)` bijectively onto itself (`Set.BijOn`); its values outside `(0, ∞)`
  play no role.
* Subadditivity is required on the domain: `f (x + y) ≤ f x + f y` for all `x, y > 0`.
* The one-sided `liminf` and `limsup` are taken along `𝓝[>] 0` for the values coerced to `EReal`,
  a complete lattice, so they are the usual ones (no junk values for unbounded functions).
-/

namespace OMA.S_mo_304255

open Filter Topology

/-- Some subadditive bijection `f` of `(0, ∞)` has `liminf_{x→0+} f x = 0` and
`limsup_{x→0+} f x = 1`. -/
theorem main :
    ∃ f : ℝ → ℝ, Set.BijOn f (Set.Ioi 0) (Set.Ioi 0) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → f (x + y) ≤ f x + f y) ∧
      liminf (fun x => (f x : EReal)) (𝓝[>] 0) = 0 ∧
      limsup (fun x => (f x : EReal)) (𝓝[>] 0) = 1 := by
  sorry

end OMA.S_mo_304255
