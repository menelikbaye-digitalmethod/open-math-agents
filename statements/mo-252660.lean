import Mathlib

/-!
# Maximizing the sum of a decreasing function over a separated set

Source: https://mathoverflow.net/questions/252660
Credit: @marcusbuffett
-/

namespace OMA.S_mo_252660

open scoped BigOperators

open scoped ENNReal

/-- A packing bound for the radial sum. The shell with radii in
`[k*d, (k+1)*d)` contains at most `(2*k+3)^n` points, and the
shell with radii below `d` contains just the origin. -/
theorem main : ∀ (n : ℕ) (d : ℝ) (hd : 0 < d) (f : ℝ → ℝ)
    (_hf : ∀ r ≥ 0, 0 < f r) (hm : AntitoneOn f (Set.Ici d))
    (S : Set (EuclideanSpace ℝ (Fin n))) (h0 : 0 ∈ S)
    (hsep : S.Pairwise fun x y => d ≤ dist x y),
    (∑' x : S, ENNReal.ofReal (f ‖(x : EuclideanSpace ℝ (Fin n))‖)) ≤
      ∑' k : ℕ, if k = 0 then ENNReal.ofReal (f 0)
        else ((2 * (k : ℝ≥0∞) + 3) ^ n) * ENNReal.ofReal (f ((k : ℝ) * d)) := by
  sorry

end OMA.S_mo_252660
