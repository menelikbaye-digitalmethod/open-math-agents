import Mathlib

namespace OMA.S_mo_127176

/-- Hall's marriage theorem for interval preferences (MathOverflow question 127176).
The grooms are the integers `1, ..., n`; bride `b : Fin m` accepts exactly the grooms in
the interval `A_b = [lo b, hi b]` (empty when `lo b > hi b`), which lies inside `[1, n]`.
A matching is an injective choice of an acceptable groom for every bride. The asker's
refinement of Hall's theorem: if no matching exists, then some interval `[x, y]` contains
fewer grooms than there are brides whose acceptable interval lies inside `[x, y]`. The
question asks whether this refinement is known; the statement asserts the refinement. -/
theorem main : ∀ (n m : ℕ) (lo hi : Fin m → ℕ),
    (∀ b, 1 ≤ lo b ∧ hi b ≤ n) →
    (¬ ∃ f : Fin m → ℕ, Function.Injective f ∧ ∀ b, f b ∈ Finset.Icc (lo b) (hi b)) →
    ∃ x y : ℕ, (Finset.Icc x y ∩ Finset.Icc 1 n).card <
      (Finset.univ.filter (fun b => Finset.Icc (lo b) (hi b) ⊆ Finset.Icc x y)).card := by
  sorry

end OMA.S_mo_127176
