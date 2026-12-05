import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Order

namespace OMA.S_arxiv_2009_04585

open scoped BigOperators

-- https://arxiv.org/abs/2009.04585

/-- Proposition 2.15 in the nonnegative coordinates of the fantastack cone.
The vectors v are the images of its coordinate rays, and q is the strictly
positive integral dual functional provided by the pointed target cone. -/
theorem main : ∀ {ι N : Type*} [Fintype ι] [AddCommGroup N]
    (v : ι → N) (q : N →+ ℤ) (hq : ∀ i, 0 < q (v i)) (w : N),
    {a : ι → ℕ | ∑ i, a i • v i = w}.Finite := by
  sorry

end OMA.S_arxiv_2009_04585
