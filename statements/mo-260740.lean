import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate

/-!
# Number of n-CNaks with dominant dimension at least two

Source: https://mathoverflow.net/questions/260740

An n-CNak is specified by its breakpoint i and smaller entry a. Its
entries are a before i and a + 1 from i onward. The dominant dimension
is the first time the first coordinate of the orbit starting at (i, a)
is zero. The statement counts the pairs whose orbit has no such hit
at either time 0 or time 1.
-/

namespace OMA.S_mo_260740

def syzygy (n i a : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  ((p.1 + p.2) % n, (if p.1 < i then a else a + 1) - p.2)

noncomputable def countAtLeastTwo (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1)).filter fun p =>
    ∀ k : ℕ, k < 2 → ((syzygy n p.1 p.2)^[k] p).1 ≠ 0).card

theorem main : ∀ n : ℕ, 0 < n → countAtLeastTwo n = (n - 1)^2 := by
  sorry

end OMA.S_mo_260740
