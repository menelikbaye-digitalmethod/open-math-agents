import Mathlib

/-!
The question generalizes Wallis' product π/2 = (2/1)(2/3)(4/3)(4/5)⋯ to a family f(q) of products
whose blocks are raised to the powers 1/q^k, with f(1) = π/2 and f(2) = e/2, and asks for other
known values. This file states the case q = 1, Wallis' product: the partial products of
((2i + 2)/(2i + 1))·((2i + 2)/(2i + 3)) tend to π/2.

Source: https://mathoverflow.net/questions/452674
-/

namespace OMA.S_mo_452674

/-- Wallis' product: ∏_{i < k} ((2i + 2)/(2i + 1))·((2i + 2)/(2i + 3)) → π/2. -/
theorem main :
    Filter.Tendsto
      (fun k : ℕ => ∏ i ∈ Finset.range k, ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3)))
      Filter.atTop (nhds (Real.pi / 2)) := by
  sorry

end OMA.S_mo_452674
