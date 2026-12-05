import Mathlib

namespace OMA.S_oeis_a097391

open Finset

/-- One subhierarchy consists of a nonempty first level and an optional
second level. The disjoint union of subhierarchies is unordered, as in
the examples of A097391. -/
def admissible (n : ℕ) (h : Multiset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ h, 0 < c.1) ∧ (∃ c ∈ h, 0 < c.2) ∧
    (h.map (fun c => c.1 + c.2)).sum = n

/-- Generate the coefficient of x^n in the product of geometric
series with the specified positive weights. -/
def coeff : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | w :: ws, n => ∑ j ∈ range (n / w + 1), coeff ws (n - w * j)

/-- The published formula A378854(n) = 3*(A000219(n-2)-A000041(n-2)).
The geometric factor of weight i occurs i times for plane partitions
and once for ordinary partitions. -/
def solidCount (n : ℕ) : ℕ :=
  let t := n - 2
  let weights := (List.range t).map (· + 1)
  3 * (coeff (weights.flatMap fun w => List.replicate w w) t - coeff weights t)

/-- The conjectured equality of A097391 and A378854 divided by three,
on the common domain of their published indices. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    Nonempty (Fin (solidCount n / 3) ≃ { h : Multiset (ℕ × ℕ) // admissible n h }) := by
  sorry

end OMA.S_oeis_a097391
