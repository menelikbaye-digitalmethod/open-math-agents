import Mathlib

/-!
# OEIS A222763

R. H. Hardin counts normalized binary arrays with two columns. Gus Wiseman
conjectures that the same number counts compositions with a specified
alternating sum. Source: https://oeis.org/A222763
Credit: @tembot-kerefov
-/

namespace OMA.S_oeis_a222763

/-- In row-major order the horizontal edges join positions 0–1, 2–3, ...
and the antidiagonals join positions 1–2, 3–4, ... . -/
def edgeChanges (w : List Bool) : List Bool :=
  List.zipWith (· != ·) w w.tail

/-- A cell is marked if either incident edge changes value. Missing edges
at the two ends contribute `false`. The empty array has zero marked cells. -/
def marked (w : List Bool) : ℕ :=
  let e := edgeChanges w
  (List.zipWith (· || ·) (false :: e) (e ++ [false])).count true

/-- A length-`2*n` word gives the entries of an `n` by 2 array in row-major
order. In a nonempty binary array, introducing new values in the order 0, 1
is equivalent to the first bit being 0. -/
abbrev Arrays (n : ℕ) :=
  {w : List Bool // w.length = 2*n ∧ w.head? ≠ some true ∧ marked w = n}

/-- Alternating sum with positive first term, as in the source example
`1 - 3 + 5 = 3`. -/
def alternate : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) - alternate xs

/-- Ordered lists of positive parts with the given total and alternating sum. -/
abbrev Comps (n : ℕ) :=
  {p : List ℕ // (∀ x ∈ p, 0 < x) ∧ p.sum = 2*n+1 ∧ alternate p = (p.length : ℤ)}

theorem main : ∀ n : ℕ, Nat.card (Arrays n) = Nat.card (Comps n) := by
  sorry

end OMA.S_oeis_a222763
