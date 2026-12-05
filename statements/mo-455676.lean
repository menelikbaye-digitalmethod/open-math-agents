import Mathlib

namespace OMA.S_mo_455676

/-- In the described two-type process, if type 1 is selected as the
majority and has m particles, each such particle produces exactly one
child. The total next generation is therefore exactly m, regardless of
how the children split between types. If the other type has n>0 particles,
the total population strictly decreases. This covers either outcome of a
tie when type 1 is selected, and does not analyze extinction times.

Source: https://mathoverflow.net/questions/455676
Formalization: A Boolean offspring label records each child's type; the
two counts partition the m reproducing parents. -/
theorem main : ∀ (m n : ℕ) (child : Fin m → Bool),
    let count₁ := (Finset.univ.filter (fun i => child i = true)).card
    let count₂ := (Finset.univ.filter (fun i => child i = false)).card
    count₁ + count₂ = m ∧ (0 < n → count₁ + count₂ < m+n) := by
  sorry

end OMA.S_mo_455676