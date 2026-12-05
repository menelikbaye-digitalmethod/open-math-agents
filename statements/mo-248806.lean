import Mathlib

namespace OMA.S_mo_248806

/-- If choices are positive integers, both players choosing 1 form a pure
Nash equilibrium in the two-player smallest-unique-number game: a unilateral
change cannot win. The same all-1 profile is not an equilibrium for three
players, because a single deviation to 2 wins. This does not classify mixed
strategies or games with more players.

Source: https://mathoverflow.net/questions/248806
Formalization: A winning number appears once and every smaller number does
not appear exactly once; the two- and three-player cases are checked. -/
theorem main :
    let wins : ℕ → List ℕ → Prop := fun a L =>
      L.count a = 1 ∧ ∀ b < a, L.count b ≠ 1
    (∀ k : ℕ, 1 ≤ k → ¬ wins k [k,1]) ∧
      ¬ wins 1 [1,1,1] ∧ wins 2 [2,1,1] := by
  sorry

end OMA.S_mo_248806