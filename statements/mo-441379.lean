import Mathlib

/-!
# Monochromatic squares in finite colorings of the grid

The question defines `f(r)` as the least `N` such that every `r`-coloring of `{1,…,N}²` has a
monochromatic square `(x,y), (x+d,y), (x,y+d), (x+d,y+d)` with `d ≠ 0`, and asks for better bounds on
`f(r)`. Formalized here: the infinite form of the theorem that makes such squares unavoidable (Gallai's
theorem, a case of Hales-Jewett): every coloring of `ℕ²` with `r` colors has a monochromatic square
of side `d > 0`.

Source: https://mathoverflow.net/questions/441379
-/

namespace OMA.S_mo_441379

theorem main : ∀ (r : ℕ) (C : ℕ × ℕ → Fin r), ∃ x y d : ℕ, 0 < d ∧ C (x, y) = C (x + d, y) ∧
    C (x, y) = C (x, y + d) ∧ C (x, y) = C (x + d, y + d) := by
  sorry

end OMA.S_mo_441379
