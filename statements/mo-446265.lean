import Mathlib

/-!
# How much information can we extract about such a group?

Source: https://mathoverflow.net/questions/446265
Credit: @yhay81

The question considers a group `G` such that for all positive integers `m, n, r` there are
`g, h ∈ G` with `|g| = m`, `|h| = n` and `|gh| = r` (`|g|` is the order of `g`), and lists as
elementary known properties of such a group: `G` can't be finite, `G` can't be cyclic, and `G`
has to be non abelian.

A comment points out that the property as written can never hold: if one of `m, n, r` is `1`,
the other two must be equal (for instance `m = 1` forces `g = 1` and then `|gh| = |h|`), so one
should assume `m, n, r > 1`. Both points are stated here, with `orderOf`:

1. no group has the property for all positive `m, n, r`;
2. a group with the property for all `m, n, r > 1` is infinite, not cyclic, and not abelian
   (it has two elements that do not commute).

Not stated here: the classification asked for, which the comments explain is hopeless.
-/

namespace OMA.S_mo_446265

theorem main :
    (∀ (G : Type) [Group G],
      ¬ ∀ m n r : ℕ, 0 < m → 0 < n → 0 < r →
        ∃ g h : G, orderOf g = m ∧ orderOf h = n ∧ orderOf (g * h) = r) ∧
    ∀ (G : Type) [Group G],
      (∀ m n r : ℕ, 1 < m → 1 < n → 1 < r →
        ∃ g h : G, orderOf g = m ∧ orderOf h = n ∧ orderOf (g * h) = r) →
      Infinite G ∧ ¬ IsCyclic G ∧ ∃ a b : G, a * b ≠ b * a := by
  sorry

end OMA.S_mo_446265
