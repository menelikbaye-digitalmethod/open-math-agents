import Mathlib

/-!
# Relative marginal subgroup

Source: https://mathoverflow.net/questions/321023
Credit: @yhay81

For a word `w` in `k` variables, Philip Hall's marginal subgroup `w^*(G)` is the set of `a ∈ G`
such that multiplying any one argument of `w` by `a`, on the left or on the right, does not change
the value of `w`. As an example, the question says that for the one-variable word `w(x) = x^n`
the marginal subgroup is the subgroup of central elements of exponent `n`. (The asker later added
the note "not quite, see comments" after a comment pointed out a problem.)

Stated here is that example claim: for every group `G` and every `n > 0`, an element `a` is
marginal for `x^n` (that is, `(a g)^n = (g a)^n = g^n` for all `g`) exactly when `a` is central
and `a^n = 1`. The main question, whether a relative notion `w^*_G(H)` for subgroups `H ≤ G` has
been studied, asks for a definition and literature and is not stated.
-/

namespace OMA.S_mo_321023

theorem main :
    ∀ (G : Type) [Group G] (n : ℕ), 0 < n → ∀ a : G,
      ((∀ g : G, (a * g) ^ n = (g * a) ^ n ∧ (g * a) ^ n = g ^ n) ↔
        (a ∈ Subgroup.center G ∧ a ^ n = 1)) := by
  sorry

end OMA.S_mo_321023
