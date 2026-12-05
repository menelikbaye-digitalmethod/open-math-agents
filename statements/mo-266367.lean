import Mathlib

/-!
# Smallest set of couples in [n] stable by permutations

Source: https://mathoverflow.net/questions/266367
Credit: @yhay81

The question asks for the smallest set `S` of pairs `(x, y)` of distinct elements of `[n]`
such that for every permutation `p` of `[n]` some pair of `S` is sent by `p` (coordinatewise)
to a pair of `S`. Two comments give upper bounds:

* any such set with more than `(n^2 - n)/2` pairs works, by pigeonhole: `S` and its image
  under `p` both lie among the `n^2 - n` pairs of distinct elements, so they must meet;
* the `2n - 2` pairs `(1, i)` and `(i, 1)` for `i ≠ 1` work: use the pair `(1, p⁻¹(1))` if
  `p(1) ≠ 1`, and the pair `(1, p⁻¹(2))` otherwise.

This file states both claims. Elements of `[n]` are `Fin n`; in the second claim the
distinguished element `1` is `0 : Fin (n + 2)`.
-/

namespace OMA.S_mo_266367

theorem main :
    (∀ n : ℕ, ∀ S : Finset (Fin n × Fin n), (∀ x ∈ S, x.1 ≠ x.2) →
        n ^ 2 - n < 2 * S.card →
        ∀ p : Equiv.Perm (Fin n), ∃ a ∈ S, ∃ b ∈ S, p a.1 = b.1 ∧ p a.2 = b.2) ∧
    (∀ n : ℕ, ∀ p : Equiv.Perm (Fin (n + 2)), ∃ a b : Fin (n + 2) × Fin (n + 2),
        ((a.1 = 0 ∧ a.2 ≠ 0) ∨ (a.2 = 0 ∧ a.1 ≠ 0)) ∧
        ((b.1 = 0 ∧ b.2 ≠ 0) ∨ (b.2 = 0 ∧ b.1 ≠ 0)) ∧
        p a.1 = b.1 ∧ p a.2 = b.2) := by
  sorry

end OMA.S_mo_266367
