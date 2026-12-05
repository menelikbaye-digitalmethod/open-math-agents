import Mathlib

/-!
# Prime factors of orders along an ascending chain of simple groups

Source: https://mathoverflow.net/questions/441151
Credit: @petepp2

Does there exist a sequence `(Sₙ)` of nonabelian finite simple groups with `|Sₙ| → ∞` and
`ω(|Sₙ|)` bounded (`ω` = number of distinct prime factors)? This seems out of reach; the question
asks about the variant where the sequence is strictly ascending: each `Sₙ` is isomorphic to a
proper subgroup of `Sₙ₊₁`.

We state the existence of such a strictly ascending sequence with bounded `ω(|Sₙ|)` (strict
ascent forces `|Sₙ| → ∞`).
-/

namespace OMA.S_mo_441151

/-- MathOverflow 441151: there is a strictly ascending sequence of nonabelian finite simple groups
whose orders have a bounded number of distinct prime factors. -/
theorem main : ∃ (S : ℕ → Type) (_ : ∀ k, Group (S k)) (_ : ∀ k, Finite (S k)),
    (∀ k, IsSimpleGroup (S k) ∧ ∃ a b : S k, a * b ≠ b * a) ∧
    (∀ k, ∃ f : S k →* S (k + 1), Function.Injective f ∧ ¬ Function.Surjective f) ∧
    ∃ B : ℕ, ∀ k, (Nat.card (S k)).primeFactors.card ≤ B := by
  sorry

end OMA.S_mo_441151
