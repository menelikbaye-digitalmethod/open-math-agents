import Mathlib

/-!
# On the Groups of Order $(p^2+1)/2$

Source: https://mathoverflow.net/questions/158476
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (MathOverflow 158476): Is it possible that we can conclude that any group of order
`(p^2 + 1) / 2`, where `p > 13` and `p ≠ 239` is a prime, has an abelian and normal Sylow subgroup?

We state the affirmative answer; a refutation of this statement would answer the question in the
negative.

Conventions.
* `p` is a prime with `13 < p` and `p ≠ 239`. For odd `p` the number `p ^ 2 + 1` is even, so
  `(p ^ 2 + 1) / 2` is the exact quotient. (The excluded value gives `(239 ^ 2 + 1) / 2 = 13 ^ 4`.)
* `G` is any group with `Nat.card G = (p ^ 2 + 1) / 2`.
* A Sylow subgroup is `P : Sylow q G` for a prime `q`. It is required to be nontrivial (otherwise
  every prime not dividing the order would give a trivial example), normal, and abelian.
-/

namespace OMA.S_mo_158476

/-- Every group of order `(p ^ 2 + 1) / 2`, for a prime `p > 13` with `p ≠ 239`, has a nontrivial
Sylow subgroup that is normal and abelian. -/
theorem main : ∀ p : ℕ, p.Prime → 13 < p → p ≠ 239 →
    ∀ (G : Type) [Group G], Nat.card G = (p ^ 2 + 1) / 2 →
      ∃ q : ℕ, q.Prime ∧ ∃ P : Sylow q G,
        (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G).Normal ∧
          ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := by
  sorry

end OMA.S_mo_158476
