import Mathlib

/-!
# Conjugacy class sizes and Thompson's conjecture for alternating groups

Source: https://mathoverflow.net/questions/209953
Credit: @petepp2

Let `N(G)` be the set of conjugacy class sizes of a finite group `G`, and let `G` be a finite group
with `N(G) = N(Aₙ)`. Let `p ≠ q` be primes with `n/2 < p, q < n`, and assume the Sylow `p`- and
`q`-subgroups of `G` are cyclic. Is it true that `q` divides `|x^G|` for every `x ∈ G` of order
`p`? (This is a step towards Thompson's conjecture for `Aₙ`.)

We state the positive answer.
-/

namespace OMA.S_mo_209953

/-- The set of conjugacy class sizes of `G`. -/
def classSizes (G : Type) [Group G] : Set ℕ :=
  {k | ∃ x : G, (conjugatesOf x).ncard = k}

/-- MathOverflow 209953. -/
theorem main : ∀ n p q : ℕ, p.Prime → q.Prime → p ≠ q → n < 2 * p → p < n → n < 2 * q → q < n →
    ∀ (G : Type) [Group G] [Finite G], classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ x : G, orderOf x = p → q ∣ (conjugatesOf x).ncard := by
  sorry

end OMA.S_mo_209953
