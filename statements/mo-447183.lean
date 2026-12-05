import Mathlib

/-!
# Large prime factors of the orders of finite simple groups

Source: https://mathoverflow.net/questions/447183
Credit: @jarrettbranch

Let `p(G)` be the largest prime factor of `|G|`. *Question 2: Is it true that for every finite
simple group `G` of sufficiently large order, we either have `G ≅ A_n` for some `n` or
`p(G) > log_2 |G|`?* (and whether `|G| > |E_7(4)|` is large enough; not formalized).

Conventions:
* Finite simple groups are groups on arbitrary finite types with `IsSimpleGroup`; `A_n` is
  `alternatingGroup (Fin n)`. `p(G) > log_2 |G|` is stated as: some prime `p ∣ |G|` has
  `log_2 |G| < p`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_447183

/-- Question 2 of mo-447183, in the affirmative. -/
theorem main : ∃ N : ℕ, ∀ (G : Type) [Group G] [Fintype G], IsSimpleGroup G →
    N < Fintype.card G →
    (∃ n : ℕ, Nonempty (G ≃* alternatingGroup (Fin n))) ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ Fintype.card G ∧ Real.logb 2 (Fintype.card G) < p := by
  sorry

end OMA.S_mo_447183
