import Mathlib

/-!
# Number of elements in the spectrum of a finite simple group

Source: https://mathoverflow.net/questions/278200
-- Credit: @max-otc

For a finite group `G`, the spectrum `ω(G)` is the set of element orders of `G`, and `μ(G)` is
the subset of `ω(G)` consisting of those elements that are maximal with respect to divisibility.

Claim (asked in the question): for every finite non-abelian simple group `G`, `|μ(G)| ≥ 3`.

Conventions: `ω(G)` is `Set.range (orderOf : G → ℕ)`; `μ(G)` is the set of `n ∈ ω(G)` such that
every `m ∈ ω(G)` with `n ∣ m` equals `n`; non-abelian means some pair of elements fails to
commute; the cardinality is `Set.ncard` (`μ(G)` is finite since `G` is finite).
-/

namespace OMA.S_mo_278200

/-- The spectrum `ω(G)`: the set of element orders of `G`. -/
def omega (G : Type) [Group G] : Set ℕ := Set.range (orderOf : G → ℕ)

/-- `μ(G)`: the elements of `ω(G)` maximal with respect to divisibility. -/
def mu (G : Type) [Group G] : Set ℕ :=
  {n | n ∈ omega G ∧ ∀ m ∈ omega G, n ∣ m → m = n}

theorem main : ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    (∃ a b : G, a * b ≠ b * a) → 3 ≤ (mu G).ncard := by
  sorry

end OMA.S_mo_278200
