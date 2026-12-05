import Mathlib

/-!
# Minimum number of blocks to remove so the corner-to-corner path is unique

Source: https://mathoverflow.net/questions/499752

Credit: @max-otc

Claim: in the n×n grid (4-adjacency), the minimum number of removed cells such that there is exactly one
self-avoiding path from one corner to the opposite corner is 1 for n=2, 2 for n=3, 4 for n=4, and 2n-5 for n≥5.
Conventions: cells are Fin n × Fin n; the two corners (0,0) and (n-1,n-1) are never removed; paths may go in
any direction (not only up/right); n ≥ 2.
-/

namespace OMA.S_mo_499752

/-- The grid graph on `Fin n × Fin n` (4-adjacency). -/
abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n)

/-- After removing the cells `S` (not containing `s`, `t`), there is exactly one simple path from `s` to `t`. -/
def UniquePath (n : ℕ) (S : Finset (Fin n × Fin n)) (s t : Fin n × Fin n) : Prop :=
  s ∉ S ∧ t ∉ S ∧ ∃! p : (grid n).Walk s t, p.IsPath ∧ ∀ v ∈ p.support, v ∉ S

/-- The conjectured minimum. -/
def f (n : ℕ) : ℕ :=
  if n = 2 then 1 else if n = 3 then 2 else if n = 4 then 4 else 2 * n - 5

theorem main : ∀ n : ℕ, ∀ hn : 2 ≤ n,
    IsLeast {k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧
      UniquePath n S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)} (f n) := by
  sorry

end OMA.S_mo_499752
