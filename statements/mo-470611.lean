import Mathlib

/-!
# Could |2U+2V| be smaller than |U-V|?

Source: https://mathoverflow.net/questions/470611
Credit: @jarrettbranch

The question the asker is "actually thinking about": *Is there any example of finite integer set
U,V, s.t. U-V = {1,2,...,m}, U+U+V+V ≠ {1,2,...,m} (mod m) for some m.* That is, `U - V` covers
`1, ..., m` exactly, while the four-fold sumset `U + U + V + V` misses some residue class mod `m`.

Conventions:
* `U, V` are finite sets of integers and `m ≥ 1`. `U - V = {u - v}` is required to equal
  `{1, ..., m}` as a set. "`U+U+V+V ≠ {1,...,m} (mod m)`" means that the residues mod `m` of the
  sums `u₁ + u₂ + v₁ + v₂` are not all residues.
* The question asks whether an example exists. `main` states existence; a disproof shows that
  none exists.
-/

namespace OMA.S_mo_470611

/-- The question of mo-470611, stated as existence. -/
theorem main : ∃ (m : ℕ) (U V : Finset ℤ), 1 ≤ m ∧
    (∀ d : ℤ, (∃ u ∈ U, ∃ v ∈ V, d = u - v) ↔ (1 ≤ d ∧ d ≤ m)) ∧
    ∃ r : ℤ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ v₁ ∈ V, ∀ v₂ ∈ V, (u₁ + u₂ + v₁ + v₂) % m ≠ r % m := by
  sorry

end OMA.S_mo_470611
