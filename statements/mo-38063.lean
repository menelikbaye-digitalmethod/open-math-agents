import Mathlib

namespace OMA.S_mo_38063

/-- Integer relation detection for Subset Sum or NPP?
Source: https://mathoverflow.net/questions/38063

The explicit weights for `t`, the `x i`, and the `y i` give a single integer
relation. Small here means sup norm at most one, with the zero relation
excluded. This is an exact encoding, not a guarantee about an approximate
relation finder. -/
theorem main : ∀ (n : ℕ) (a : Fin n → ℤ) (T : ℤ),
    (∃ b : Fin n → Bool, (∑ i, if b i then a i else 0) = T) ↔
    (∃ (t : ℤ) (x y : Fin n → ℤ),
      (-1 ≤ t ∧ t ≤ 1) ∧
      (∀ i, (-1 ≤ x i ∧ x i ≤ 1) ∧ (-1 ≤ y i ∧ y i ≤ 1)) ∧
      (t ≠ 0 ∨ ∃ i, x i ≠ 0 ∨ y i ≠ 0) ∧
      t * (-(∑ i : Fin n, (5 : ℤ)^i.val) - T * 5^n) +
        (∑ i, x i * (5 : ℤ)^i.val) +
        (∑ i, y i * (2 * (5 : ℤ)^i.val + a i * 5^n)) = 0) := by
  sorry

end OMA.S_mo_38063
