import Mathlib

namespace OMA.S_mo_471486

def term (h k j : ℕ) : ℚ :=
  ((j : ℚ) / k - 1 / 2) *
    (if j * h % k = 0 then 0 else ((j * h % k : ℕ) : ℚ) / k - 1 / 2)

def dedekind (h k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k - 1), term h k (i + 1)

theorem main : ∀ p q : ℕ, 0 < q → q < p → Odd p → Odd q → Nat.Coprime p q →
    (∑ i ∈ Finset.range (p - 1), (-1 : ℚ) ^ ((i + 1) * q / p)) =
      8 * dedekind q (2 * p) - 4 * dedekind q p := by
  sorry

end OMA.S_mo_471486
