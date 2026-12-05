import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1812_08384

/-- Highest weight determined by equation (2.37). -/
def j (t : ℚ) (r s : ℤ) : ℚ :=
  ((r : ℚ) - (s : ℚ) * t - 1) / 2

/-- Conformal weight from equation (2.39). -/
def h (t : ℚ) (r s : ℤ) : ℚ :=
  (((r : ℚ) - (s : ℚ) * t)^2 - 1) / (4 * t)

/-- Source: https://arxiv.org/abs/1812.08384, equations (3.64) and (2.40).
The arithmetic count of fundamental string functions is stated after clearing the denominator.
The other identities reflect the extended integer indices of the two weights. -/
theorem main :
    (∀ n : ℕ, 0 < n →
      4 * ((∑ i ∈ Finset.range (n + 1), (i + 2) / 2) - (n + 1) / 2) =
        (n + 1)^2 + if n % 2 = 0 then 3 else 0) ∧
    (∀ (t : ℚ) (r s : ℤ), t ≠ 0 →
      j t (-r) s = j t r s - (r : ℚ) ∧
      h t (-r) s = h t r s + (r : ℚ) * (s : ℚ) ∧
      j t (-r) (-s) = -j t r s - 1 ∧
      h t (-r) (-s) = h t r s) := by
  sorry

end OMA.S_arxiv_1812_08384
