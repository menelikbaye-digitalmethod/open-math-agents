import Mathlib

/-!
# Strict increase up to the midpoint for the ordered-pair permutation count

Sources: https://oeis.org/A261602 and https://mathoverflow.net/questions/214941.
The first `k` entries are ordered by their first coordinates, and the
remaining entries by their second coordinates. The orders allow ties.
-/

namespace OMA.S_oeis_a261602

def admissible {n : ℕ} (k : ℕ) (p : Fin (n * n) ≃ Fin n × Fin n) : Prop :=
  (∀ i j : Fin (n * n), i < j → j.val < k → (p i).1 ≤ (p j).1) ∧
  (∀ i j : Fin (n * n), i < j → k ≤ i.val → (p i).2 ≤ (p j).2)

noncomputable def count (n k : ℕ) : ℕ :=
  {p : Fin (n * n) ≃ Fin n × Fin n | admissible k p}.ncard

theorem main :
    ∀ n k : ℕ, 0 < n → 0 < k → 2 * k ≤ n * n → count n (k - 1) < count n k := by
  sorry

end OMA.S_oeis_a261602
