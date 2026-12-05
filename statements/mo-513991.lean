import Mathlib

/-!
# Color a complete graph with functions on vertices and edges

Source: https://mathoverflow.net/questions/513991
Credit: @zarnab222-dev

The source considers W_j(k) = {(a_0, ..., a_k) in [j]^(k+1) : a_0 = 0, a_i <= max(a_0, ..., a_(i-1)) + 1 for
i in [k]} and states that W_2(k) = {0} x {0,1}^k and W_3(k) satisfy |W_2(k)| = 2^k and |W_3(k)| = (3^k + 1)/2
(for k >= 1). This states both counts for 1 <= k <= 7, the second one in the division-free form
2 |W_3(k)| = 3^k + 1.
Conventions: [j] = {0, ..., j - 1}, as in the examples of the source (W_2(k) has entries 0 and 1); a tuple is
a function Fin (k+1) -> N with values below j; max(a_0, ..., a_(i-1)) is the supremum over the indices l < i.
-/

namespace OMA.S_mo_513991

/-- The maximum of the entries of `a` before position `i`. -/
def prefixMax {k : ℕ} (a : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℕ :=
  (Finset.univ.filter fun l : Fin (k + 1) => l < i).sup a

/-- The set W_j(k) of the source. -/
def W (j k : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) => Finset.range j).filter fun a =>
    a 0 = 0 ∧ ∀ i : Fin (k + 1), 0 < i.val → a i ≤ prefixMax a i + 1

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → (W 2 k).card = 2 ^ k ∧ 2 * (W 3 k).card = 3 ^ k + 1 := by
  sorry

end OMA.S_mo_513991
