import Mathlib

/-!
# Two weighted sums over binary words

Let `A(m,n)` be the set of binary words `α = (α_1, ..., α_{m+n-2})` with `m-1` zeros and `n-1`
ones. For `α` and `1 ≤ i ≤ m+n-2` put `b_i = #{j < i : α_j ≠ α_i} + 1` and
`c_i = #{j ≤ i : α_j = α_i}`. Writing `L = m+n-2`, the question states (with proofs in the
linked answers) the two identities
`∑_α b_1 ⋯ b_L / (b_L (b_L + b_{L-1}) ⋯ (b_L + ⋯ + b_1)) = m n / (m+n-1)!` and
`∑_α 1 / (c_L (c_L + c_{L-1}) ⋯ (c_L + ⋯ + c_1)) = 2^{m-1} 2^{n-1} / ((2m-2)! (2n-2)!)`.

This statement formalizes only the finite special cases `1 ≤ m, n ≤ 5` of these two stated
identities, as equalities in `ℚ` (words are functions `Fin (m+n-2) → Bool`, with `false` for `0`).
The general formula asked for in the question is not formalized.

Source: https://mathoverflow.net/questions/372678

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_372678

/-- `b_i = #{j < i : α_j ≠ α_i} + 1` (0-indexed positions). -/
def bw {L : ℕ} (α : Fin L → Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j < i ∧ α j ≠ α i)).card + 1

/-- `c_i = #{j ≤ i : α_j = α_i}` (0-indexed positions). -/
def cw {L : ℕ} (α : Fin L → Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j ≤ i ∧ α j = α i)).card

/-- The denominator `v_L (v_L + v_{L-1}) ⋯ (v_L + ⋯ + v_1)`: the product over `k = 1..L` of the
sum of the last `k` entries. -/
def den {L : ℕ} (v : Fin L → ℕ) : ℚ :=
  ∏ k ∈ Finset.range L, ∑ i ∈ Finset.univ.filter (fun i : Fin L => L - (k + 1) ≤ i.val), (v i : ℚ)

/-- The words with `m - 1` zeros (`false`) and `n - 1` ones (`true`). -/
def words (m n : ℕ) : Finset (Fin (m + n - 2) → Bool) :=
  Finset.univ.filter (fun α => (Finset.univ.filter (fun i => α i = false)).card = m - 1)

/-- First sum: `∑_α b_1 ⋯ b_L / den(b)`. -/
def sum1 (m n : ℕ) : ℚ :=
  ∑ α ∈ words m n, (∏ i, (bw α i : ℚ)) / den (bw α)

/-- Second sum: `∑_α 1 / den(c)`. -/
def sum2 (m n : ℕ) : ℚ :=
  ∑ α ∈ words m n, 1 / den (cw α)

/-- Sanity control: for `m = n = 2` the first sum is `4/3! = 2/3`. -/
example : sum1 2 2 = 2 / 3 := by decide +kernel

theorem main : ∀ m ∈ Finset.Icc 1 5, ∀ n ∈ Finset.Icc 1 5,
    sum1 m n = ((m * n : ℕ) : ℚ) / ((m + n - 1).factorial : ℚ) ∧
    sum2 m n = ((2 ^ (m - 1) * 2 ^ (n - 1) : ℕ) : ℚ) /
      (((2 * m - 2).factorial * (2 * n - 2).factorial : ℕ) : ℚ) := by
  sorry

end OMA.S_mo_372678
