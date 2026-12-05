import Mathlib

/-!
# Scoreboards after k rounds: component-wise sums of k permutations of (1, ..., n)
Question: for `S` the set of all permutations of the vector `(1, 2, ..., n)` and
`P = S + ... + S` (`k` summands, component-wise), is there a nice formula for `|P|` as a
function of `n` and `k`?

Formalized here: the set `P n k` is defined as in the question (`P n 0 = {0}` and
`P n (k+1) = P n k + S`, with `S` the set of the `n!` permutations of `(1, ..., n)` as vectors
`Fin n → ℕ`), and the small cases `|P| = k + 1` for `n = 2`, `k ≤ 4`; `|P| = 6, 19, 37, 61` for
`n = 3`, `k = 1, 2, 3, 4`; and `|P| = 24, 201` for `n = 4`, `k = 1, 2`, are stated (not the
general formula, which the question asks for).

Source: https://mathoverflow.net/questions/448967
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_448967

/-- The `n!` permutations of `(1, 2, ..., n)` as vectors. -/
def S (n : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ i => (σ i : ℕ) + 1)

/-- `P n k` is the set of component-wise sums of `k` elements of `S n`. -/
def P (n : ℕ) : ℕ → Finset (Fin n → ℕ)
  | 0 => {fun _ => 0}
  | k + 1 => ((P n k) ×ˢ (S n)).image (fun p => fun i => p.1 i + p.2 i)

theorem main : (∀ k : ℕ, k ≤ 4 → (P 2 k).card = k + 1) ∧
    (P 3 1).card = 6 ∧ (P 3 2).card = 19 ∧ (P 3 3).card = 37 ∧ (P 3 4).card = 61 ∧
    (P 4 1).card = 24 ∧ (P 4 2).card = 201 := by sorry

end OMA.S_mo_448967
