import Mathlib

namespace OMA.S_arxiv_2004_14000

/-- The triangular number `T_j = j (j + 1) / 2`. -/
def T (j : ℕ) : ℕ := j * (j + 1) / 2

/-- The additive intermediate sequence `a_n(k) = n + (n + 1) + ... + (n + k)
  = (k + 1) n + k (k + 1) / 2`. -/
def addSeq (n k : ℕ) : ℕ := (k + 1) * n + k * (k + 1) / 2

/-- `k` is a stopping index of the additive version: `k > 0` and `n + k + 1` divides `a_n(k)`.
`A(n)` is the least such `k`. -/
def AStops (n k : ℕ) : Prop := 0 < k ∧ (n + k + 1) ∣ addSeq n k

/-- `k > 0` and `T_n + T_k` is a triangular number; `Ξ(n)` is the least such `k`. -/
def XiProp (n k : ℕ) : Prop := 0 < k ∧ ∃ m : ℕ, T n + T k = T m

/-- The multiplicative intermediate sequence `b_n(k) = n (n + 1) ⋯ (n + k)`. -/
def mulSeq (n k : ℕ) : ℕ := ∏ i ∈ Finset.range (k + 1), (n + i)

/-- `k` is a stopping index of the multiplicative version: `k > 0` and `n + k + 1` divides
`b_n(k)`. `B(n)` is the least such `k`. -/
def BStops (n k : ℕ) : Prop := 0 < k ∧ (n + k + 1) ∣ mulSeq n k

/-- `κ > 0` and `n + κ` divides `κ!`; `β(n)` (OEIS A061836) is the least such `κ`. -/
def BetaProp (n κ : ℕ) : Prop := 0 < κ ∧ (n + κ) ∣ κ.factorial

/-- Main results of Sections 2 and 3 of Alekseyev, Myers, Schroeppel, Shannon, Sloane and
Zimmermann, Three Cousins of Recaman's Sequence (arXiv:2004.14000):
1. `A(2)` does not exist: no `k > 0` has `k + 3 ∣ a_2(k)`.
2. For `n ≥ 3`, `A(n)` exists and `A(n) ≤ n^2 - 2n - 1`.
3. Theorem 2.2: if `T_n + T_k = T_m` then `n + k ≥ m`, with equality iff `n = 0` or `k = 0`.
4. Theorem 2.4 (with the formula `A(n) = q_n + m - n`): for `n ≥ 3`, if `k = A(n)` and
   `q_n = a_n(k) / (n + k + 1)`, then `q_n = Ξ(n - 1)` and `T_{n-1} + T_{q_n} = T_m`
   with `m = n + k - q_n`.
5. Theorem 3.1: for `n ≥ 1`, `β(n) = B(n) + 1`.
6. Theorem 3.2: for `n ≥ 3`, `B(n)` exists and `B(n) ≤ n - 1`. -/
theorem main :
    (∀ k : ℕ, ¬ AStops 2 k) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, IsLeast {k | AStops n k} k ∧ k ≤ n ^ 2 - 2 * n - 1) ∧
    (∀ n k m : ℕ, T n + T k = T m → m ≤ n + k ∧ (m = n + k ↔ n = 0 ∨ k = 0)) ∧
    (∀ n k : ℕ, 3 ≤ n → IsLeast {k | AStops n k} k →
      IsLeast {q | XiProp (n - 1) q} (addSeq n k / (n + k + 1)) ∧
      T (n - 1) + T (addSeq n k / (n + k + 1)) = T (n + k - addSeq n k / (n + k + 1))) ∧
    (∀ n k : ℕ, 1 ≤ n → (IsLeast {k | BStops n k} k ↔ IsLeast {κ | BetaProp n κ} (k + 1))) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, IsLeast {k | BStops n k} k ∧ k ≤ n - 1) := by
  sorry

end OMA.S_arxiv_2004_14000
