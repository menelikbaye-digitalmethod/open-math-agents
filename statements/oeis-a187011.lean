import Mathlib

/-!
# A187011: Determinant of the n X n matrix with (i,j)-entry equal to |p_i-p_j|, where p_k denotes the k-th prime.

Source: https://oeis.org/A187011
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A187011 (Zhi-Wei Sun, Aug 30 2013): Conjecture:
(-1)^(n-1)*a(n) > 0 for all n > 1, and |a(n)|^{1/n} tends to the infinity.

Conventions:
* The sequence has offset 0 (data 1, 0, -1, 12, -80, 1152, -5632, 61440, -278528, 2752512,
  -42467328, 182452224, ...).
* The matrix has rows and columns indexed by `Fin n`; the index i of the OEIS name (from 1 to n)
  is `i.val + 1`. The entries are integers and the determinant is `Matrix.det`.
* p_k is the k-th prime with p_1 = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth Nat.Prime 0
  = 2`), p_k is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below is p_k.
* |a(n)|^{1/n} is the real power `|(a n : ℝ)| ^ (1 / (n : ℝ))`, and `tends to the infinity` is
  `Filter.Tendsto ... Filter.atTop Filter.atTop`.
-/

namespace OMA.S_oeis_a187011

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A187011: the determinant of the n x n matrix with (i,j)-entry |p_i - p_j|. -/
noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of (fun i j : Fin n => |(pr (i.val + 1) : ℤ) - (pr (j.val + 1) : ℤ)|))

/-- The conjecture recorded in A187011. -/
theorem main : (∀ n : ℕ, 1 < n → 0 < (-1) ^ (n - 1) * a n) ∧
    Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ (1 / (n : ℝ))) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a187011
