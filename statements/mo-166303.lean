import Mathlib

/-!
# Covariance matrix for number of powers in a word

Source: https://mathoverflow.net/questions/166303
Credit: @zarnab222-dev

The source lets O_k(w) be the number of occurrences of k-th powers u^k (u nonempty) as factors
of a binary word w of length n, takes w uniformly at random, and reports the covariance matrices
Sigma_2 = (1/4)(1), Sigma_3 = (1/16)(8 4; 4 3), Sigma_4 = (1/64)(60 40 18; 40 32 12; 18 12 7).
This states exactly those reported values for n = 2, 3, 4. A word of length n is a function
Fin n -> Bool; an occurrence of a k-th power is a pair (start position i, period L >= 1) with
i + k L <= n and w (i + j) = w (i + j mod L) for all j < k L. The covariance is
E[O_a O_b] - E[O_a] E[O_b] under the uniform distribution on the 2^n words.
-/

namespace OMA.S_mo_166303

/-- Letter at position `m` of a word of length `n` (false outside the word). -/
def letter {n : ℕ} (w : Fin n → Bool) (m : ℕ) : Bool :=
  if h : m < n then w ⟨m, h⟩ else false

/-- Number of occurrences of `k`-th powers in `w`: pairs (start `i`, period `L ≥ 1`). -/
def occ (k : ℕ) {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.range n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ =>
    p.1 + k * p.2 ≤ n ∧ ∀ j < k * p.2, letter w (p.1 + j) = letter w (p.1 + j % p.2))).card

/-- Covariance of `O_a` and `O_b` for a uniformly random binary word of length `n`. -/
def cov (n a b : ℕ) : ℚ :=
  (∑ w : Fin n → Bool, (occ a w * occ b w : ℚ)) / 2 ^ n -
    ((∑ w : Fin n → Bool, (occ a w : ℚ)) / 2 ^ n) * ((∑ w : Fin n → Bool, (occ b w : ℚ)) / 2 ^ n)

theorem main :
    cov 2 2 2 = 1 / 4 ∧
    cov 3 2 2 = 8 / 16 ∧ cov 3 2 3 = 4 / 16 ∧ cov 3 3 2 = 4 / 16 ∧ cov 3 3 3 = 3 / 16 ∧
    cov 4 2 2 = 60 / 64 ∧ cov 4 2 3 = 40 / 64 ∧ cov 4 2 4 = 18 / 64 ∧
    cov 4 3 2 = 40 / 64 ∧ cov 4 3 3 = 32 / 64 ∧ cov 4 3 4 = 12 / 64 ∧
    cov 4 4 2 = 18 / 64 ∧ cov 4 4 3 = 12 / 64 ∧ cov 4 4 4 = 7 / 64 := by
  sorry

end OMA.S_mo_166303
