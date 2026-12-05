import Mathlib

/-!
# The weights of Totaro's klt varieties with ample canonical class

Source: https://arxiv.org/abs/2210.11354, Theorem 1.1 (label `ample`) and the first part of its
proof (Burt Totaro, "Klt varieties with conjecturally minimal volume")

Let `s_0 = 2`, `s_{k+1} = s_k (s_k - 1) + 1` be Sylvester's sequence. For `n ≥ 2` the theorem
takes `a_{n+1} = (s_n^2 - s_n + 2)/4` for even `n` and `(s_n^2 - 3 s_n + 4)/4` for odd `n`,
`a_n = (s_n - 2) a_{n+1} + (s_n - 1)`, `x = 1 + a_n + a_{n+1}`, `d = (s_n - 1) x` and
`a_i = d / s_i` for `0 ≤ i ≤ n - 1`, and builds a hypersurface of degree `d` in
`P^{n+1}(a_0, ..., a_{n+1})`. Stated here is the arithmetic the proof checks about these
numbers:

* the divisions are exact: `4` divides the numerator of `a_{n+1}`, and `s_i` divides `d` for
  `i < n`, and all `n + 2` weights are positive;
* the weighted projective space is well-formed: for each `j`, the weights `a_i` with `i ≠ j`
  have greatest common divisor `1` (stated as: every common divisor of them is `1`);
* the degree identities of the proof: `d = s_n a_n + a_{n+1}`, `d - (a_0 + ... + a_{n-1}) = x`
  (which gives `K_X = O_X(1)`), and that the last monomial of the displayed equation has degree
  `d`: `d = a_1 + ... + a_{n-1} + a_n + b a_{n+1}` with `b = (s_n^2 - 2 s_n + 7)/2` for even
  `n`, and `d = a_1 + ... + a_{n-1} + 2 a_n + b a_{n+1}` with `b = (s_n^2 - 4 s_n + 11)/2`
  for odd `n` (the proof writes out the even case and says the odd case is similar).

All numbers are natural numbers and `/` is `Nat` division. The subtractions never truncate,
since `s_n ≥ 7` for `n ≥ 2`. The weight `a_i` is `a n i` for `i ≤ n + 1`.

Credit: @yhay81

Not stated: the geometry (that the hypersurface exists, is well-formed and klt, has
`K_X = O_X(1)`, and its volume), and the paper's conjecture that this volume is the minimum
among klt projective `n`-folds with ample canonical class.
-/

namespace OMA.S_arxiv_2210_11354

/-- Sylvester's sequence `2, 3, 7, 43, 1807, ...`. -/
def s : ℕ → ℕ
  | 0 => 2
  | k + 1 => s k * (s k - 1) + 1

/-- The last weight `a_{n+1}`. -/
def top (n : ℕ) : ℕ :=
  if Even n then (s n ^ 2 - s n + 2) / 4 else (s n ^ 2 - 3 * s n + 4) / 4

/-- The weight `a_n`. -/
def an (n : ℕ) : ℕ := (s n - 2) * top n + (s n - 1)

/-- `x = 1 + a_n + a_{n+1}`. -/
def x (n : ℕ) : ℕ := 1 + an n + top n

/-- The degree `d = (s_n - 1) x`. -/
def d (n : ℕ) : ℕ := (s n - 1) * x n

/-- The weight `a_i` of `P^{n+1}(a_0, ..., a_{n+1})`, for `i ≤ n + 1`. -/
def a (n i : ℕ) : ℕ := if i < n then d n / s i else if i = n then an n else top n

theorem main : ∀ n : ℕ, 2 ≤ n →
    (Even n → 4 ∣ s n ^ 2 - s n + 2) ∧ (¬ Even n → 4 ∣ s n ^ 2 - 3 * s n + 4) ∧
    (∀ i < n, s i ∣ d n) ∧
    (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n ∧
    (Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + a n n +
      (s n ^ 2 - 2 * s n + 7) / 2 * a n (n + 1)) ∧
    (¬ Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + 2 * a n n +
      (s n ^ 2 - 4 * s n + 11) / 2 * a n (n + 1)) := by
  sorry

end OMA.S_arxiv_2210_11354
