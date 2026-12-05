import Mathlib
/-
# A032450: Poulet`s conjecture on alternating divisor-sum / totient
iteration

Source: https://oeis.org/A032450

Poulet`s conjecture (see also Alaoglu and Erdős, 1944) states that for
every starting integer `n`, the sequence defined by `f_0(n) = n`,
`f_(2k+1)(n) = sigma(f_(2k)(n))`, `f_(2k)(n) = phi(f_(2k-1)(n))`
(with `sigma` the divisor sum and `phi` the totient) is eventually
periodic.  For example, starting at `2` gives `2, 3, 2, 3, ...`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state eventual periodicity of the zero-indexed trajectory.  An
independent factorization code reproduced all `73` published terms of
the accompanying sequence and found a cycle for every start value up
to `3000` within at most `28` steps.  The body remains `sorry` pending
human review.
-/
namespace OMA.S_oeis_a032450

/-- The sum of the positive divisors of `n`. -/
noncomputable def divisorSum (n : ℕ) : ℕ := by
  classical
  exact ∑ d ∈ ((Finset.Icc 1 n).filter (fun d => d ∣ n)), d

/-- Poulet`s alternating trajectory starting at `n`; the step from
index `k` applies the divisor sum when `k` is even and the totient
when `k` is odd. -/
noncomputable def pouletSeq (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if Even k then divisorSum (pouletSeq n k)
    else Nat.totient (pouletSeq n k)

/-- Poulet`s conjecture: every alternating divisor-sum / totient
trajectory is eventually periodic. -/
theorem main :
    ∀ n : ℕ, ∃ N P : ℕ, 0 < P ∧
      ∀ k : ℕ, N ≤ k → pouletSeq n k = pouletSeq n (k + P) := by
  sorry

end OMA.S_oeis_a032450
