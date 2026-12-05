import Mathlib

/-!
# Divisors of φ(m) that do not divide m - 1 along odd arithmetic progressions

Source: https://mathoverflow.net/questions/339618
Credit: @marcusbuffett

Question (MathOverflow 339618, 2019). Motivated by Lehmer's totient problem, the asker observes
that composite numbers in certain odd arithmetic progressions (for example `8k + 3`, `6k + 5`,
`12k + 7`) always have many divisors of `φ(m)` that do not divide `m - 1`, and states the claim:

  For every `n ≥ 1` there is an arithmetic progression of odd numbers `m_k = a k + b` such that,
  whenever `m_k` is composite, at least `n` divisors of `φ(m_k)` do not divide `m_k - 1`.

The question asks whether there is a counterexample, i.e. an `n` for which no such progression
exists. `main` states that there is none: the claim holds for every `n ≥ 1`.

Conventions:
* An arithmetic progression is `k ↦ a * k + b` for `k : ℕ` with common difference `a ≥ 1`.
* "Composite" means `1 < m` and `m` is not prime.
* The divisors of `φ(m)` that do not divide `m - 1` are counted as the cardinality of
  `(Nat.totient m).divisors.filter (fun d => ¬ d ∣ m - 1)`.
-/

namespace OMA.S_mo_339618

/-- For every `n ≥ 1` there is an arithmetic progression `a * k + b` (`a ≥ 1`) of odd numbers
such that every composite term `m` has at least `n` divisors of `φ(m)` not dividing `m - 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ a b : ℕ, 1 ≤ a ∧ (∀ k : ℕ, Odd (a * k + b)) ∧
      ∀ k : ℕ, 1 < a * k + b → ¬ (a * k + b).Prime →
        n ≤ ((Nat.totient (a * k + b)).divisors.filter (fun d => ¬ d ∣ a * k + b - 1)).card := by
  sorry

end OMA.S_mo_339618
