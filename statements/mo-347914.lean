import Mathlib

/-!
# prime dividing no term in a sequence

Source: https://mathoverflow.net/questions/347914
Credit: @JeremyDevs

Question (MathOverflow 347914, 2019). Let `q_1, ..., q_m` be distinct elements of
`ℕ \ {0, 1}`. Do there exist nonzero integers `A_1, ..., A_m` such that infinitely many primes
divide no element of the sequence `(A_1 q_1^n + ⋯ + A_m q_m^n)_{n ∈ ℕ}`?

`main` states the affirmative answer (the answer at the source proves the case `m = 2`).

Conventions:
* `m ≥ 1` (for `m = 0` the sequence is identically `0`), `q : Fin m → ℕ` injective with
  `2 ≤ q i`, and `A : Fin m → ℤ` with all `A i ≠ 0`.
-/

namespace OMA.S_mo_347914

/-- For distinct integers `q_1, ..., q_m ≥ 2` there are nonzero integers `A_i` such that
infinitely many primes divide no term `A_1 q_1^n + ⋯ + A_m q_m^n`. -/
theorem main : ∀ (m : ℕ) (hm : 0 < m) (q : Fin m → ℕ), Function.Injective q → (∀ i, 2 ≤ q i) →
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite := by
  sorry

end OMA.S_mo_347914
