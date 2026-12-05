import Mathlib

/-!
# Permutation a_0..a_2N of {-N..N} with sqrt(a_i^2 - 4 a_{i-1} a_{i+1}) an integer

Source: https://mathoverflow.net/questions/514678
Credit: @JeremyDevs

Question (MathOverflow 514678, 2026). Does a permutation `a_0, …, a_{2N}` of `{-N, …, N}` with
`√(a_i^2 - 4 a_{i-1} a_{i+1}) ∈ ℤ` for all `0 < i < 2N` exist for all `N`? (Equivalently, as
posed originally: is there a rearrangement of `-N, …, N` such that every quadratic
`a_{i-2} x^2 + a_{i-1} x + a_i` formed by three consecutive terms has a rational root. Such
rearrangements were found by computer for all `N ≤ 35`.)

`main` states that such a permutation exists for every `N`.

Conventions:
* The permutation is a function `a : ℕ → ℤ` that is a bijection from `{0, …, 2N}` onto
  `{-N, …, N}` (`Set.BijOn`).
* `√(a_i^2 - 4 a_{i-1} a_{i+1}) ∈ ℤ` is rendered as `IsSquare` of the integer discriminant.
-/

namespace OMA.S_mo_514678

/-- For every `N` there is a permutation `a_0, …, a_{2N}` of `{-N, …, N}` such that
`a_i^2 - 4 a_{i-1} a_{i+1}` is a perfect square for all `0 < i < 2N`. -/
theorem main : ∀ N : ℕ, ∃ a : ℕ → ℤ,
    Set.BijOn a (Set.Icc 0 (2 * N)) (Set.Icc (-(N : ℤ)) (N : ℤ)) ∧
    ∀ i : ℕ, 0 < i → i < 2 * N → IsSquare (a i ^ 2 - 4 * a (i - 1) * a (i + 1)) := by
  sorry

end OMA.S_mo_514678
