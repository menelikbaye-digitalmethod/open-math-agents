import FormalConjectures.OEIS.«115366»

/-!
# OEIS A115366: an integer Cauchy core for the existence of the limit

With `π'(x)` the number of primes below `x`, the target asks for a limit `L ∈ [1.77, 1.78]` of
`u(n) = a(n) / π'(10ⁿ)`. `H2` is the integer core: for every `k ≥ 1` there is `N` such that for
`m, n ≥ N`, `π'(10ⁿ) > 0`, `177 π'(10ⁿ) ≤ 100 a(n) ≤ 178 π'(10ⁿ)`, and the cross-multiplied
Cauchy bound `k |a(m) π'(10ⁿ) - a(n) π'(10ᵐ)| ≤ π'(10ᵐ) π'(10ⁿ)` holds. `H1` is the bridge:
`|u(m) - u(n)| ≤ 1/k` makes `u` Cauchy, completeness of `ℝ` gives `L`, and the eventual bounds
pass to the limit.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA115366_conjecture_R2

open Filter Topology

/-- Bridge: the integer Cauchy and window bounds give a limit in `[1.77, 1.78]`. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      0 < Nat.primeCounting' (10 ^ n) ∧
      177 * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n ∧
      100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n) ∧
      (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
        (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
        (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)) →
    ∃ L : ℝ,
      Tendsto (fun n : ℕ => (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) atTop
        (nhds L) ∧
      1.77 ≤ L ∧ L ≤ 1.78

/-- Integer core: positivity, the window `[1.77, 1.78]` and a cross-multiplied Cauchy bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    0 < Nat.primeCounting' (10 ^ n) ∧
    177 * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n ∧
    100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n) ∧
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → type_of% @OeisA115366.conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA115366_conjecture_R2
