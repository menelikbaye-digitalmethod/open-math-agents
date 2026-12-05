import OMAStatements.S_oeis_a242170

-- Reduction oeis-a242170.R1 of A242170: Least prime divisor of T(n) which does not divide any T(k) with k < n, or 1 if such a primitive prime divisor of T(n) does not exi
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a242170: `n ≤ 100`, and the open rest

The target says every central trinomial coefficient `T n` with `n > 1` has a primitive prime divisor: a prime
dividing `T n` but no `T k` with `0 < k < n`. This splits it at `n = 100`.

* `H1` (finite, provable): `n ≤ 100`. For each `n` a witness prime is checked to divide `T n` and none of the earlier
  `T k` by kernel evaluation of the definition; the witnesses (up to `39` digits) are certified prime by Lucas
  certificates.
* `H2` (open): `n > 100`. A Zsigmondy-type theorem for `T n` would be new: unlike `C(2n, n)`, where Bertrand gives a
  primitive prime, `T n` has no product formula tying its prime factors to an interval.

`main` combines them.
-/

namespace OMA.R_oeis_a242170_R1

open OMA.S_oeis_a242170

/-- The coefficients with `n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100 →
    ∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k

/-- The coefficients with `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242170.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a242170_R1
