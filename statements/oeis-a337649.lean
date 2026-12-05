import Mathlib

/-!
# OEIS A337649: primes p whose first multiple among A336957(i), i ≥ 3, is 3p

Source: https://oeis.org/A337649
Credit: Sudharsan Rajendiran

A336957 (the Enots Wolley sequence) is the lexicographically earliest infinite sequence of distinct
positive numbers with `a(1) = 1`, `a(2) = 2` such that, for `n > 2`, `a(n)` has a common factor
with `a(n-1)` but not with `a(n-2)`. A337649 lists the primes `p` such that the first term in
`{A336957(i) : i ≥ 3}` that is divisible by `p` is `3p`. It is conjectured that there are no other
terms besides the 34 terms 2, 5, 11, ..., 233, 367 shown in the entry. We state that the set of
such primes is exactly this finite set.

Conventions: we use the greedy description of A336957 from Theorem 1 of the A336957 entry
(Blomberg, Shannon, Sloane): for `n > 2`, `a(n)` is the smallest unused `m` that shares a prime
with `a(n-1)`, shares no prime with `a(n-2)`, and has a prime factor that `a(n-1)` lacks; this
reproduces the listed data. `pre n` is `[a(1), ..., a(n+2)]` and `a 0 = 0` is a junk value.
`p` has the property when some `a(i) = 3p` with `i ≥ 3` and no `a(j)` with `3 ≤ j < i` is
divisible by `p`.
-/

namespace OMA.S_oeis_a337649

/-- The next term of A336957 after the list `L` (of length at least 2). -/
noncomputable def next (L : List ℕ) : ℕ :=
  let x := L.getLastD 0
  let y := L.getD (L.length - 2) 0
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m x ∧ Nat.Coprime m y ∧
    ¬ m.primeFactors ⊆ x.primeFactors}

/-- `pre n = [a(1), ..., a(n+2)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => pre n ++ [next (pre n)]

/-- A336957(n) for `n ≥ 1` (junk value `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (pre n).getD (n - 1) 0

/-- The first term among `a(i)`, `i ≥ 3`, divisible by `p` is `3p`. -/
def FirstIsThreeP (p : ℕ) : Prop :=
  ∃ i : ℕ, 3 ≤ i ∧ a i = 3 * p ∧ ∀ j : ℕ, 3 ≤ j → j < i → ¬ p ∣ a j

theorem main :
    {p : ℕ | p.Prime ∧ FirstIsThreeP p} =
      ({2, 5, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 79, 97, 101, 103, 107,
        109, 113, 139, 167, 173, 179, 181, 191, 197, 199, 211, 233, 367} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a337649
