import Mathlib

/-!
# OEIS A337066: first position of n in the Enots Wolley sequence A336957

Source: https://oeis.org/A337066
Credit: Sudharsan Rajendiran

A337066(n) is the smallest `k` such that A336957(k) = n, or -1 if `n` does not appear in A336957.
A336957 (the Enots Wolley sequence, offset 1) is the lexicographically earliest infinite sequence
of distinct positive integers such that, for `n > 2`, `a(n)` has a common factor with `a(n-1)` but
not with `a(n-2)`. The entry records the strong conjecture (N. J. A. Sloane et al.) that a number
`n ≥ 3` appears in A336957 (equivalently A337066(n) ≠ -1) if and only if `n` is divisible by at least
two different primes. We state exactly this.

Conventions: sequences are `f : ℕ → ℕ` read at indices `1, 2, ...` (the value at `0` is ignored).
Lexicographically earliest infinite sequence is encoded literally: each term is the least value
that keeps the prefix extendable to some valid infinite sequence. Having a common factor is
`1 < Nat.gcd`, having none is `Nat.gcd = 1`.
-/

namespace OMA.S_oeis_a337066

/-- `f 1, f 2, ...` are distinct positive integers and, for `n > 2`, `f n` shares a factor with
`f (n-1)` but not with `f (n-2)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧
    ∀ n, 2 < n → 1 < Nat.gcd (f n) (f (n - 1)) ∧ Nat.gcd (f n) (f (n - 2)) = 1

/-- The list `l` (read as `a(1), a(2), ...`) is the beginning of some valid infinite sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f (i + 1) = l.getD i 0

/-- `terms k` = `[a(1), ..., a(k)]`: each term is the least value keeping the prefix extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A336957(n) for `n ≥ 1` (`A336957 0` is a placeholder outside the offset). -/
noncomputable def A336957 (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: for `n ≥ 3`, `n` occurs in A336957 iff `n` has at least two distinct prime
factors. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → ((∃ k, 1 ≤ k ∧ A336957 k = n) ↔ 2 ≤ n.primeFactors.card) := by
  sorry

end OMA.S_oeis_a337066
