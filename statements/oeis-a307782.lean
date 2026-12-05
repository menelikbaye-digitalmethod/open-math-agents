import Mathlib

/-!
# OEIS A307782: even k whose least Goldbach prime p satisfies k < p^3

Source: https://oeis.org/A307782
Credit: Sudharsan Rajendiran

A307782 lists the even integers `k` such that there exists a prime `p` with
`p = min {q : q prime and k - q prime}` and `k < p^3` (the `(3, 1, 0)` extraordinary Goldbach
numbers): `4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 36, 38, 42, ...`. The entry states
that a(104809) is very probably the last term (there are no more terms below `4 * 10^18`).

Formalization conventions.
* `k` ranges over the natural numbers; for `k - q` to be prime we need `q < k`, so truncated
  subtraction is harmless. The least such prime `q` is expressed with `IsLeast`; if `k` has no
  Goldbach partition, `k` is not a term. We checked that this reproduces all 84 listed terms.
* The remark is stated as: the set of terms is finite and has exactly `104809` elements, i.e.
  the sequence ends with a(104809) (the count `104809` is the one given in the entry; it agrees with the
  `104820` terms conjectured for A093161, which contains this sequence, minus the 11 terms of
  A093161 listed in the entry as not in this sequence).
-/

namespace OMA.S_oeis_a307782

/-- `k` is a term: `k` is even and its least prime `q` with `k - q` prime satisfies `k < q^3`. -/
def IsTerm (k : ℕ) : Prop :=
  Even k ∧ ∃ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ (k - q).Prime} p ∧ k < p ^ 3

theorem main : {k : ℕ | IsTerm k}.Finite ∧ {k : ℕ | IsTerm k}.ncard = 104809 := by
  sorry

end OMA.S_oeis_a307782
