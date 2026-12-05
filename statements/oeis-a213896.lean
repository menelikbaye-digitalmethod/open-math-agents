import Mathlib

/-!
# OEIS A213896: fixed points of the minimal number of 7's in n*[n,7,...,7,n] = [x,...,x]

Source: https://oeis.org/A213896
Credit: Sudharsan Rajendiran

For `n ≥ 2`, let `h(n)` be the least number `m ≥ 1` of 7's such that the simple continued
fraction of `n * [n, 7, ..., 7, n]` (with `m` copies of 7) has equal first and last entries.
A213896 lists the fixed points of `h`, i.e. the `n ≥ 2` with `h(n) = n`.

The entry conjectures that these are prime numbers analogous to
A000057, with the Fibonacci recurrence replaced by `f(n) = 7 f(n-1) + f(n-2)` (A054413, A015453): a prime is
in the sequence if and only if it divides some term of every sequence satisfying
`f(n) = 7 f(n-1) + f(n-2)` with arbitrary positive integer initial values `f(1)`, `f(2)`.

Conventions: `cfVal` evaluates a finite simple continued fraction; `cfList` computes the
canonical expansion of a rational by the floor algorithm (last entry `> 1` unless there is a single
entry), with fuel `q.den + 1`, which exceeds the number of steps of the Euclidean algorithm.
`h` is an `sInf` (0 if no `m` works). The recurrence sequences are indexed from 0 here:
`F f1 f2 0 = f1`, `F f1 f2 1 = f2`. The conjecture is stated for primes `p` as
`h p = p ↔ ∀ f1 f2 ≥ 1, ∃ n, p ∣ F f1 f2 n` (for `p ≥ 2`, `h p = p` is membership).
-/

namespace OMA.S_oeis_a213896

/-- Value of the finite simple continued fraction `[x0, x1, ..., xk]`. -/
noncomputable def cfVal : List ℕ → ℚ
  | [] => 0
  | [x] => x
  | x :: y :: l => x + 1 / cfVal (y :: l)

/-- Canonical simple continued fraction expansion of `q` by the floor algorithm, with fuel. -/
noncomputable def cfList : ℕ → ℚ → List ℤ
  | 0, _ => []
  | f + 1, q => if q = ⌊q⌋ then [⌊q⌋] else ⌊q⌋ :: cfList f (1 / (q - ⌊q⌋))

/-- The expansion of `n * [n, 7, ..., 7, n]` with `m` copies of 7. -/
noncomputable def prodCF (n m : ℕ) : List ℤ :=
  let q : ℚ := n * cfVal (n :: List.replicate m 7 ++ [n])
  cfList (q.den + 1) q

/-- `h(n)`: the least `m ≥ 1` such that the expansion has equal first and last entries. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ (prodCF n m).headD 0 = (prodCF n m).getLastD 0}

/-- The fixed points of `h` (terms of A213896). -/
def IsTerm (n : ℕ) : Prop := 2 ≤ n ∧ h n = n

/-- A213896(k), offset 1. -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth IsTerm (k - 1)

/-- The sequence `f(0) = f1`, `f(1) = f2`, `f(n+2) = 7 f(n+1) + f(n)`. -/
def F (f1 f2 : ℕ) : ℕ → ℕ
  | 0 => f1
  | 1 => f2
  | n + 2 => 7 * F f1 f2 (n + 1) + F f1 f2 n

theorem main :
    ∀ p : ℕ, p.Prime →
      (IsTerm p ↔ ∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) := by
  sorry

end OMA.S_oeis_a213896
