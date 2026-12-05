import Mathlib

/-!
# OEIS A335431: the fixed points of A332214 are exactly the Mersenne primes times powers of 2

Source: https://oeis.org/A335431
Credit: Sudharsan Rajendiran

A335431 lists the numbers `q * 2^k` with `q` a Mersenne prime (A000668) and `k ≥ 0`. Antti Karttunen
(Jun 2020) conjectures that this sequence gives all fixed points of the map `n ↦ A332214(n)` (and of
its inverse A332215, which has the same fixed points). The entry notes that every term is a fixed
point; the conjecture is that there are no others. We state the full characterisation
`A332214(n) = n ↔ n ∈ A335431` for all `n ≥ 0`.

Definitions, following the OEIS entries:
* A003961 (prime shift): fully multiplicative, replacing each prime `p` by the next prime. Here the
  next prime after `p` is `Nat.nth Nat.Prime (Nat.primeCounting p)` (`Nat.nth` is 0-indexed).
* A163511 (offset 0): `a(0) = 1`, `a(1) = 2`, `a(2n) = 2 a(n)`, `a(2n+1) = A003961(a(n))`.
* A332211 (offset 1): the lexicographically earliest permutation of the primes with
  `a(n) = 2^n - 1` whenever `2^n - 1` is prime. Equivalently (checked against the data), for the other
  indices `n` it lists the primes that are not Mersenne primes in increasing order: `a(n)` is the
  `c`-th such prime (0-indexed), where `c` is the number of `j` in `1..n-1` with `2^j - 1` not prime.
* A332212: fully multiplicative with `a(p) = A332211(π(p))`, `π` = `Nat.primeCounting`.
* A332214 (offset 0): `a(n) = A332212(A163511(n))`.
-/

namespace OMA.S_oeis_a335431

/-- A003961: the prime shift, replacing each prime factor `p` by the next prime. -/
noncomputable def A003961 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.primeCounting p) ^ e

/-- A163511: `a(0) = 1`, `a(1) = 2`, `a(2n) = 2 a(n)`, `a(2n+1) = A003961(a(n))`. -/
noncomputable def A163511 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    if (n + 2) % 2 = 0 then 2 * A163511 ((n + 2) / 2) else A003961 (A163511 ((n + 2) / 2))
decreasing_by all_goals omega

/-- `q` is a Mersenne prime (A000668). -/
def IsMersennePrime (q : ℕ) : Prop := q.Prime ∧ ∃ m : ℕ, q = 2 ^ m - 1

/-- The `c`-th (0-indexed) prime that is not a Mersenne prime. -/
noncomputable def nonMersennePrime (c : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ ¬ IsMersennePrime p) c

/-- A332211(n) (n ≥ 1): `2^n - 1` if that is prime, else the next unused non-Mersenne prime. -/
noncomputable def A332211 (n : ℕ) : ℕ :=
  if (2 ^ n - 1).Prime then 2 ^ n - 1
  else nonMersennePrime ((Finset.Icc 1 (n - 1)).filter (fun j => ¬ (2 ^ j - 1).Prime)).card

/-- A332212: fully multiplicative with `p ↦ A332211(π(p))`. -/
noncomputable def A332212 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => A332211 (Nat.primeCounting p) ^ e

/-- A332214(n) = A332212(A163511(n)). -/
noncomputable def A332214 (n : ℕ) : ℕ := A332212 (A163511 n)

theorem main :
    ∀ n : ℕ, A332214 n = n ↔ ∃ q k : ℕ, IsMersennePrime q ∧ n = q * 2 ^ k := by
  sorry

end OMA.S_oeis_a335431
