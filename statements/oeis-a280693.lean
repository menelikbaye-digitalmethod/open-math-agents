import Mathlib

/-!
# OEIS A280693: Numbers n such that A003961(n) = A250469(n)

Source: https://oeis.org/A280693
Credit: Sudharsan Rajendiran

A280693 lists the numbers `n ≥ 1` with `A003961(n) = A250469(n)`, i.e. the positions of zeros in
A280692(n) = A003961(n) - A250469(n). The entry (Antti Karttunen) conjectures that these are also
the positions of ones in A280703(n) = A003961(n) / gcd(A003961(n), A250469(n)). We state that the
two sets of positions (over `n ≥ 1`) coincide.

Conventions:
* `nextPrime p = Nat.nth Nat.Prime (Nat.primeCounting p)` is the prime following a prime `p`.
* A003961 (prime shift) is `S n = Product_{p^e ∥ n} nextPrime(p)^e`, so `S 1 = 1`.
* A250469: `B 1 = 1`; for `n > 1`, with `p` the smallest prime factor of `n` (A055396 gives its
  index), let `i` = A078898(n) be the number of `k` in `2..n` whose smallest prime factor is `p`;
  then `B n` is the `i`-th (1-based) number `k ≥ 2` whose smallest prime factor is `nextPrime p`.
  `Nat.nth` is 0-based, hence the index `i - 1`.
-/

namespace OMA.S_oeis_a280693

/-- The prime following `p` (for prime `p`). -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.primeCounting p)

/-- A003961: completely multiplicative with `a(prime(k)) = prime(k+1)`. -/
noncomputable def S (n : ℕ) : ℕ := n.factorization.prod fun p e => nextPrime p ^ e

/-- A078898(n) for `n ≥ 2`: the number of `k` in `2..n` with the same smallest prime factor as `n`. -/
def idx (n : ℕ) : ℕ := ((Finset.Icc 2 n).filter (fun k => k.minFac = n.minFac)).card

/-- A250469: `B 1 = 1`, and for `n > 1` the `idx n`-th number `k ≥ 2` whose smallest prime factor
is the prime following the smallest prime factor of `n`. -/
noncomputable def B (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else Nat.nth (fun k => 2 ≤ k ∧ k.minFac = nextPrime n.minFac) (idx n - 1)

theorem main :
    {n : ℕ | 1 ≤ n ∧ S n = B n} = {n : ℕ | 1 ≤ n ∧ S n / Nat.gcd (S n) (B n) = 1} := by
  sorry

end OMA.S_oeis_a280693
