import Mathlib

/-!
# A087716: base-2 pseudoprimes of the form j*p(i)# ± p(k)

Source: https://oeis.org/A087716

Credit: @max-otc

Claim (conjecture): the sequence has only 5 terms, namely 341, 1387, 2047, 4681, 13747.
Conventions: p(i) is the i-th prime with p(1)=2, written here as `Nat.nth Nat.Prime (i-1)`; the code uses a zero-based index i, which is OEIS i ≥ 1.
The primorial p(i)# is Mathlib's `primorial` of p(i). A base-2 pseudoprime is a composite n > 1 with 2^(n-1) ≡ 1 mod n.
Not stated here: the remark that the conjecture was checked for all i ≤ 150.
-/

namespace OMA.S_oeis_a087716

/-- Base-2 Fermat pseudoprime: composite, n > 1, and 2^(n-1) ≡ 1 mod n. -/
def IsPsp2 (n : ℕ) : Prop :=
  1 < n ∧ ¬ Nat.Prime n ∧ 2 ^ (n - 1) ≡ 1 [MOD n]

/-- n is a term of A087716: a base-2 pseudoprime equal to j*p(i)# + p(k) or j*p(i)# - p(k),
with p(i) < p(k) < p(i+1)^2 and 0 < j < p(i+1). Here i is zero-based. -/
def IsTerm (n : ℕ) : Prop :=
  IsPsp2 n ∧ ∃ i j q : ℕ,
    Nat.Prime q ∧
    Nat.nth Nat.Prime i < q ∧
    q < (Nat.nth Nat.Prime (i + 1)) ^ 2 ∧
    0 < j ∧ j < Nat.nth Nat.Prime (i + 1) ∧
    ((n : ℤ) = (j : ℤ) * (primorial (Nat.nth Nat.Prime i) : ℤ) + (q : ℤ) ∨
     (n : ℤ) = (j : ℤ) * (primorial (Nat.nth Nat.Prime i) : ℤ) - (q : ℤ))

theorem main : {n : ℕ | IsTerm n} = ({341, 1387, 2047, 4681, 13747} : Set ℕ) := by
  sorry

end OMA.S_oeis_a087716
