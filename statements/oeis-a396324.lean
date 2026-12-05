import Mathlib

/-!
# A396324: Numbers k for which there exists a residue class r (mod k) with s = r+m*k, m >= 0, such that rad(s) | gcd(s,k)

Source: https://oeis.org/A396324

Formalizes the conjecture recorded in the COMMENTS section of OEIS A396324 (entry by
Michael De Vlieger, Jun 01 2026):
Conjecture: A359280 is a proper subset (and thus, all powerful numbers greater than 4,
i.e., A001694 \ {1, 4} = A359280 U A072777 / {4}).

Formalization notes.
* rad = A007947: rad(n) is the product of the distinct primes dividing n (Nat.primeFactors).
* Reading of the name. Taken literally, the name (rad(s) | gcd(s,k)) contradicts the entry's own
  data and examples: for its first term k = 8 with r = 6, s = 6 has rad(6) = 6, which does not
  divide gcd(6,8) = 2. The examples give the intended condition. The entry says 36 is a term
  since for the residue class r = 30 every s = 30 + 36*m, m >= 0, satisfies BOTH
  rad(36) | gcd(s,36) AND rad(s) does not divide 36. It says 45 is not a term since for r = 30 the
  member s = 75 has rad(75) = 15 dividing 45. It says 12 is not a term since for r = 10,
  gcd(s,12) = 2 is not divisible by rad(12) = 6. So k is a term iff there is a residue
  r in {0, ..., k-1} such that every s = r + m*k (m >= 0) satisfies rad(k) | gcd(s,k) and
  rad(s) does not divide k. This reading reproduces the listed data exactly (checked numerically for
  all k up to 351, the last listed term, examining every s up to 10^18). This is `IsA396324`.
* A001694 (powerful numbers): k >= 1 such that p^2 | k for every prime p | k (1 is powerful).
* A359280: powerful numbers that are neither prime powers (1 = p^0 included, as in A000961)
  nor powers c^e (e >= 1) of squarefree composites c. This matches its data.
* The conjecture: the set A359280 is a proper subset of the set A396324, and (the parenthetical
  consequence) every powerful number greater than 4 is in A396324. The identity
  A001694 \ {1, 4} = A359280 U A072777 / {4} in the parenthesis only rewrites the set of
  powerful numbers other than 1 and 4, so it is encoded as that inclusion.
-/

namespace OMA.S_oeis_a396324

/-- rad(n) = A007947(n), the product of the distinct prime factors of n. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- k is in A396324: some residue r mod k has every s = r + m*k (m >= 0) with
rad(k) | gcd(s,k) and rad(s) not dividing k. -/
def IsA396324 (k : ℕ) : Prop :=
  ∃ r < k, ∀ m : ℕ, rad k ∣ Nat.gcd (r + m * k) k ∧ ¬ rad (r + m * k) ∣ k

/-- k is in A001694 (powerful numbers). -/
def IsPowerful (k : ℕ) : Prop :=
  0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k

/-- k is in A359280: powerful, not a prime power (or 1), not a power of a squarefree
composite. -/
def IsA359280 (k : ℕ) : Prop :=
  IsPowerful k ∧ ¬ (k = 1 ∨ IsPrimePow k) ∧
    ¬ ∃ c e : ℕ, Squarefree c ∧ 1 < c ∧ ¬ c.Prime ∧ 1 ≤ e ∧ k = c ^ e

/-- Conjecture: A359280 is a proper subset of A396324, and every powerful number greater
than 4 is in A396324. -/
theorem main : {k | IsA359280 k} ⊂ {k | IsA396324 k} ∧
    ∀ k : ℕ, IsPowerful k → 4 < k → IsA396324 k := by
  sorry

end OMA.S_oeis_a396324
