import Mathlib

/-!
# OEIS A340365: A005940(n) / gcd(A005940(n), A324106(n))

Source: https://oeis.org/A340365
Credit: Sudharsan Rajendiran

A340365(n) = A005940(n) / gcd(A005940(n), A324106(n)), where A324106 is multiplicative with
`A324106(p^e) = A005940(p^e)`. The entry (Antti Karttunen) conjectures that A070776 gives the
positions of all ones after the initial one, i.e. `{n ≥ 2 | A340365(n) = 1}` is exactly A070776.
(The further consequence stated after `If that holds` is not included.)

Conventions:
* A005940 (Doudna sequence) `D n`: write `m = n - 1` in binary; each `1` bit of `m` at position `i`
  (counting from the least significant bit, position 0) contributes a factor `prime(z+1)`, where
  `z` is the number of `0` bits of `m` below position `i` (the zeros that follow that `1` when
  reading left to right). With `Nat.nth Nat.Prime` 0-based this factor is `Nat.nth Nat.Prime z`.
  This reproduces the listed data of A005940 (1, 2, 3, 4, 5, 6, 9, 8, 7, 10, 15, ...).
* A324106 `T n = Product_{p^e ∥ n} D (p^e)` (multiplicative, `T 1 = 1`).
* A070776: numbers `k` such that the number of terms (nonzero coefficients) of the `k`-th
  cyclotomic polynomial equals the largest prime factor A006530(k) (with A006530(1) = 1; `k = 1`
  is not a term since the first cyclotomic polynomial has 2 terms).
-/

namespace OMA.S_oeis_a340365

/-- Number of `0` bits of `m` strictly below bit position `i`. -/
def zerosBelow (m i : ℕ) : ℕ := ((Finset.range i).filter (fun j => m.testBit j = false)).card

/-- A005940, the Doudna sequence (offset 1). -/
noncomputable def D (n : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range (Nat.size (n - 1))).filter (fun i => (n - 1).testBit i = true),
    Nat.nth Nat.Prime (zerosBelow (n - 1) i)

/-- A324106: multiplicative with `T (p^e) = D (p^e)`. -/
noncomputable def T (n : ℕ) : ℕ := n.factorization.prod fun p e => D (p ^ e)

/-- A006530: largest prime factor, with value `1` at `1`. -/
def gpf (k : ℕ) : ℕ := if k = 1 then 1 else k.primeFactors.sup id

/-- Membership in A070776. -/
def InA070776 (k : ℕ) : Prop :=
  1 ≤ k ∧ (Polynomial.cyclotomic k ℤ).support.card = gpf k

theorem main :
    {n : ℕ | 2 ≤ n ∧ D n / Nat.gcd (D n) (T n) = 1} = {k : ℕ | InA070776 k} := by
  sorry

end OMA.S_oeis_a340365
