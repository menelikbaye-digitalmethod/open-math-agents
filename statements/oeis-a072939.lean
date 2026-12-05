import Mathlib

/-!
# A072939: values of n for which a parity-driven sequence c tends to infinity

Source: https://oeis.org/A072939

%N: Define a sequence c depending on n as follows: c(1)=1 and c(2)=n; c(k+2) = (c(k+1) + c(k))/2
if c(k+1) and c(k) have the same parity; otherwise c(k+2) = abs(c(k+1) - 2*c(k)); sequence gives
values of n such that lim_{k->oo} c(k) = infinity.

Conjectures in the entry:

* Conjecture: a(n) = A036554(n)+1. - Vladeta Jovovic, Apr 01 2003
* Conjecture: this sequence gives the positions of 0's in the limiting 0-word of the morphism
  0->11, 1->10, A285384. - Clark Kimberling, Apr 26 2017
* Conjecture: This also gives the positions of the 1's in A328979. - N. J. A. Sloane, Nov 05 2019
* Conjecture: lim_{n->oo} a(n)/n = 3.

They are combined as a conjunction.

## Formalization notes

* `c n k` is the OEIS `c(k+1)` (0-indexed): `c n 0 = 1`, `c n 1 = n`, and the rule above, with
  `abs` computed in the integers. The limit condition is `Tendsto (c n) atTop atTop`.
* The sequence lists the positive integers `n` with that property, in increasing order, offset 1:
  `a k = Nat.nth inA (k - 1)`. The value `n = 0` is excluded (the entry ranges over positive `n`;
  its data starts `3, 7, 9, …`).
* A036554 (offset 1): numbers whose binary representation ends in an odd number of zeros, that
  is, positive `m` with `padicValNat 2 m` odd; `A036554 k = Nat.nth _ (k - 1)`.
* The second conjecture names A285384, whose name is `Limiting 1-word of the morphism
  0 -> 11, 1 -> 01` (data `1,1,0,1,1,1,0,1,0,1,0,1,1,1,0,…`); we use that sequence as OEIS
  defines it. The comment writes the morphism as `0->11, 1->10`; we read this as a slip, since
  the comment identifies the word as A285384 and the fixed point of `0->11, 1->10` has its 0's
  at `2, 6, 8, …` instead of `3, 7, 9, …`. For `0 -> 11, 1 -> 01` the limiting 0-word and the
  limiting 1-word coincide, because `σ^(2k+1)(0) = σ^(2k)(1) σ^(2k)(1)`. With `σ 0 = 11`,
  `σ 1 = 01`, the words `σ^(2k)(1)` begin with `1` and each is a prefix of the next
  (`σ²(1) = 1101`); the limiting word is their limit. Its `p`-th letter (1-indexed) is read off `σ^(2p)(1)`, which has length `4^p ≥ p`.
* A328979 (offset 1) is the trajectory of `0` under `0 -> 0010, 1 -> 1010`: the words
  `τ^k(0)` are prefixes of one another, and the `p`-th letter is read off `τ^p(0)`, of length `4^p`.
* Positions of 0's / positions of the 1's are listed increasingly, offset 1, so the claims are
  `a k = Nat.nth (positions) (k - 1)` for every `k ≥ 1`.
* The limit is taken over the reals.
-/

namespace OMA.S_oeis_a072939

/-- `c n k` is `c(k+1)` of the entry for the starting value `n`. -/
def c (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n
  | k + 2 =>
    if c n k % 2 = c n (k + 1) % 2 then (c n (k + 1) + c n k) / 2
    else Int.natAbs ((c n (k + 1) : ℤ) - 2 * (c n k : ℤ))

/-- The defining property of the terms: `n` positive and `c(k) → ∞`. -/
def inA (n : ℕ) : Prop := 1 ≤ n ∧ Filter.Tendsto (c n) Filter.atTop Filter.atTop

/-- A072939 (offset 1). -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth inA (k - 1)

/-- A036554 (offset 1): numbers whose binary representation ends in an odd number of zeros. -/
noncomputable def A036554 (k : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ Odd (padicValNat 2 m)) (k - 1)

/-- The morphism `0 -> 11, 1 -> 01`. -/
def sigma (x : ℕ) : List ℕ := if x = 0 then [1, 1] else [0, 1]

/-- `σ^k(1)`. -/
def sigmaWord : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => (sigmaWord k).flatMap sigma

/-- A285384 (offset 1): the limiting 1-word of `0 -> 11, 1 -> 01`. -/
def A285384 (p : ℕ) : ℕ := (sigmaWord (2 * p)).getD (p - 1) 0

/-- The morphism `0 -> 0010, 1 -> 1010`. -/
def tau (x : ℕ) : List ℕ := if x = 0 then [0, 0, 1, 0] else [1, 0, 1, 0]

/-- `τ^k(0)`. -/
def tauWord : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (tauWord k).flatMap tau

/-- A328979 (offset 1): the trajectory of `0` under `0 -> 0010, 1 -> 1010`. -/
def A328979 (p : ℕ) : ℕ := (tauWord p).getD (p - 1) 0

theorem main :
    (∀ k : ℕ, 1 ≤ k → a k = A036554 k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → a k = Nat.nth (fun p => 1 ≤ p ∧ A285384 p = 0) (k - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → a k = Nat.nth (fun p => 1 ≤ p ∧ A328979 p = 1) (k - 1)) ∧
    Filter.Tendsto (fun k : ℕ => (a k : ℝ) / k) Filter.atTop (nhds 3) := by
  sorry

end OMA.S_oeis_a072939
