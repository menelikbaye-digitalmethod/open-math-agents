import Mathlib

/-!
# OEIS A253573: the Yellowstone rule applied to smooth numbers

Source: https://oeis.org/A253573
Credit: Sudharsan Rajendiran

Let `B(n)` (row `n` of A253572) be the numbers divisible by no prime exceeding `prime(n)`. Row
`A(n)` of A253573 (`n ≥ 2`) applies the rule of the Yellowstone permutation A098550 inside `B(n)`:
it starts `1, 2, 3`, and each next entry is the least `m ∈ B(n)` not already in the row with
`gcd(previous entry, m) = 1` and `gcd(entry before that, m) > 1`.

The entry (N. J. A. Sloane, Jan 2015 and later) conjectures:
1. Successive rows tend to A098550.
2. The main diagonal is A098550.
3. For each `n`, the primes `prime(1), ..., prime(n)` in row `n` appear in their natural order.
4. `a(n, A251239(j)) = prime(j)` for `j = 1, ..., n`, where A251239(j) is the index of
   `prime(j)` in A098550.

Conventions: the first displayed row of the array (the data) is `A(2)`. We index rows by
`r = n - 1 ≥ 1`, so row `r` uses the primes `≤ Nat.nth Nat.Prime r = prime(r+1)`, and columns by
`k ≥ 1`; with this indexing the data, read by upward antidiagonals, is `A r k` and the main
diagonal of the displayed array is `A r r`. `Y` is A098550 (offset 1), built by the same rule with
no restriction. Conjecture 1 is stated as eventual agreement in every column; conjecture 3 as
both primes occurring, the smaller one first; conjecture 4 as: whenever `Y k = prime(j)` with
`j ≤ n`, also `A r k = prime(j)`.
-/

namespace OMA.S_oeis_a253573

/-- Next entry of a Yellowstone-type row restricted to numbers satisfying `ok`, given the
row so far `L` (in index order). -/
noncomputable def next (ok : ℕ → Prop) (L : List ℕ) : ℕ :=
  sInf {m : ℕ | ok m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
    1 < Nat.gcd (L.dropLast.getLastD 0) m}

/-- The first `k + 3` entries of the row restricted to `ok`. -/
noncomputable def rowList (ok : ℕ → Prop) : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => rowList ok k ++ [next ok (rowList ok k)]

/-- The `k`-th entry (offset 1) of the row restricted to `ok`. -/
noncomputable def row (ok : ℕ → Prop) (k : ℕ) : ℕ := (rowList ok k).getD (k - 1) 0

/-- Smoothness for row `r`: `m ≥ 1` has no prime factor exceeding `prime(r+1)`. -/
def Smooth (r m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ Nat.nth Nat.Prime r

/-- The Yellowstone permutation A098550, offset 1. -/
noncomputable def Y (k : ℕ) : ℕ := row (fun m => 0 < m) k

/-- Entry `k` (`k ≥ 1`) of row `r` (`r ≥ 1`, i.e. OEIS row `n = r + 1`) of A253573. -/
noncomputable def A (r k : ℕ) : ℕ := row (Smooth r) k

theorem main :
    (∀ k : ℕ, 1 ≤ k → ∃ R : ℕ, ∀ r ≥ R, A r k = Y k) ∧
    (∀ r : ℕ, 1 ≤ r → A r r = Y r) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ i j : ℕ, i < j → j ≤ r →
      ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ A r k = Nat.nth Nat.Prime i ∧ A r l = Nat.nth Nat.Prime j) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ j : ℕ, j ≤ r → ∀ k : ℕ, 1 ≤ k →
      Y k = Nat.nth Nat.Prime j → A r k = Nat.nth Nat.Prime j) := by
  sorry

end OMA.S_oeis_a253573
