import Mathlib

/-!
# OEIS A344018: cycles of each length in the binary de Bruijn graph

Source: https://oeis.org/A344018
Credit: Sudharsan Rajendiran

A344018 is the table `T(n,k)` (`n ≥ 1`, `1 ≤ k ≤ 2^n`): the number of cycles of length `k` which can
be produced by a general `n`-stage feedback shift register, i.e. the number of cycles of length `k`
in the directed binary de Bruijn graph of order `n`. The entry (Pontus von Brömssen, Jul 2021)
records three conjectures of Bryant and Christensen (1983):
1. `T(k-4,k) = A001037(k) - 4 A346018(k,3) - 2 gcd(k,2) + 10` for `k ≥ 8`;
2. `T(k-5,k) = A001037(k) - 8 A346018(k,4) - gcd(k,3) + 19` for `k ≥ 11`;
3. `T(k-6,k) = A001037(k) - 16 A346018(k,5) - 4 gcd(k,2) - 2 gcd(k,3) + 48` for `k ≥ 15`.
We state all three as a conjunction.

Conventions: a cycle of length `k` in the de Bruijn graph of order `n` (vertices the binary words of
length `n`, an arc from each word to each of its two shifts) is the same as a cyclic binary word of
length `k` whose `k` cyclic windows of length `n` are pairwise distinct; each such cycle is read from
exactly `k` starting points. So `T n k` is the number of words `w : Fin k → Bool` with injective
window map, divided by `k`. A001037(k) (binary Lyndon words) is given by its Möbius formula
`(1/k) Sum_{d | k} mu(d) 2^(k/d)`, and A346018(n,k) is the number of `m` in `1..n` with
`gcd(m, n) ≤ k`.
-/

namespace OMA.S_oeis_a344018

/-- The cyclic window of length `n` of the word `w` starting at position `i`. -/
def window (n k : ℕ) (w : Fin k → Bool) (i : Fin k) : Fin n → Bool :=
  fun j => w ⟨(i.val + j.val) % k, Nat.mod_lt _ i.pos⟩

/-- A344018: `T(n,k)`, the number of cycles of length `k` in the binary de Bruijn graph of
order `n`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {w : Fin k → Bool | Function.Injective (window n k w)} / k

/-- A001037(k): the number of binary Lyndon words of length `k`. -/
def L (k : ℕ) : ℤ :=
  (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) * 2 ^ (k / d)) / k

/-- A346018(n,k): the number of `m` with `1 ≤ m ≤ n` and `gcd(m, n) ≤ k`. -/
def A346018 (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun m => Nat.gcd m n ≤ k).card

theorem main :
    (∀ k : ℕ, 8 ≤ k →
      (T (k - 4) k : ℤ) = L k - 4 * A346018 k 3 - 2 * Nat.gcd k 2 + 10) ∧
    (∀ k : ℕ, 11 ≤ k →
      (T (k - 5) k : ℤ) = L k - 8 * A346018 k 4 - Nat.gcd k 3 + 19) ∧
    (∀ k : ℕ, 15 ≤ k →
      (T (k - 6) k : ℤ) = L k - 16 * A346018 k 5 - 4 * Nat.gcd k 2 - 2 * Nat.gcd k 3 + 48) := by
  sorry

end OMA.S_oeis_a344018
