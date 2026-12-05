import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Archimedean

/-!
# The repeating digits of A060011

Source: https://oeis.org/A060011
Credit: @SantaDemolisher

For the original sequence we use the computation in K. S. Brown's
https://www.mathpages.com/home/kmath404.htm, linked by the entry. Its k-th block
digit is the positive representative modulo 9 of the sum of the coefficients
of the binomial series for sqrt(1-z) through degree k. By the alternating
binomial partial-sum identity this is choose(2k,k)/4^k, and 4 has inverse 7
modulo 9. A zero residue is displayed as a run of nines.

For Bala's family the k-th Taylor term is shifted by kn decimal places.
The interior of this block is read between positions kn and (k+1)n. Requiring
every fixed interior fraction of this interval to stabilize ignores the
intervening irregular digits, while a single accidental matching digit does
not qualify. Decimal places are numbered from one after the point.
-/

namespace OMA.S_oeis_a060011

def digitalRoot (a : ℕ) : ℕ := if a = 0 then 0 else (a - 1) % 9 + 1

def blockDigit (k : ℕ) : ℕ := digitalRoot ((2 * k).choose k * 7 ^ k)

noncomputable def bala (n : ℕ) : ℝ :=
  Real.sqrt (1 - 1 / (10 : ℝ) ^ n) / 9

noncomputable def decimalDigit (x : ℝ) (j : ℕ) : ℕ := ⌊10 ^ j * x⌋₊ % 10

def repeatsInBlock (k d : ℕ) : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ,
    n ≤ q * r → q * r + n ≤ q * n → decimalDigit (bala n) (k * n + r) = d

theorem main : ∀ k : ℕ, repeatsInBlock k (blockDigit k) ∧
    blockDigit k = digitalRoot (catalan (3 * k)) := by
  sorry

end OMA.S_oeis_a060011
