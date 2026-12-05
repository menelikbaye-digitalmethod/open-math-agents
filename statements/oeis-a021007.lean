import Mathlib

/-!
# A021007: a subsequence of the upper members of twin-prime pairs

Source: https://oeis.org/A021007
Credit: @prbuckley

Let q_k = p(p+2) be the product of the k-th twin-prime pair (p, p+2), with
pairs listed in increasing order and indexed from 1. This sequence consists of
those upper members p+2 for which (q_k)^2 > q_{k-i} * q_{k+i} for every
1 ≤ i ≤ k-1 (so the first pair contributes 5 unconditionally).

A comment of Robert Israel (2 Apr 2014) notes that even if there are infinitely
many twin primes, it is not clear that this sequence is infinite, and that the
Hardy–Littlewood prime-pair conjecture implies there are infinitely many twin
primes whose upper member is not in the sequence. Here the Hardy–Littlewood
hypothesis is the usual twin-prime asymptotic (the case m = 1 of the even-gap
family): the number of p ≤ n with p and p+2 both prime is ~ 2 C₂ Li₂(n).
-/

namespace OMA.S_oeis_a021007

open Filter MeasureTheory
open scoped Topology

/-- The 0-based index of a twin prime pair among all such pairs. -/
def twinIndex (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun q => q.Prime ∧ (q + 2).Prime)).card

/-- `r` is a term of A021007: it is the upper member of a twin-prime pair
whose product is strictly larger than the geometric mean of the products of
the pairs equally far before and after it, for every admissible distance. -/
def IsA021007 (r : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ p + 2 = r ∧
    ∀ i : ℕ, 0 < i → i ≤ twinIndex p →
      ∃ pL pR : ℕ,
        pL.Prime ∧ (pL + 2).Prime ∧ twinIndex pL = twinIndex p - i ∧
        pR.Prime ∧ (pR + 2).Prime ∧ twinIndex pR = twinIndex p + i ∧
        (p * (p + 2)) ^ 2 > pL * (pL + 2) * (pR * (pR + 2))

/-- Twin prime constant C₂. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)

def twinPairCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (p + 2).Prime).card

noncomputable def liTwo (n : ℕ) : ℝ :=
  ∫ x in (2 : ℝ)..max 2 (n : ℝ), 1 / Real.log x ^ 2

/-- The Hardy–Littlewood twin-prime asymptotic. -/
def HardyLittlewoodTwin : Prop :=
  Asymptotics.IsEquivalent atTop (fun n : ℕ => (twinPairCount n : ℝ))
    (fun n : ℕ => (2 * twinPrimeConstant) * liTwo n)

theorem main :
    HardyLittlewoodTwin →
      {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ ¬ IsA021007 (p + 2)}.Infinite := by
  sorry

end OMA.S_oeis_a021007
