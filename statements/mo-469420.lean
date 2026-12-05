import Mathlib
/-! # Effective Erdős–Kac theorem: exact prime-product recursion
https://mathoverflow.net/questions/469420 -/
namespace OMA.S_mo_469420

def primeInterval (a b : ℕ) := ((Finset.Icc a b).filter Nat.Prime).card

def products : ℕ → ℕ → ℕ → ℕ
  | 0, a, N => primeInterval a N
  | j+1, a, N => ∑ p ∈ (Finset.Icc a N.sqrt).filter Nat.Prime, products j p (N / p)

theorem main : ∀ N k : ℕ, 0 < N → 0 < k →
    (((Finset.Icc 1 N).filter (fun n => k < n.primeFactorsList.length)).card : ℚ) / N =
    ((N - (1 + ∑ j ∈ Finset.range k, products j 2 N) : ℕ) : ℚ) / N := by sorry
end OMA.S_mo_469420
