import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Superprimorial divisors in the Bell–Aitken triangle
Source: https://oeis.org/A095149 (Gus Wiseman, August 2020)
Credit: @NOELOO6

Index rows and columns from zero. The initial column is the Bell sequence.
The remaining entries form Aitken’s triangle A011971, written using its
binomial sum of Bell numbers as in the Deutsch formula in A095149.
-/
namespace OMA.S_oeis_a095149
open Finset
noncomputable section

def superprimorial (n : ℕ) := ∏ i : Fin n, Nat.nth Nat.Prime i.val ^ (n-i.val)

def triangle (n : ℕ) : ℕ → ℕ
  | 0 => n.bell
  | k+1 => ∑ i ∈ range (k+1), k.choose i * (n-1-i).bell

theorem main : ∀ n k : ℕ, k≤n →
    Nat.card {d : ℕ // d∣superprimorial n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → 0<d.factorization p →
        d.factorization p=d.factorization q → p=q) ∧
      ∃ m : ℕ, Odd m ∧ d=m*2^k}=triangle n k := by
  sorry

end
end OMA.S_oeis_a095149
