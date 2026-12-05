import Mathlib

/-!
# Estimates for the off-diagonal double Möbius sum in an arithmetic progression

Source: https://mathoverflow.net/questions/391408
Credit: @marcusbuffett

The diagonal correction to the unrestricted double sum is exactly the
count of squarefree integers in the progression. Thus any bound for
the unrestricted sum transfers with this explicit correction.
-/

namespace OMA.S_mo_391408

open scoped BigOperators ArithmeticFunction.Moebius

def progression (N q a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n % q = a % q)

def offDiagonal (S : Finset ℕ) : ℤ :=
  ∑ n ∈ S, ∑ m ∈ S.erase n, μ n * μ m

theorem main : ∀ N q a : ℕ, 0 < q →
    let S := progression N q a
    let M := ∑ n ∈ S, μ n
    offDiagonal S = M ^ 2 - ((S.filter Squarefree).card : ℤ) ∧
      M ^ 2 - (S.card : ℤ) ≤ offDiagonal S ∧ offDiagonal S ≤ M ^ 2 := by
  sorry

end OMA.S_mo_391408
