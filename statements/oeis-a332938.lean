import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kimberling's Wythoff row conjecture
Source: https://oeis.org/A332938
Wythoff array: https://oeis.org/A035513
Credit: @NOELOO6

Rows and columns start at 1. W(n,k) is Fibonacci(k+1) floor(nφ) plus
(n−1) Fibonacci(k), as in Kimberling's formula. A row is primitive
when every pair of consecutive entries is coprime. The count takes rows
1 through N. The limits specify the exact density and certify rounding
to the decimal precision of the conjecture.
-/
namespace OMA.S_oeis_a332938
open Filter Topology Classical Finset
noncomputable section

def beat (n : ℕ) : ℕ := ⌊(n:ℝ)*Real.goldenRatio⌋₊
def row (n k : ℕ) : ℕ := Nat.fib (k+1)*beat n + (n-1)*Nat.fib k
def primitive (n : ℕ) : Prop := ∀ k : ℕ, (row n (k+1)).Coprime (row n (k+2))

def primitiveCount (N : ℕ) := ((range N).filter fun x => primitive (x+1)).card
def nonprimitiveCount (N : ℕ) := ((range N).filter fun x => ¬primitive (x+1)).card

theorem main :
    (∃ n : ℕ, 1≤n ∧ ∀ j : ℕ, n≤j → j<n+5 → primitive j) ∧
    (∀ n : ℕ, 1≤n → ∃ j : ℕ, n≤j ∧ j<n+6 ∧ ¬primitive j) ∧
    Tendsto (fun N : ℕ => (primitiveCount N:ℝ)/N) atTop (𝓝 (6/Real.pi^2)) ∧
    (0.6075:ℝ)<6/Real.pi^2 ∧ 6/Real.pi^2<(0.6085:ℝ) := by
  sorry

end
end OMA.S_oeis_a332938
