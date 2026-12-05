import Mathlib

namespace OMA.S_oeis_a227845

/-- Hanna's OEIS finite double sum, with j=k+i in the inner sum. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n/2+1), ∑ i ∈ Finset.range (n-2*k+1),
  ((n-k).choose (k+i))^2 * ((k+i).choose k)^2

/-- Bala's conjecture, with the stronger nonsquare criterion. -/
def Statement : Prop := ∀ p : ℕ, p.Prime →
  ((-2 : ZMod p) ≠ 0 ∧ orderOf (-2 : ZMod p)=p-1 → p^2 ∣ a (p-1)) ∧
  (p%8=5 ∨ p%8=7 → p^2 ∣ a (p-1))

theorem main : Statement := by sorry
end OMA.S_oeis_a227845
