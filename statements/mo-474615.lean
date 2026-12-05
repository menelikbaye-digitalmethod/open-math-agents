import Mathlib

/-!
Stanley Yao Xiao asks for an explicit lower bound for the least simultaneous
quadratic nonresidue (https://mathoverflow.net/questions/474615).
The bound below is written for every admissible positive integer, equivalently
for their minimum. For x ≥ 4 it gives N(x) > ((x - 4) / 4)².
-/

namespace OMA.S_mo_474615

theorem main : ∀ (x : ℝ) (n : ℕ), 0 < n →
    (n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) →
    (∀ p : ℕ, p.Prime → 3 ≤ p → (p : ℝ) ≤ x → ∀ a : ℕ, ¬ Nat.ModEq p n (a^2)) →
    x < 4 * (n.sqrt : ℝ) + 4 := by sorry

end OMA.S_mo_474615
