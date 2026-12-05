import Mathlib

/-! # Quadratic Diophantine equations solver
Source: https://mathoverflow.net/questions/27738 -/
namespace OMA.S_mo_27738

/-- Enumerate the signed ordered solutions for a fixed leading coordinate. -/
def solve (n : ℕ) (x₀ : ℤ) : Finset (Fin n → ℤ) :=
  let a := x₀.natAbs
  let coords := (Finset.range (2*a+1)).image (fun j : ℕ => (j : ℤ) - a)
  (Fintype.piFinset (fun _ : Fin n => coords)).filter
    (fun x => x₀ ^ 2 = 1 + ∑ i, (x i) ^ 2)

theorem main : ∀ (n : ℕ) (x₀ : ℤ) (x : Fin n → ℤ),
    x ∈ solve n x₀ ↔ x₀ ^ 2 = 1 + ∑ i, (x i) ^ 2 := by
  sorry

end OMA.S_mo_27738
