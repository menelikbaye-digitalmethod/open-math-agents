import Mathlib

/-!
# Upper bound for a product of shifted sines over reduced residues

Source: https://mathoverflow.net/questions/466183
Credit: @marcusbuffett

Pair the reduced residues k and n − k and retain one representative
below n / 2. This gives a computable uniform bound strictly below one
for every n ≥ 3. The bound also controls the absolute value, for all
real arguments.
-/

namespace OMA.S_mo_466183

def residues (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun k => k.Coprime n

def lowerResidues (n : ℕ) : Finset ℕ :=
  (residues n).filter fun k => 2 * k < n

noncomputable def angle (n k : ℕ) : ℝ := k * Real.pi / n

noncomputable def sineProduct (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ residues n, Real.sin (t - angle n k)

noncomputable def pairBound (n k : ℕ) : ℝ :=
  max (Real.sin (angle n k) ^ 2) (Real.cos (angle n k) ^ 2)

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ t : ℝ, |sineProduct n t| ≤ ∏ k ∈ lowerResidues n, pairBound n k) ∧
    (∏ k ∈ lowerResidues n, pairBound n k) < 1 := by sorry

end OMA.S_mo_466183
