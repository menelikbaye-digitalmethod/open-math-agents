import Mathlib

namespace OMA.S_oeis_a030112

/-- Cloitre's matrix for k reflecting plates, using indices 0 through k−1. -/
def plate (k : ℕ) : Matrix (Fin k) (Fin k) ℕ := fun i j => if k ≤ i.val+j.val+1 then 1 else 0

/-- Row-vector of ones times the nth matrix power. -/
def component (k n : ℕ) (j : Fin k) : ℕ := ∑ i, (plate k ^ n) i j

def glass (k n : ℕ) : ℕ :=
  if h : 0<k then component k n ⟨k-1,by omega⟩ else 0

noncomputable def halfAngle (k : ℕ) : ℝ := Real.pi/(2*(2*(k:ℝ)+1))
noncomputable def rate (k : ℕ) : ℝ := (2*Real.sin (halfAngle k))⁻¹
noncomputable def leading (k : ℕ) : ℝ := (4*rate k-(rate k)⁻¹)/(2*(k:ℝ)+1)

open Filter Topology

/-- The substantive multiple-plate case of Cloitre's conjecture. -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    Tendsto (fun n : ℕ => (glass k n : ℝ)/(rate k)^n) atTop (𝓝 (leading k)) ∧
    rate k = (1/2)/Real.cos (k*Real.pi/(2*(k:ℝ)+1)) ∧
    1 < leading k ∧ leading k < 2 ∧ IsAlgebraic ℚ (leading k) ∧
    (minpoly ℚ (leading k)).natDegree = (2*k+1).totient/2 ∧
    ∀ z : ℝ, 1 < z → Polynomial.aeval z (minpoly ℚ (leading k)) = 0 → z=leading k := by sorry

end OMA.S_oeis_a030112
