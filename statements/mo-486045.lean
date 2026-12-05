import Mathlib
/-! # Effect of coefficient distributions on Galois group probabilities
https://mathoverflow.net/questions/486045

For n=2 and C={(2)}, omission is equivalent to having a rational root: a reducible quadratic splits over Q, whereas the two roots of an irreducible quadratic are conjugate. This includes repeated roots on the omission side. We test whether the requested limit admits a distribution-independent value, already for fixed coefficient supports.
-/
namespace OMA.S_mo_486045
noncomputable section
open Filter
open scoped Topology

def coeffs (S : Set ℤ) (H : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(H : ℤ)) H).filter (· ∈ S)

def ratio (A B : Set ℤ) (H : ℕ) : ℝ := by
  classical
  let F := (coeffs A H) ×ˢ (coeffs B H)
  exact ((F.filter (fun ab => ∃ x : ℚ, x^2 + (ab.1 : ℚ)*x + (ab.2 : ℚ) = 0)).card : ℝ) / F.card

theorem main : ∃ L : ℝ, ∀ A B : Set ℤ, A.Nonempty → B.Nonempty →
    Tendsto (ratio A B) atTop (𝓝 L) := by sorry
end
end OMA.S_mo_486045
