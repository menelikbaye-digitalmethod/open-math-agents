import Mathlib
/-! # Calculus variation question
https://mathoverflow.net/questions/371552

A smooth function restricted to the compact interval is an endpoint-fixing diffeomorphism iff it fixes the endpoints and has positive derivative there (including at both endpoints). We use smooth extensions to interpret derivatives at the boundary. -/
namespace OMA.S_mo_371552
noncomputable section
open scoped ContDiff
abbrev Lag := ℝ → ℝ → ℝ → ℝ
def Adm (y : ℝ → ℝ) := ContDiff ℝ ∞ y ∧ y 0 = 0 ∧ y 1 = 1 ∧ ∀ x ∈ Set.Icc 0 1, 0 < deriv y x
def integralAction (L : Lag) (y : ℝ → ℝ) := ∫ x in (0:ℝ)..1, L x (y x) (deriv y x)
def EL (L : Lag) (y : ℝ → ℝ) := ∀ x ∈ Set.Ioo (0:ℝ) 1, deriv (fun t => deriv (L t (y t)) (deriv y t)) x = deriv (fun u => L x u (deriv y x)) (y x)
theorem main : ∀ L : Lag, ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ => L t.1 t.2.1 t.2.2) → (∀ x u, ConvexOn ℝ Set.univ (L x u)) → (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ x u p, c*p^2-C ≤ L x u p) → ∀ y : ℝ → ℝ, Adm y → (∀ z, Adm z → integralAction L y ≤ integralAction L z) → EL L y ∧ ∀ z, Adm z → EL L z → Set.EqOn y z (Set.Icc 0 1) := by sorry
end
end OMA.S_mo_371552
