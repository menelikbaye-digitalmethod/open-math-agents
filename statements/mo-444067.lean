import Mathlib
/-! # Transnormal foliation with non-smooth transnormal function
https://mathoverflow.net/questions/444067

Use Euclidean covering coordinates on the square flat torus of period two in each direction. The involution is negation; a point is fixed exactly when its double is a period. The squared distance downstairs is the infimum over all lifts of fixed points.
-/
namespace OMA.S_mo_444067
abbrev P := ℝ × ℝ
def equiv (p q : P) : Prop := ∃ i j : ℤ, p.1 - q.1 = 2*i ∧ p.2 - q.2 = 2*j
def fixed (p : P) := equiv p (-p)
noncomputable def phi (p : P) := sInf {r : ℝ | ∃ q : P, fixed q ∧ r = (p.1-q.1)^2 + (p.2-q.2)^2}
noncomputable def T := sSup (Set.range phi)
noncomputable def psi (p : P) := Real.tan (Real.pi / T * (phi p - T/2))
theorem main : ∃ p : P, 0 < phi p ∧ phi p < T ∧ ¬ DifferentiableAt ℝ psi p := by sorry
end OMA.S_mo_444067
