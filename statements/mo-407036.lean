import Mathlib
/-! # Homomorphism from a product of spin groups to a bigger spin group
https://mathoverflow.net/questions/407036 -/
namespace OMA.S_mo_407036
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
def SpinSub (Q : QuadraticForm ℝ V) := Submonoid.closure {z : CliffordAlgebra Q | ∃ u v : V, Q u = 1 ∧ Q v = 1 ∧ z = CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v}
abbrev Spin (Q : QuadraticForm ℝ V) := (SpinSub Q)ˣ
noncomputable def left (Q : QuadraticForm ℝ V) (P : QuadraticForm ℝ W) : Q →qᵢ Q.prod P := ⟨LinearMap.inl _ _ _, by intro x; change Q x + P 0 = Q x; simp⟩
noncomputable def right (Q : QuadraticForm ℝ V) (P : QuadraticForm ℝ W) : P →qᵢ Q.prod P := ⟨LinearMap.inr _ _ _, by intro x; change Q 0 + P x = P x; simp⟩
noncomputable def eucl (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) := QuadraticMap.weightedSumSquares ℝ (fun _ => (1 : ℝ))
theorem main : ∀ n m : ℕ, 0 < n → 0 < m → let Q := eucl n; let P := eucl m; ∃ F : (Spin Q × Spin P) →* Spin (Q.prod P), ∀ x y, (F (x,y)).val.val = CliffordAlgebra.map (left Q P) x.val.val * CliffordAlgebra.map (right Q P) y.val.val := by sorry
end OMA.S_mo_407036
