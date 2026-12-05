import Mathlib
/-! # Is the union of conic orbits for a reductive group Zariski closed?
https://mathoverflow.net/questions/376856

Counterexample: GL₂ on Std ⊕ (det ⊗ Std) ⊕ det. Matrices are written in coordinates. -/
namespace OMA.S_mo_376856
variable {K : Type} [Field K]
abbrev V (K : Type) := Fin 5 → K
def act (a b c d : K) (x : V K) : V K := ![a*x 0+b*x 1,c*x 0+d*x 1,(a*d-b*c)*(a*x 2+b*x 3),(a*d-b*c)*(c*x 2+d*x 3),(a*d-b*c)*x 4]
def S : Set (V K) := {x | ∀ s : K, s ≠ 0 → ∃ a b c d : K, a*d-b*c ≠ 0 ∧ act a b c d x = s • x}
def zeros (F : Set (MvPolynomial (Fin 5) K)) : Set (V K) := {x | ∀ f ∈ F, MvPolynomial.eval x f = 0}
def nullcone : Set (V K) := zeros {f | (∃ n : ℕ, 0 < n ∧ f.IsHomogeneous n) ∧ ∀ a b c d : K, a*d-b*c ≠ 0 → ∀ x : V K, MvPolynomial.eval (act a b c d x) f = MvPolynomial.eval x f}
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p], S (K := K) ≠ nullcone ∧ ¬ ∃ F, S (K := K) = zeros F := by sorry
end OMA.S_mo_376856
