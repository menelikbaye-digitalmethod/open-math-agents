import Mathlib
/-! # Fixed by a finite subgroup of Lie type implies fixed by everything
https://mathoverflow.net/questions/512936

Explicit counterexample in homogeneous matrix coordinates for PGL₂. `act` substitutes (X,Y) times the matrix into a binary quadratic and divides by its determinant. The first two clauses verify the representation law and descent to PGL₂. All coefficients are rational functions with powers of the determinant as denominators, so this is a rational representation. Frobenius-fixed projective matrices are characterized by their entrywise squares being a common nonzero multiple of their entries. The last clauses give a fixed nonzero quadratic for this subgroup and exclude every common eigenline for the full group.
-/
namespace OMA.S_mo_512936
variable {K : Type} [Field K]
abbrev V (K : Type) := K × K × K
def act (a b c d : K) (v : V K) : V K :=
 ((v.1*a^2+v.2.1*a*b+v.2.2*b^2)/(a*d-b*c), (v.1*(2*a*c)+v.2.1*(a*d+b*c)+v.2.2*(2*b*d))/(a*d-b*c), (v.1*c^2+v.2.1*c*d+v.2.2*d^2)/(a*d-b*c))
def scale (s : K) (v : V K) : V K := (s*v.1,s*v.2.1,s*v.2.2)
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2],
 (∀ (a b c d e f g h : K) (v : V K), a*d-b*c ≠ 0 → e*h-f*g ≠ 0 → act a b c d (act e f g h v) = act (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) v) ∧
 (∀ (s a b c d : K) (v : V K), s ≠ 0 → act (s*a) (s*b) (s*c) (s*d) v = act a b c d v) ∧
 (∃ v : V K, v ≠ (0,0,0) ∧ ∀ a b c d : K, a*d-b*c ≠ 0 → (∃ s : K, s ≠ 0 ∧ a^2=s*a ∧ b^2=s*b ∧ c^2=s*c ∧ d^2=s*d) → act a b c d v = v) ∧
 ¬ (∃ v : V K, v ≠ (0,0,0) ∧ ∀ a b c d : K, a*d-b*c ≠ 0 → ∃ s, act a b c d v = scale s v) := by sorry
end OMA.S_mo_512936
