import Mathlib
/-! # Schubert varieties and cohomology vanishing
https://mathoverflow.net/questions/470757

Counterexample in SL₃: take the Schubert surface `s₁s₂` of flags with line in
the standard 2-plane. Write the line as `[x:y:0]` and the annihilator of the
plane as `[-yt:xt:z]`. Thus the surface is the quotient of the product of two
punctured affine planes by frame scalings `(rx,ry,t s/r,sz)`; bidegrees
refer to the two fundamental (Plücker) bundles. Compute sheaf cohomology
by the total double Čech complex for the covers `(x,y)` and `(t,z)`:
all the intersections in the four-chart cover are affine. In each Laurent
monomial degree the square has chart values at vertices, single overlaps
at edges and the total overlap at the face. All cochains are finite sums
of these blocks. Degree-zero nonvanishing means there is a common monomial
on all charts. Higher vanishing means every closed edge cochain is a
vertex coboundary and every face cochain is an edge coboundary; there
are no terms in higher degrees. -/
namespace OMA.S_mo_470757
abbrev M := Fin 4 → ℤ
def wt (m : M) (a b : ℤ) := m 0 + m 1 - m 2 = a ∧ m 2 + m 3 = b
/-- Exactness of a square block in both positive degrees. At a chart only the *other* coordinate of each pair must have nonnegative exponent. -/
def block (p q r s : Prop) : Prop :=
 (∀ A B C D : ℂ, (¬r → A=0) → (¬s → B=0) → (¬p → C=0) → (¬q → D=0) → A+D=C+B →
 ∃ u v w z : ℂ, (¬(p∧r) → u=0) ∧ (¬(q∧r) → v=0) ∧ (¬(p∧s) → w=0) ∧ (¬(q∧s) → z=0) ∧ v-u=A ∧ z-w=B ∧ w-u=C ∧ z-v=D) ∧
 (∀ F : ℂ, ∃ A B C D : ℂ, (¬r → A=0) ∧ (¬s → B=0) ∧ (¬p → C=0) ∧ (¬q → D=0) ∧ A+D-C-B=F)
theorem main : ∃ a b : ℤ, ¬(0 ≤ a ∧ 0 ≤ b) ∧
 (∃ m : M, wt m a b ∧ ∀ i, 0 ≤ m i) ∧
 ∀ m : M, wt m a b → block (0 ≤ m 0) (0 ≤ m 1) (0 ≤ m 2) (0 ≤ m 3) := by sorry
end OMA.S_mo_470757
