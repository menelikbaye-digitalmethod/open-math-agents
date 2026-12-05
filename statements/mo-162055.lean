import Mathlib

/-! # Homomorphisms between groups of Hermitian type and Hodge type and orthogonality
https://mathoverflow.net/questions/162055
-/
namespace OMA.S_mo_162055

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- The real form SU(1,1), described in disk coordinates. -/
def diskGroup (g : M) : Prop :=
  g 1 1 = star (g 0 0) ∧ g 1 0 = star (g 0 1) ∧
  Complex.normSq (g 0 0) - Complex.normSq (g 0 1) = 1

/-- On ℂ* this is conjugation by diag(z³,1), hence an algebraic action
on SL₂(ℂ). Being linear on matrices, it is its own differential. -/
noncomputable def action (z : ℂ) (g : M) : M :=
  !![g 0 0, z^3 * g 0 1; (z^3)⁻¹ * g 1 0, g 1 1]

/-- The noncompact Cartan summand of su(1,1), the real tangent at the
disk origin in SU(1,1)/S(U(1)×U(1)). -/
def p (X : M) : Prop := X 0 0 = 0 ∧ X 1 1 = 0 ∧ X 1 0 = star (X 0 1)

/-- Membership in the sum of the Hodge-weight +1 and −1 spaces. For a
real tangent vector this is the real horizontality test. -/
def horizontal (X : M) : Prop := ∃ A B : M, X = A + B ∧
  (∀ z : ℂ, z ≠ 0 → action z A = z • A) ∧
  (∀ z : ℂ, z ≠ 0 → action z B = z⁻¹ • B)

/-- Use H = G = SU(1,1) and h the identity. The circle preserves G and
−1 acts as its Cartan involution g ↦ (g†)⁻¹ (using det(g)=1 below).
The identity differential on the disk tangent fails horizontality, hence
cannot give the proposed orthogonal direct sum inside the horizontal space. -/
theorem main :
    (∀ z : ℂ, Complex.normSq z = 1 → ∀ g : M, diskGroup g → diskGroup (action z g)) ∧
    (∀ g : M, diskGroup g → action (-1) g =
      !![star (g 1 1), -star (g 1 0); -star (g 0 1), star (g 0 0)]) ∧
    ∃ X : M, p X ∧ ¬ horizontal X := by sorry

end OMA.S_mo_162055
