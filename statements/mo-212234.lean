import Mathlib

/-!
# Sharp domain constant for a BV estimate with rigid fields

Source: https://mathoverflow.net/questions/212234
Credit: @RGerhardt-Pressmind

The source asks whether the sharp constant can change with the domain and asks
for its value on the unit square. The explicit proposed answer 3√2 is attained
by u(x,y)=x+y−1 and w=(1,1). The
square is understood as its open interior. The norm of Du - w dx is expressed
in its standard dual form using compactly supported smooth vector fields.
-/

namespace OMA.S_mo_212234

open MeasureTheory Set
open scoped Topology BigOperators

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def divergence {n : ℕ} (φ : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i

noncomputable def testValues {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ)
    (w : Space n → Space n) : Set ℝ :=
  {z | ∃ φ : Space n → Space n, ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ Ω ∧ (∀ x, ‖φ x‖ ≤ 1) ∧
    z = ∫ x in Ω, -u x * divergence φ x - inner ℝ (w x) (φ x)}

def rigid {n : ℕ} (w : Space n → Space n) : Prop :=
  ∃ (A : Space n →ₗ[ℝ] Space n) (b : Space n),
    (∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) ∧ ∀ x, w x = A x + b

noncomputable def admissible {n : ℕ} (Ω : Set (Space n)) : Set ℝ :=
  {C | 0 ≤ C ∧ ∀ u : Space n → ℝ, IntegrableOn u Ω →
    BddAbove (testValues Ω u 0) → ∀ w : Space n → Space n, rigid w →
    sSup (testValues Ω u 0) ≤ C * (sSup (testValues Ω u w) + ∫ x in Ω, |u x|)}

def smoothDomain {n : ℕ} (Ω : Set (Space n)) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ x ∈ frontier Ω, ∃ U : Set (Space n), IsOpen U ∧ x ∈ U ∧
    ∃ ρ : Space n → ℝ, ContDiffOn ℝ ⊤ ρ U ∧ fderiv ℝ ρ x ≠ 0 ∧
      Ω ∩ U = {y ∈ U | ρ y < 0}

def unitSquare : Set (Space 2) := {x | ∀ i, 0 < x i ∧ x i < 1}

noncomputable def squareConstant : ℝ := 3 * Real.sqrt 2

noncomputable def affineMoment (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, |x - 1/2 + t*(y-1/2)|

theorem main :
    (∃ (n : ℕ) (Ω₁ Ω₂ : Set (Space n)) (C₁ C₂ : ℝ), 0 < n ∧
      smoothDomain Ω₁ ∧ smoothDomain Ω₂ ∧ IsLeast (admissible Ω₁) C₁ ∧
      IsLeast (admissible Ω₂) C₂ ∧ C₁ < C₂) ∧
    IsLeast (admissible unitSquare) squareConstant := by
  sorry

end OMA.S_mo_212234
