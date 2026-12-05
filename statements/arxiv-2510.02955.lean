import Mathlib

namespace OMA.S_arxiv_2510_02955

abbrev E := ℝ × ℝ × ℝ

def ex : E := (1, 0, 0)
def ey : E := (0, 1, 0)
def ez : E := (0, 0, 1)

noncomputable def direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x v : E) := deriv (fun t : ℝ => g (x + t • v)) 0

noncomputable def grad (P : E → ℝ) (x : E) : E :=
  (direction P x ex, direction P x ey, direction P x ez)

noncomputable def divergence (u : E → E) (x : E) :=
  (direction u x ex).1 + (direction u x ey).2.1 + (direction u x ez).2.2

noncomputable def bernoulliPressure (P : E → ℝ) (u : E → E) (x : E) :=
  P x + ((u x).1^2 + (u x).2.1^2 + (u x).2.2^2) / 2

/-- Regular cylinders and tori in Euclidean model coordinates. -/
noncomputable def radiusParameter (torus : Bool) (x : E) : ℝ :=
  if torus then (Real.sqrt (x.1^2 + x.2.1^2) - 1)^2 + x.2.2^2 else x.1^2 + x.2.1^2

/-- A smooth pressure fibration on the regular locus, with whole cylinders or tori as leaves. -/
def pressureFibred (U : Set E) (H : E → ℝ) : Prop :=
  U ⊆ closure {x | x ∈ U ∧ grad H x ≠ 0} ∧
  (∃ x ∈ U, grad H x ≠ 0) ∧ ∀ x ∈ U, grad H x ≠ 0 →
    ∃ (W : Set E) (I : Set ℝ) (torus : Bool) (a b : ℝ) (φ ψ : E → E),
    let T := (fun y => a * radiusParameter torus y + b) ⁻¹' I
    IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ H ⁻¹' I ∧ IsOpen I ∧ IsPreconnected I ∧ a ≠ 0 ∧
    (∀ c ∈ I, 0 < (c-b)/a ∧ (torus = true → (c-b)/a < 1)) ∧
    (∀ z ∈ W, connectedComponentIn (U ∩ H ⁻¹' I) z ⊆ W) ∧
    Set.MapsTo φ W T ∧ Set.MapsTo ψ T W ∧ Set.LeftInvOn ψ φ W ∧ Set.LeftInvOn φ ψ T ∧
    ContDiffOn ℝ (⊤ : ℕ∞) φ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψ T ∧
    ∀ z ∈ W, H z = a * radiusParameter torus (φ z) + b

def angularVelocityAt (ω x : E) : E :=
  (ω.2.1*x.2.2 - ω.2.2*x.2.1, ω.2.2*x.1 - ω.1*x.2.2, ω.1*x.2.1 - ω.2.1*x.1)

/-- A nonzero infinitesimal rigid motion whose flow preserves both the domain and the velocity. -/
def continuousSymmetry (U : Set E) (u : E → E) : Prop :=
  ∃ c ω : E, (c ≠ 0 ∨ ω ≠ 0) ∧
    (∀ x ∈ U, direction u x (c + angularVelocityAt ω x) = angularVelocityAt ω (u x)) ∧
    ∀ g : ℝ → E, (∀ t, HasDerivAt g (c + angularVelocityAt ω (g t)) t) → g 0 ∈ U → ∀ t, g t ∈ U

theorem main : ∀ (U : Set E) (u : E → E) (P : E → ℝ), IsOpen U → IsPreconnected U →
    ContDiffOn ℝ (⊤ : ℕ∞) u (closure U) → ContDiffOn ℝ (⊤ : ℕ∞) P (closure U) →
    (∀ x ∈ frontier U, u x ∈ tangentConeAt ℝ (frontier U) x) →
    (∀ x ∈ U, divergence u x = 0 ∧ direction u x (u x) + grad P x = 0) →
    pressureFibred U (bernoulliPressure P u) → continuousSymmetry U u := by sorry

end OMA.S_arxiv_2510_02955
