import Mathlib
/-! # What happens when Appell-Chetaev's rule for constrained mechanical systems is not applicable?
https://mathoverflow.net/questions/77801

A nonideal bilateral guide: a unit point mass in the plane slides along the horizontal axis under downward gravity. The bare system has acceleration (0,-g). At a guide state ((x,0),(u,0)), admissible virtual velocities are (w,0); in Euclidean kinetic coordinates the Chetaev reaction has zero work on all of these. Compare this to a rough guide with a viscous tangential contact law. The first-order field has position component (u,0) and acceleration equal to bare acceleration plus reaction.
-/
namespace OMA.S_mo_77801

def guideAccel (g : ℝ) (R : ℝ × ℝ) : ℝ × ℝ := (R.1, R.2 - g)

def Tangent (g : ℝ) (R : ℝ × ℝ) : Prop := (guideAccel g R).2 = 0

def Chetaev (R : ℝ × ℝ) : Prop := ∀ w : ℝ, R.1 * w + R.2 * 0 = 0

/-- The ideal and viscous prescriptions each select a unique compatible reaction. Their accelerations disagree at every moving state, where the viscous contact dissipates energy. -/
theorem main : ∀ g b : ℝ, 0 < g → 0 < b → ∀ u : ℝ,
    (∀ R : ℝ × ℝ, (Tangent g R ∧ Chetaev R) ↔ R = (0,g)) ∧
    (∀ R : ℝ × ℝ, (Tangent g R ∧ R.1 = -b*u) ↔ R = (-b*u,g)) ∧
    (u ≠ 0 → ¬ Chetaev (-b*u,g) ∧ guideAccel g (-b*u,g) ≠ guideAccel g (0,g) ∧ (-b*u)*u < 0) := by sorry
end OMA.S_mo_77801
