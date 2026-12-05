import Mathlib

/-!
# Saddle points under a uniformly small continuous perturbation

Source: https://mathoverflow.net/questions/420260 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

The author specifies in a comment that a strict extremum is local and that a saddle is
a critical point which is neither a local maximum nor a local minimum. We use the
classical meaning of critical point for a real-valued function on the plane: its
Fréchet derivative exists and vanishes. The neighborhood formulation below expresses
the existence of saddles approaching the specified point as the parameter tends to zero.
-/

namespace OMA.S_mo_420260

abbrev Plane := ℝ × ℝ

def StrictPeak (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ r > 0, ∀ x, 0 < |x-a| → |x-a| < r → f x < f a

def Saddle (g : Plane → ℝ) (p : Plane) : Prop :=
  HasFDerivAt (𝕜:=ℝ) g 0 p ∧ ¬ IsLocalMax g p ∧ ¬ IsLocalMin g p

def Perturbed (f : ℝ → ℝ) (h : ℝ → Plane → ℝ) (e : ℝ) (p : Plane) : ℝ :=
  f p.1 + f p.2 + h e p

/-- Do saddles converge to the mixed maximum/minimum under uniform perturbations? -/
theorem main : ∀ (f : ℝ → ℝ) (a b : ℝ) (h : ℝ → Plane → ℝ),
    Continuous f → StrictPeak f a → StrictPeak (fun t => -f t) b →
    (∀ e, Continuous (h e)) →
    (∀ d > 0, ∃ η > 0, ∀ e, 0 < |e| → |e| < η → ∀ p, |h e p| < d) →
    ∀ δ > 0, ∃ η > 0, ∀ e, 0 < |e| → |e| < η →
      ∃ p, dist p (a,b) < δ ∧ Saddle (Perturbed f h e) p := by
  sorry

end OMA.S_mo_420260
