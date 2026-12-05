import Mathlib

/-!
# Solve a PDE related to free boundary problem
Source: https://mathoverflow.net/questions/180899

We use the slice-wise distributional interpretation in the spatial variable. At
fixed `l`, put `w(s) = u(s,l) + ∂ₗu(s₀,l) * |s-s₀|`. The spatial
distribution `½ w''` is exactly the differential term in the question. Its
nonpositivity is expressed by concavity; its vanishing on the open noncontact
set is expressed by local affinity there. There are no growth or boundary
conditions in the question. We ask for general solvability, even retaining
convexity in `l` for the new obstacle.
-/
namespace OMA.S_mo_180899

def Solves (s₀ : ℝ) (F : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l →
    DifferentiableAt ℝ (u s₀) l ∧
    (∀ s : ℝ, F s l - lam s ≤ u s l) ∧
    let w : ℝ → ℝ := fun s => u s l + deriv (u s₀) l * |s - s₀|
    ConcaveOn ℝ Set.univ w ∧
    ∀ s : ℝ, F s l - lam s < u s l →
      ∃ ε : ℝ, 0 < ε ∧ ∃ a b : ℝ,
        Set.EqOn w (fun t => a * t + b) (Set.Ioo (s - ε) (s + ε))

theorem main :
    ∀ (s₀ : ℝ) (F : ℝ → ℝ → ℝ) (lam : ℝ → ℝ),
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => F p.1 p.2) →
      ContDiff ℝ ⊤ lam →
      (∀ s : ℝ, ConvexOn ℝ (Set.Ioi 0) (F s)) →
      ∃ u : ℝ → ℝ → ℝ, Solves s₀ F lam u := by sorry

end OMA.S_mo_180899
