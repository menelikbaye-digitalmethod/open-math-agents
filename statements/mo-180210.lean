import Mathlib
/-! # Casimirs of Poisson brackets obtained via Poisson reduction
https://mathoverflow.net/questions/180210

A concrete counterexample: translations of the first coordinate of the plane, with
symplectic density exp(y). The momentum coordinate is exp(y), while the reduced
coordinate y is a Casimir not globally obtained by composing a smooth function with
the momentum map.
-/
namespace OMA.S_mo_180210
open scoped ContDiff
abbrev Plane := ℝ × ℝ
def act (t : ℝ) (p : Plane) : Plane := (t+p.1,p.2)
noncomputable def density (p : Plane) := Real.exp p.2
noncomputable def mu (p : Plane) := Real.exp p.2
noncomputable def bracket (f g : Plane → ℝ) (p : Plane) : ℝ :=
  (deriv (fun x => f (x,p.2)) p.1 * deriv (fun y => g (p.1,y)) p.2 -
   deriv (fun y => f (p.1,y)) p.2 * deriv (fun x => g (x,p.2)) p.1) / density p

theorem main :
  (∀ t p, act t p = p → t = 0) ∧
  Topology.IsClosedEmbedding (fun z : ℝ × Plane => (act z.1 z.2,z.2)) ∧
  (∀ p, density p ≠ 0) ∧ (∀ t p, density (act t p) = density p ∧ mu (act t p) = mu p) ∧
  (∀ p : Plane, deriv (fun y => mu (p.1,y)) p.2 = density p) ∧
  (∀ p q : Plane, p.2 = q.2 ↔ ∃ t, act t p = q) ∧
  (∀ F H : ℝ → ℝ, ∀ p, bracket (F ∘ Prod.snd) (H ∘ Prod.snd) p = 0) ∧
  ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧
    (∀ H : ℝ → ℝ, ∀ p, bracket (C ∘ Prod.snd) (H ∘ Prod.snd) p = 0) ∧
    ¬ ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ∀ p : Plane, C p.2 = A (mu p) := by sorry
end OMA.S_mo_180210
