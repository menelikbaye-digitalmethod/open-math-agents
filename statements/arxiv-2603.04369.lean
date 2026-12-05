import Mathlib

/-!
Theorem 1 of arXiv:2603.04369. Coordinates are centered at the location
parameter. Periodic functions are represented by their lifts to real space.
The boundary of the integration cube has Lebesgue measure zero. At symmetry
the location and skewness scores are exactly the two blocks in equation (2).
-/
namespace OMA.S_arxiv_2603_04369

open MeasureTheory Set
open scoped BigOperators

def cube (d : ℕ) : Set (Fin d → ℝ) :=
  univ.pi (fun _ => Icc (-Real.pi) Real.pi)

noncomputable def score {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    Fin d ⊕ Fin d → ℝ
  | .inl i => -deriv (fun u => f (Function.update x i u)) (x i) / f x
  | .inr i => Real.sin (x i)

noncomputable def fisher {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  fun i j => ∫ x in cube d, score f x i * score f x j * f x

noncomputable def tilted {d : ℕ} (f : (Fin d → ℝ) → ℝ) (γ x : Fin d → ℝ) : ℝ :=
  f x * Real.exp (∑ i, γ i * Real.cos (x i))

theorem main : ∀ (d : ℕ), 0 < d → ∀ f : (Fin d → ℝ) → ℝ,
    (∀ x (k : Fin d → ℤ), f (fun i => x i + k i * (2 * Real.pi)) = f x) →
    (∀ x, f (-x) = f x) → Differentiable ℝ f →
    (∀ᵐ x ∂volume.restrict (cube d), 0 < f x) → (∫ x in cube d, f x) = 1 →
    ((fisher f).det = 0 ↔ ∃ α γ : Fin d → ℝ, (∀ i, α i ≠ 0) ∧
      ∀ x t, tilted f γ (fun i => x i + t * α i) = tilted f γ x) := by sorry

end OMA.S_arxiv_2603_04369
