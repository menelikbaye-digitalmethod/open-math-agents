import Mathlib

/-!
# Direct verification of the Fokker–Planck Gaussian formula

Source: https://mathoverflow.net/questions/452085

The Gaussian convolution is a classical solution at positive times whenever its
covariance is positive definite. The initial data are integrable, and the
initial condition is tested against every bounded continuous function.
-/

open scoped Matrix Matrix.Norms.Operator Topology
open Matrix MeasureTheory Filter

noncomputable section

namespace OMA.S_mo_452085

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

abbrev Vec (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def flow (C : Mat d) (t : ℝ) : Mat d := NormedSpace.exp (t • -C)

def covRate (C D : Mat d) (t : ℝ) : Mat d :=
  flow C t * D * flow Cᵀ t

def covariance (C D : Mat d) (t : ℝ) : Mat d :=
  (2 : ℝ) • ∫ s in (0 : ℝ)..t, covRate C D s

def quad (A : Mat d) (x y : Vec d) : ℝ := x ⬝ᵥ A *ᵥ y

def shift (x : Vec d) (i : Fin d) (s : ℝ) : Vec d := x + s • Pi.single i 1

def spatial (u : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  deriv (fun s => u (shift x i s)) 0

def kernel (C D : Mat d) (t : ℝ) (x y : Vec d) : ℝ :=
  let W := covariance C D t
  let r := x - flow C t *ᵥ y
  Real.exp (-quad W⁻¹ r r / 2) /
    ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt W.det)

def solution (C D : Mat d) (u₀ : Vec d → ℝ) (t : ℝ) (x : Vec d) : ℝ :=
  ∫ y, kernel C D t x y * u₀ y

def pdeRHS (C D : Mat d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  (∑ i, ∑ j, D i j * spatial (spatial f j) i x) +
    C.trace * f x + ∑ i, (C *ᵥ x) i * spatial f i x

theorem main :
    ∀ (d : ℕ) (C D : Mat d) (hD : D.PosSemidef)
    (hW : ∀ t > 0, (covariance C D t).PosDef) (u₀ : Vec d → ℝ) (hu₀ : Integrable u₀),
    (∀ t > 0, ∀ x : Vec d,
      (∀ i, DifferentiableAt ℝ (fun s => solution C D u₀ t (shift x i s)) 0) ∧
      (∀ i j, DifferentiableAt ℝ (fun s => spatial (solution C D u₀ t) j (shift x i s)) 0) ∧
      HasDerivAt (fun s => solution C D u₀ s x) (pdeRHS C D (solution C D u₀ t) x) t) ∧
    (∀ g : Vec d → ℝ, Continuous g → ∀ b : ℝ, (∀ x, ‖g x‖ ≤ b) →
      Tendsto (fun t => ∫ x, solution C D u₀ t x * g x) (𝓝[Set.Ioi 0] 0)
        (𝓝 (∫ x, u₀ x * g x))) := by
  sorry

end OMA.S_mo_452085
