import Mathlib

open MeasureTheory

namespace OMA.S_mo_427938

/-- Standard coordinate partial derivative on `ℝ³` (`Fin 3 → ℝ`). -/
noncomputable def partialDeriv (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Gradient vector of `f : (Fin 3 → ℝ) → ℝ` at `x`. -/
noncomputable def grad (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => partialDeriv i f x

/-- Laplacian `Δf = ∂₀²f + ∂₁²f + ∂₂²f` on `ℝ³`. -/
noncomputable def laplacian (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, partialDeriv i (partialDeriv i f) x

/-- Standard Euclidean dot product on `ℝ³`. -/
def dot (u v : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm on `ℝ³`. -/
def sqNorm (v : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (v i) ^ 2

/-- A connected open set `Ω ⊆ ℝ³` is a `C¹`-domain with outward unit normal field `ν`
if near every boundary point `p ∈ ∂Ω`, `Ω` is locally the sublevel set `{ρ < 0}` of a `C¹`
defining function `ρ` with nonvanishing gradient at `p` and `ν(p) = ∇ρ(p) / ‖∇ρ(p)‖₂`. -/
def IsC1Domain (Ω : Set (Fin 3 → ℝ)) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
  ∀ p ∈ frontier Ω, ∃ (U : Set (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 ρ U ∧
    U ∩ Ω = {x ∈ U | ρ x < 0} ∧
    U ∩ frontier Ω = {x ∈ U | ρ x = 0} ∧
    grad ρ p ≠ 0 ∧
    ν p = (Real.sqrt (sqNorm (grad ρ p)))⁻¹ • grad ρ p

/-- A solution `φ ∈ C^∞(Ω) ∩ C^1(Ω̄)` with `∇φ ∈ L²(Ω)` to the Neumann Laplace problem
`Δφ = 0` in `Ω`, `∇_ν φ = g` on `∂Ω`. -/
def IsNeumannSolution (Ω : Set (Fin 3 → ℝ)) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (g : (Fin 3 → ℝ) → ℝ) (φ : (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ φ Ω ∧
  (∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 1 φ U) ∧
  IntegrableOn (fun x => sqNorm (grad φ x)) Ω volume ∧
  (∀ x ∈ Ω, laplacian φ x = 0) ∧
  (∀ x ∈ frontier Ω, dot (grad φ x) (ν x) = g x)

/-- MathOverflow #427938 (A uniqueness result for the Neumann problem for the Laplace equation):
Let `Ω ⊂ ℝ³` be a `C¹`-domain, not necessarily bounded. If `φ, ψ ∈ C^∞(Ω) ∩ C^1(Ω̄)` with
`∇φ, ∇ψ ∈ L²(Ω)` both solve the Neumann problem `Δφ = 0` in `Ω`, `∇_ν φ = g` on `∂Ω`,
must `∇φ = ∇ψ` in `Ω`? -/
theorem main :
    ∀ (Ω : Set (Fin 3 → ℝ)) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (g φ ψ : (Fin 3 → ℝ) → ℝ),
      IsC1Domain Ω ν →
      IsNeumannSolution Ω ν g φ →
      IsNeumannSolution Ω ν g ψ →
      ∀ x ∈ Ω, grad φ x = grad ψ x := by
  sorry

end OMA.S_mo_427938
