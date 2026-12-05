import Mathlib

/-!
# Small boundary data for a semilinear Dirichlet problem

Source: https://mathoverflow.net/questions/397714 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

We present a compact smooth manifold with boundary as a compact regular sublevel set
of a smooth defining function on a boundaryless ambient manifold. Every compact smooth
manifold with boundary has such a presentation in its double. Smooth coefficients and
metrics can be extended across its boundary. The coordinate matrix of the metric in a
chart is obtained by transporting its entries from the chart centered at each point.

A boundary datum is represented by an extension to the domain. The trace norm is the
infimum of the C²,α norms of extensions. It is equivalent to the usual boundary norm by
the smooth-boundary extension theorem. Since the question asks for some positive radius,
an equivalent norm, and using an open ball of that radius, give the same assertion.
The chartwise norm uses finitely many compact patches covering the domain by their
interiors. The regularity condition uses the two-point Hölder estimate on neighborhoods.
Solutions are compared on the closed domain.
-/

namespace OMA.S_mo_397714

open Set Manifold Matrix
open scoped ContDiff
noncomputable section

variable {E M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype ι] [DecidableEq ι]

def inChart (x : M) (u : M → ℝ) (z : E) : ℝ := u ((chartAt E x).symm z)

def metricMatrix (b : Module.Basis ι ℝ E) (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (x : M) (z : E) : Matrix ι ι ℝ :=
  let p := (chartAt E x).symm z
  let J := fderiv ℝ ((chartAt E p) ∘ (chartAt E x).symm) z
  fun i j => g p (J (b i)) (J (b j))

def SmoothMetric (b : Module.Basis ι ℝ E) (g : M → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  (∀ x v w, g x v w = g x w v) ∧ (∀ x v, v ≠ 0 → 0 < g x v v) ∧
  ∀ (x : M) (i j : ι), ContDiffOn ℝ ∞ (fun z => metricMatrix b g x z i j) (chartAt E x).target

/-- The divergence-form formula for the Laplace–Beltrami operator in local coordinates. -/
def laplace (b : Module.Basis ι ℝ E) (g : M → E →L[ℝ] E →L[ℝ] ℝ) (u : M → ℝ) (x : M) : ℝ :=
  let G := metricMatrix b g x
  let vol := fun z => Real.sqrt (G z).det
  let z := chartAt E x x
  (∑ i, fderiv ℝ (fun w => vol w * ∑ j, (G w)⁻¹ i j * fderiv ℝ (inChart x u) w (b j))
    z (b i)) / vol z

def HolderSecond (u : E → ℝ) (s : Set E) (α C : ℝ) : Prop :=
  ∀ y ∈ s, ∀ z ∈ s, ‖iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u z‖ ≤ C * dist y z ^ α

def Regular (K : Set M) (α : ℝ) (u : M → ℝ) : Prop :=
  ∀ x ∈ K, ∃ O : Set E, IsOpen O ∧ chartAt E x x ∈ O ∧ O ⊆ (chartAt E x).target ∧
    ContDiffOn ℝ 2 (inChart x u) O ∧ ∃ C ≥ 0, HolderSecond (inChart x u) O α C

def Cover {n : ℕ} (K : Set M) (P : Fin n → M × Set M) : Prop :=
  (∀ i, IsCompact (P i).2 ∧ (P i).2 ⊆ (chartAt E (P i).1).source) ∧
  ∀ x ∈ K, ∃ i, x ∈ interior (P i).2

def Small {n : ℕ} (K : Set M) (P : Fin n → M × Set M) (α ε : ℝ) (f : M → ℝ) : Prop :=
  ∀ i, let u := inChart (P i).1 f
       let S := (chartAt E (P i).1) '' (K ∩ (P i).2)
       (∀ z ∈ S, |u z| ≤ ε ∧ ‖fderiv ℝ u z‖ ≤ ε ∧ ‖iteratedFDeriv ℝ 2 u z‖ ≤ ε) ∧
       HolderSecond u S α ε

def Solves (b : Module.Basis ι ℝ E) (g : M → E →L[ℝ] E →L[ℝ] ℝ) (ρ a : M → ℝ)
    (k : ℤ) (α : ℝ) (f u : M → ℝ) : Prop :=
  Regular (E:=E) {x | ρ x ≤ 0} α u ∧
  (∀ x, ρ x < 0 → -(laplace b g u x) + a x * u x * Real.sin (u x) = 0) ∧
  (∀ x, ρ x = 0 → u x = k * Real.pi + f x)

/-- Do sufficiently small boundary perturbations yield a unique global classical solution? -/
theorem main : ∀ (E M ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (g : M → E →L[ℝ] E →L[ℝ] ℝ) (ρ a : M → ℝ),
    SmoothMetric b g → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ →
    (∀ x, ρ x = 0 → fderiv ℝ (inChart x ρ) (chartAt E x x) ≠ 0) →
    IsCompact {x | ρ x ≤ 0} → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ a →
    ∀ (n : ℕ) (P : Fin n → M × Set M), Cover (E:=E) {x | ρ x ≤ 0} P →
    ∀ (k : ℤ) (α : ℝ), 0 < α → α < 1 → ∃ ε > 0, ∀ f : M → ℝ,
      Regular (E:=E) {x | ρ x ≤ 0} α f → Small (E:=E) {x | ρ x ≤ 0} P α ε f →
      ∃ u, Solves b g ρ a k α f u ∧ ∀ v, Solves b g ρ a k α f v →
        EqOn u v {x | ρ x ≤ 0} := by
  sorry

end
end OMA.S_mo_397714
