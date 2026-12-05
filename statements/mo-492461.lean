import Mathlib

/-!
# Boundary pairings after lower truncation in a Neumann problem

Source: https://mathoverflow.net/questions/492461 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

We use the locally uniform interior cone characterization of Lipschitz boundary,
and the absolutely continuous on lines characterization of H¹, up to equality
almost everywhere. The boundary trace is its interior approximate limit.
The boundary measure is (n−1)-dimensional Hausdorff measure. Finiteness is
recorded explicitly, a consequence of compact Lipschitz boundary. The source
does not specify the bulk energy or its relative coefficient.
-/

namespace OMA.S_mo_492461

open Set MeasureTheory Filter
open scoped ENNReal Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def LipschitzBoundary {n : ℕ} (U : Set (E n)) : Prop :=
  ∀ p ∈ frontier U, ∃ (d : E n) (r η : ℝ), 0 < r ∧ 0 < η ∧ η < ‖d‖ ∧
    ∀ x ∈ U, dist x p < r → ∀ z : E n, ‖z - d‖ < η →
      ∀ t : ℝ, 0 < t → t < r → x + t • z ∈ U

def H1 {n : ℕ} (U : Set (E n)) (f : E n → ℝ) : Prop :=
  ∃ w : E n → ℝ, f =ᵐ[volume.restrict U] w ∧ MemLp w 2 (volume.restrict U) ∧
    ∀ i : Fin n, let line := fun (x : E n) (t : ℝ) => x + t • EuclideanSpace.single i 1
    MemLp (fun x => deriv (fun t => w (line x t)) 0) 2 (volume.restrict U) ∧
      ∀ᵐ x ∂volume, ∀ a b : ℝ, (∀ s ∈ uIcc a b, line x s ∈ U) →
        AbsolutelyContinuousOnInterval (fun s => w (line x s)) a b

noncomputable def surface {n : ℕ} (U : Set (E n)) : Measure (E n) :=
  (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict (frontier U)

def Trace {n : ℕ} (U : Set (E n)) (f F : E n → ℝ) : Prop :=
  MemLp F 2 (surface U) ∧ ∀ᵐ x ∂surface U, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun r : ℝ => volume ((U ∩ Metric.ball x r) ∩ {y | δ < |f y - F x|}) /
      volume (U ∩ Metric.ball x r)) (𝓝[>] 0) (𝓝 0)

def Margin {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (c : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict U, c < f x) ∧ ∀ δ : ℝ, 0 < δ →
    ∃ A ⊆ U, (∀ᵐ x ∂volume.restrict A, c + δ < f x) ∧ volume (U \ A) < ENNReal.ofReal δ

def AllPairings {n : ℕ} (U : Set (E n)) (F G : E n → ℝ) : Prop :=
  ∀ h H : E n → ℝ, H1 U h → Trace U h H →
    (∫ x, G x * H x ∂surface U) ≤ ∫ x, F x * H x ∂surface U

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ U : Set (E n), IsOpen U → Bornology.IsBounded U →
    LipschitzBoundary U → IsFiniteMeasure (surface U) → ∀ (f F : E n → ℝ) (c ε : ℝ),
    c < 0 → 0 < ε → H1 U f → Trace U f F → Margin U f c →
    Trace U (fun x => max (f x) (c+ε)) (fun x => max (F x) (c+ε)) ∧
    (AllPairings U F (fun x => max (F x) (c+ε)) ↔ ∀ᵐ x ∂surface U, c+ε ≤ F x) := by
  sorry

end OMA.S_mo_492461
