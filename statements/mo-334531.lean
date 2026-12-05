import Mathlib
/-! # Homeomorphism between local Lp spaces on metric spaces and Euclidean space
https://mathoverflow.net/questions/334531 -/
namespace OMA.S_mo_334531
open MeasureTheory Set
open scoped ENNReal
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Local {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ C : Set X, IsCompact C → (∫⁻ x in C, edist (f x) (f o) ^ p ∂μ) < ⊤
abbrev Rep {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) := {f : X → Y // Local μ o p f}
def rel {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) : Setoid (Rep (Y := Y) μ o p) where
  r f g := f.val =ᵐ[μ] g.val
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩
abbrev Space {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) := Quotient (rel (Y := Y) μ o p)
noncomputable def cost {X Y : Type} [MeasurableSpace X] [MetricSpace Y] (μ : Measure X) (K : ℕ → Set X) (p : ℝ) (f g : X → Y) : ℝ≥0∞ :=
  ∑' i : ℕ, (1/2 : ℝ≥0∞)^(i+1) * (∫⁻ x in K i, edist (f x) (g x) ^ p ∂μ) ^ (1/p)
def Realizes {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (K : ℕ → Set X) (p : ℝ) (m : MetricSpace (Space (Y := Y) μ o p)) : Prop :=
  ∀ f g : Rep (Y := Y) μ o p, edist (Quotient.mk (rel μ o p) f) (Quotient.mk _ g) = cost μ K p f.val g.val
theorem main : ∀ (X Y : Type) [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] (D n : ℕ), 0 < D → 0 < n → ∀ (o : X) (v : Y) (a : X ≃ₜ E D) (b : E n ≃ₜ Y), a o = 0 → b 0 = v → ∀ (μ : Measure X) [SigmaFinite μ] (K : ℕ → Set X), (∀ i, IsCompact (K i)) → (⋃ i, K i) = univ → ∀ p : ℝ, 1 ≤ p →
  ∃ (m : MetricSpace (Space (Y := Y) μ o p)) (m' : MetricSpace (Space (Y := E n) (μ.map a) 0 p)), Realizes μ o K p m ∧ Realizes (μ.map a) 0 (fun i => a '' K i) p m' ∧ CompleteSpace (Space (Y := Y) μ o p) ∧ CompleteSpace (Space (Y := E n) (μ.map a) 0 p) ∧ (∃ H : Space (Y := Y) μ o p ≃ₜ Space (Y := E n) (μ.map a) 0 p, ∀ f : Rep (Y := Y) μ o p, ∃ h : Local (μ.map a) 0 p (b.symm ∘ f.val ∘ a.symm), H (Quotient.mk _ f) = Quotient.mk _ ⟨_, h⟩) ∧ Dense {z : Space (Y := Y) μ o p | ∃ f : Rep (Y := Y) μ o p, Continuous f.val ∧ Quotient.mk _ f = z} := by sorry
end OMA.S_mo_334531
