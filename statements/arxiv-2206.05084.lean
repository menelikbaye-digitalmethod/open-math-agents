import Mathlib

namespace OMA.S_arxiv_2206_05084

abbrev Law (X : Type) [TopologicalSpace X] :=
  {L : C(X, ℝ) →ₗ[ℝ] ℝ // L 1 = 1 ∧ Monotone L}

def push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (μ : Law X) : Law Y :=
  ⟨μ.val.comp (ContinuousMap.compCLM ℝ ℝ f).toLinearMap, μ.property.1,
    fun _ _ h => μ.property.2 (fun x => h (f x))⟩

def weaklyOpen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Law X → Law Y) : Prop :=
  ∀ (μ : Law X) (n : ℕ) (g : Fin n → C(X,ℝ)) (ε : ℝ), 0 < ε →
    ∃ (T : Finset C(Y,ℝ)) (δ : ℝ), 0 < δ ∧ ∀ ν : Law Y,
      (∀ h ∈ T, |ν.val h - (F μ).val h| < δ) →
      ∃ μ' : Law X, F μ' = ν ∧ ∀ i, |μ'.val (g i) - μ.val (g i)| < ε

theorem main : ∀ (X Y : Type) [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (f : C(X,Y)), Function.Surjective f → (weaklyOpen (push f) ↔ IsOpenMap f) := by sorry

end OMA.S_arxiv_2206_05084
