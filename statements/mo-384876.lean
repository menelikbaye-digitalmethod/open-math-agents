import Mathlib

/-! # Inducing maps between Martin boundaries
https://mathoverflow.net/questions/384876
-/
namespace OMA.S_mo_384876
open Set
open scoped ENNReal

structure Walk (X : Type) where
  base : X
  p : X → X → ℝ≥0∞
  stochastic : ∀ x, ∑' y, p x y = 1

noncomputable def step {X} (w : Walk X) : ℕ → X → X → ℝ≥0∞
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n+1, x, y => ∑' z, step w n x z * w.p z y

noncomputable def green {X} (w : Walk X) (x y : X) := ∑' n, step w n x y

/-- Martin coordinates, including point indicators to retain the discrete vertex topology. -/
noncomputable def coords {X} (w : Walk X) (y : X) : (X → ℝ) × (X → ℝ) := by
  classical
  exact ⟨fun x => (green w x y).toReal / (green w w.base y).toReal, fun x => if x = y then 1 else 0⟩

/-- A compact realization of the closure of the Martin embedding. -/
structure Realization {X : Type} (w : Walk X) (K : Type) [UniformSpace K] where
  vertex : X → K
  injective : Function.Injective vertex
  dense : DenseRange vertex
  isolated : ∀ x, IsOpen ({vertex x} : Set K)
  martin : @IsUniformInducing X K (UniformSpace.comap (coords w) inferInstance) _ vertex

theorem main : ∀ (X Y : Type) [Countable X] [Countable Y] [MetricSpace X] [DiscreteTopology X] [MetricSpace Y] [DiscreteTopology Y]
    (a : Walk X) (b : Walk Y), (∀ x y, ∃ n, 0 < step a n x y) → (∀ x y, green a x y < ⊤) →
    (∀ x y, ∃ n, 0 < step b n x y) → (∀ x y, green b x y < ⊤) →
    ∀ (K L : Type) [UniformSpace K] [CompactSpace K] [T2Space K] [UniformSpace L] [CompactSpace L] [T2Space L]
    (A : Realization a K) (B : Realization b L) (f : X → Y),
    (∃ F : K → L, Continuous F ∧ (∀ x, F (A.vertex x) = B.vertex (f x)) ∧ MapsTo F (range A.vertex)ᶜ (range B.vertex)ᶜ) ↔
    @UniformContinuous X Y (UniformSpace.comap (coords a) inferInstance) (UniformSpace.comap (coords b) inferInstance) f ∧
    ∀ y, (f ⁻¹' {y}).Finite := by sorry
end OMA.S_mo_384876
