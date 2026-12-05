import Mathlib

/-! # Pullback of an ample bundle under an embedding is ample
Source: https://mathoverflow.net/questions/482190
We use the local-frame (transition-function) description of holomorphic line
bundles, and the basepoint/point/tangent separation criterion for very ampleness
on compact complex manifolds. Tensor powers raise transition functions to powers.
-/
open scoped Manifold
namespace OMA.S_mo_482190
abbrev Model (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Holomorphic line bundle specified by local frames and transitions. -/
structure LineAtlas (n : ℕ) (Y A : Type) [TopologicalSpace Y]
    [ChartedSpace (Model n) Y] where
  U : A → Set Y
  isOpen_U : ∀ i, IsOpen (U i)
  cover : ∀ y, ∃ i, y ∈ U i
  g : A → A → Y → ℂ
  nonzero : ∀ i j y, y ∈ U i → y ∈ U j → g i j y ≠ 0
  diag : ∀ i y, y ∈ U i → g i i y = 1
  cocycle : ∀ i j l y, y ∈ U i → y ∈ U j → y ∈ U l →
    g j l y * g i j y = g i l y
  holo : ∀ i j y, y ∈ U i → y ∈ U j →
    MDifferentiableAt 𝓘(ℂ, Model n) 𝓘(ℂ, ℂ) (g i j) y

/-- A holomorphic section of the kth tensor power in local frames. -/
def IsSection {n : ℕ} {Y A : Type} [TopologicalSpace Y]
    [ChartedSpace (Model n) Y] (L : LineAtlas n Y A) (k : ℕ)
    (s : A → Y → ℂ) : Prop :=
  (∀ i y, y ∈ L.U i → MDifferentiableAt 𝓘(ℂ, Model n) 𝓘(ℂ, ℂ) (s i) y) ∧
  (∀ i j y, y ∈ L.U i → y ∈ L.U j → s j y = L.g i j y ^ k * s i y)

/-- Very ampleness via basepoint freeness and separation of points and nonzero
complex tangent vectors. Derivatives are taken in a local frame at a zero. -/
def VeryAmplePower {n : ℕ} {Y A : Type} [TopologicalSpace Y]
    [ChartedSpace (Model n) Y] (L : LineAtlas n Y A) (k : ℕ) : Prop :=
  (∀ i y, y ∈ L.U i → ∃ s, IsSection L k s ∧ s i y ≠ 0) ∧
  (∀ i j x y, x ∈ L.U i → y ∈ L.U j → x ≠ y →
    ∃ s, IsSection L k s ∧ s i x = 0 ∧ s j y ≠ 0) ∧
  (∀ i y, y ∈ L.U i → ∀ v : TangentSpace 𝓘(ℂ, Model n) y, v ≠ 0 →
    ∃ s, IsSection L k s ∧ s i y = 0 ∧
      mfderiv 𝓘(ℂ, Model n) 𝓘(ℂ, ℂ) (s i) y v ≠ 0)

def LineAtlas.pullback {m n : ℕ} {X Y A : Type}
    [TopologicalSpace X] [ChartedSpace (Model m) X]
    [TopologicalSpace Y] [ChartedSpace (Model n) Y]
    (L : LineAtlas n Y A) (f : X → Y) (hc : Continuous f)
    (hf : MDifferentiable 𝓘(ℂ, Model m) 𝓘(ℂ, Model n) f) : LineAtlas m X A where
  U i := f ⁻¹' L.U i
  isOpen_U i := (L.isOpen_U i).preimage hc
  cover x := L.cover (f x)
  g i j := L.g i j ∘ f
  nonzero i j x := L.nonzero i j (f x)
  diag i x := L.diag i (f x)
  cocycle i j l x := L.cocycle i j l (f x)
  holo i j x hi hj := (L.holo i j (f x) hi hj).comp x (hf x)

/-- Pullback preserves sections, very ampleness of every tensor power, and
ampleness (existence of a positive very ample tensor power). -/
theorem main : ∀ (m n : ℕ) (X Y A : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Model m) X] [ChartedSpace (Model n) Y]
    [IsManifold 𝓘(ℂ, Model m) 1 X] [IsManifold 𝓘(ℂ, Model n) 1 Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (L : LineAtlas n Y A) (f : X → Y) (he : Topology.IsEmbedding f)
    (hf : MDifferentiable 𝓘(ℂ, Model m) 𝓘(ℂ, Model n) f),
    (∀ x, Function.Injective (mfderiv 𝓘(ℂ, Model m) 𝓘(ℂ, Model n) f x)) →
    let P := L.pullback f he.continuous hf
    (∀ k s, IsSection L k s → IsSection P k (fun i => s i ∘ f)) ∧
    (∀ k, VeryAmplePower L k → VeryAmplePower P k) ∧
    ((∃ k : ℕ, 0 < k ∧ VeryAmplePower L k) → ∃ k : ℕ, 0 < k ∧ VeryAmplePower P k) := by
  sorry
end OMA.S_mo_482190
