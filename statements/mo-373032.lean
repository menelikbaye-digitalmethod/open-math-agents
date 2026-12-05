import Mathlib
/-! # A modern way to say “compact and connected with torsion-free fundamental group”?
https://mathoverflow.net/questions/373032

We use the stack (homotopy) meaning of effective epi: every object of BG over a test space is locally in the essential image. Bundles are presented by continuous transition cocycles on open covers. On a restriction of the cover an isomorphism is a continuous change of frames. We exhibit a finite discrete (thus zero-dimensional compact Lie) counterexample. -/
namespace OMA.S_mo_373032
abbrev G := Multiplicative (ZMod 2)

def Torus {K : Type} [Group K] [TopologicalSpace K] (T : Subgroup K) : Prop :=
  ∃ n : ℕ, Nonempty (T ≃ₜ* (Fin n → Circle))

def MaxTorus {K : Type} [Group K] [TopologicalSpace K] (T : Subgroup K) : Prop := Torus T ∧ ∀ S, Torus S → T ≤ S → S ≤ T

def StackEffective {K : Type} [Group K] [TopologicalSpace K] (T : Subgroup K) : Prop :=
  ∀ (X I : Type) [TopologicalSpace X] (U : I → Set X), (∀ i, IsOpen (U i)) →
  (∀ x, ∃ i, x ∈ U i) → ∀ c : I → I → X → K,
  (∀ i j, ContinuousOn (c i j) (U i ∩ U j)) →
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x * c j k x = c i k x) →
  ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ (d : I → I → X → T) (a : I → X → K),
    (∀ i j, ContinuousOn (d i j) (V ∩ U i ∩ U j)) ∧
    (∀ i j k y, y ∈ V → y ∈ U i → y ∈ U j → y ∈ U k → d i j y * d j k y = d i k y) ∧
    (∀ i, ContinuousOn (a i) (V ∩ U i)) ∧
    ∀ i j y, y ∈ V → y ∈ U i → y ∈ U j → c i j y * a j y = a i y * (d i j y : K)

theorem main : CompactSpace G ∧ MaxTorus (⊥ : Subgroup G) ∧ StackEffective (⊥ : Subgroup G) ∧ ¬ (ConnectedSpace G ∧ ∀ g : FundamentalGroup G 1, IsOfFinOrder g → g = 1) := by sorry
end OMA.S_mo_373032
