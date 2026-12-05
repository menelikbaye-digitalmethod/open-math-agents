import Mathlib

/-!
# Inner products of equivariant functions on cosets

Source: https://mathoverflow.net/questions/383076

With a fixed quotient measure, the pairing of Mackey functions is independent
of the section for an inner-product-preserving representation. Preservation
of the inner product is also necessary for pointwise independence for all
equivariant functions. The real additive group supplies a counterexample to
measure preservation by arbitrary variable translations.
-/

namespace OMA.S_mo_383076

open MeasureTheory

def EquivariantOnRight {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G} (D : K →* (V ≃ₗ[ℂ] V)) (f : G → V) : Prop :=
  ∀ x (k : K), f (x * (k : G)) = D k⁻¹ (f x)

def PreservesPairing {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {K : Subgroup G} (D : K →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ (k : K) (u v : V), inner ℂ (D k u) (D k v) = inner ℂ u v

theorem main :
    (∀ {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (K : Subgroup G) (D : K →* (V ≃ₗ[ℂ] V)),
      PreservesPairing D ↔
        ∀ (f g : G → V), EquivariantOnRight D f → EquivariantOnRight D g →
          ∀ x (k : K), inner ℂ (f (x * k)) (g (x * k)) = inner ℂ (f x) (g x)) ∧
    (∀ {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (K : Subgroup G) [MeasurableSpace (G ⧸ K)]
      (D : K →* (V ≃ₗ[ℂ] V)) (f g : G → V)
      (s t : G ⧸ K → G) (μ : Measure (G ⧸ K)),
      PreservesPairing D → EquivariantOnRight D f → EquivariantOnRight D g →
      (∀ q, (s q : G ⧸ K) = q) → (∀ q, (t q : G ⧸ K) = q) →
      (∫ q, inner ℂ (f (s q)) (g (s q)) ∂μ) =
      (∫ q, inner ℂ (f (t q)) (g (t q)) ∂μ)) ∧
    (Measure.IsAddRightInvariant (volume : Measure ℝ) ∧
      ¬ MeasurePreserving (fun x : ℝ => x + x) volume volume) := by
  sorry

end OMA.S_mo_383076
