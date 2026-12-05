import Mathlib

namespace OMA.S_mo_444969

universe u

/-- With tensor products over the power series ring, are the images of the mixed
tensor products in the ambient tensor product related by the proposed equality? -/
theorem main :
    ∀ (K : Type u) [Field K] (A B : Type u) [AddCommGroup A] [AddCommGroup B]
      [Module (LaurentSeries K) A] [Module (LaurentSeries K) B]
      [Module.Finite (LaurentSeries K) A] [Module.Finite (LaurentSeries K) B]
      [Module (PowerSeries K) A] [Module (PowerSeries K) B]
      [IsScalarTower (PowerSeries K) (LaurentSeries K) A]
      [IsScalarTower (PowerSeries K) (LaurentSeries K) B]
      (A₀ : Submodule (PowerSeries K) A) (B₀ : Submodule (PowerSeries K) B),
      A₀.FG → B₀.FG →
        (B₀.subtype.lTensor A).range ⊓ (A₀.subtype.rTensor B).range =
          (TensorProduct.mapIncl A₀ B₀).range := by
  sorry

end OMA.S_mo_444969
