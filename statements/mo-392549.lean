import Mathlib

/-!
# MathOverflow 392549

Source: https://mathoverflow.net/questions/392549

Let `V` be a smooth `ℚ`-variety. Assume that for every non-trivial
finite Galois extension `K / ℚ`, the `K`-points of `V` are Zariski
dense in `V`. Must `V` have a `ℚ`-point?
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_392549

theorem main :
    ∀ (V : Scheme) (w : V ⟶ Spec (.of ℚ)),
      Smooth w →
      IsSeparated w →
      LocallyOfFiniteType w →
      QuasiCompact w →
      (∀ (K : Type) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [FiniteDimensional ℚ K],
        ¬ Function.Bijective (algebraMap ℚ K) →
          Dense { x : V | ∃ (f : Spec (.of K) ⟶ V),
            f ≫ w = Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) ∧
              f (IsLocalRing.closedPoint K) = x }) →
      ∃ (f : Spec (.of ℚ) ⟶ V), f ≫ w = 𝟙 (Spec (.of ℚ)) := by
  sorry

end OMA.S_mo_392549
