import Mathlib

/-!
# Spreading out a regular map over a global field

Source: https://mathoverflow.net/questions/47195
Credit: @romechenko

A morphism on the generic fibres of two finitely presented models over a
Noetherian domain extends after inverting one nonzero element. For the
integer ring of a global field, this preserves integral points at all places
away from the finitely many places dividing that element. The integral
points here are those of the chosen models, so any required unit conditions
are part of the chosen open subscheme.
-/

namespace OMA.S_mo_47195

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      (X Y : Scheme)
      (x : X ⟶ Scheme.Spec.obj (Opposite.op (CommRingCat.of R)))
      (y : Y ⟶ Scheme.Spec.obj (Opposite.op (CommRingCat.of R))),
      LocallyOfFinitePresentation x → QuasiCompact x → QuasiSeparated x →
      LocallyOfFinitePresentation y → QuasiCompact y → QuasiSeparated y →
      let K := FractionRing R
      let toBase := Spec.map (CommRingCat.ofHom (algebraMap R K))
      ∀ (f : pullback x toBase ⟶ pullback y toBase),
        f ≫ pullback.snd y toBase = pullback.snd x toBase →
        ∃ s : R, s ≠ 0 ∧
          ∃ k : Localization.Away s →+* K,
            k.comp (algebraMap R (Localization.Away s)) = algebraMap R K ∧
            let toBaseOpen := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
            let toOpen := Spec.map (CommRingCat.ofHom k)
            ∃ (iX : pullback x toBase ⟶ pullback x toBaseOpen)
              (iY : pullback y toBase ⟶ pullback y toBaseOpen)
              (g : pullback x toBaseOpen ⟶ pullback y toBaseOpen),
              iX ≫ pullback.fst x toBaseOpen = pullback.fst x toBase ∧
              iX ≫ pullback.snd x toBaseOpen = pullback.snd x toBase ≫ toOpen ∧
              iY ≫ pullback.fst y toBaseOpen = pullback.fst y toBase ∧
              iY ≫ pullback.snd y toBaseOpen = pullback.snd y toBase ≫ toOpen ∧
              g ≫ pullback.snd y toBaseOpen = pullback.snd x toBaseOpen ∧
              iX ≫ g = f ≫ iY := by
  sorry

end OMA.S_mo_47195
