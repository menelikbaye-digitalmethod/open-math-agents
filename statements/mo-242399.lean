import Mathlib

/-!
# MathOverflow 242399: Behaviour of an étale morphism under Galois action on points

Source: https://mathoverflow.net/questions/242399
Credit: @YevhenDiachenko0

The question: `k` a field of characteristic `0`, `f : X → Y` an étale morphism of `k`-schemes,
`K ⊆ L` a finite Galois extension of extension fields of `k`, `x ∈ X(L)` an `L`-point whose image
under `f` is (the base change of) a `K`-point `y ∈ Y(K)`. The absolute Galois group
`Gal(K̄/K)` acts on `X(K̄)` by `σ · x̄ = x̄ ∘ Spec(σ)`. Is `f(σ · x̄) = y` for every `σ`?

Conventions. `Ω` is an algebraic closure of `K` containing `L` (as a `K`-algebra); a `k`-scheme is
a scheme with a structure morphism to `Spec k`, and `f`, `x`, `y` are morphisms over `Spec k`;
points are morphisms from the spectrum of the field. `x̄` is `x` composed with
`Spec Ω → Spec L`, and the conclusion is the equality of `Ω`-points `f ∘ (σ · x̄) = y_Ω` of `Y`,
where `y_Ω` is `y` composed with `Spec Ω → Spec K`.
-/

namespace OMA.S_mo_242399

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (k K L Ω : Type) [Field k] [Field K] [Field L] [Field Ω] [CharZero k]
      [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      [FiniteDimensional K L] [IsGalois K L]
      [Algebra K Ω] [IsAlgClosure K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
      (X Y : Scheme.{0}) (sX : X ⟶ Spec (CommRingCat.of k)) (sY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y) [Etale f] (_ : f ≫ sY = sX)
      (x : Spec (CommRingCat.of L) ⟶ X)
      (_ : x ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap k L)))
      (y : Spec (CommRingCat.of K) ⟶ Y)
      (_ : y ≫ sY = Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (_ : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)
      (σ : Ω ≃ₐ[K] Ω),
      (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ x) ≫ f
        = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ y := by
  sorry

end OMA.S_mo_242399
