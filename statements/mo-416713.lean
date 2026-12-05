import Mathlib

/-!
# Submersion with acyclic fibers: is it a homology isomorphism?

Source: https://mathoverflow.net/questions/416713
-- Credit: @max-otc

Claim (the asker's question, stated as a proposition): let `f : X → Y` be a surjective
submersion between connected smooth manifolds (not assumed proper) such that every fiber has
trivial integral homology. Then the induced map `f_* : H_*(X; ℤ) → H_*(Y; ℤ)` is an isomorphism.

Conventions: manifolds are smooth, Hausdorff, second countable, modelled on `ℝ^m` and `ℝ^n`.
`f` is a submersion if it is smooth and `mfderiv f x` is surjective at every point. "Trivial
integral homology" of a fiber means the fiber is acyclic, i.e. the map from the fiber to a point
induces an isomorphism on singular homology with `ℤ` coefficients in every degree. `H n X` is
singular homology `H_n(X; ℤ)`, taken in `ModuleCat ℤ`.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_416713

/-- Singular homology `H_n(X; ℤ)` as a `ℤ`-module. -/
noncomputable def H (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- The map induced on `H_n(-; ℤ)` by a continuous map. -/
noncomputable def hmap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : H n X ⟶ H n Y :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)

theorem main :
    ∀ (m n : ℕ)
      (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
        [IsManifold (𝓡 m) ∞ X] [ConnectedSpace X]
      (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
        [IsManifold (𝓡 n) ∞ Y] [ConnectedSpace Y]
      (f : X → Y) (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f),
      (∀ x, Function.Surjective (mfderiv (𝓡 m) (𝓡 n) f x)) →
      Function.Surjective f →
      (∀ (y : Y) (k : ℕ),
        CategoryTheory.IsIso
          (hmap k (⟨fun _ : {x : X // f x = y} => PUnit.unit, continuous_const⟩ :
            C({x : X // f x = y}, PUnit)))) →
      ∀ k : ℕ, CategoryTheory.IsIso (hmap k (⟨f, hf.continuous⟩ : C(X, Y))) := by
  sorry

end OMA.S_mo_416713
