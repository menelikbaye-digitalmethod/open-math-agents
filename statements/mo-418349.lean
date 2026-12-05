import Mathlib

namespace OMA.S_mo_418349

/-- Applying a field homomorphism to each coordinate induces a map on projective points. -/
def mapCoordinates {K L : Type*} [Field K] [Field L] {n : ℕ} (f : K →+* L) :
    Projectivization K (Fin (n + 1) → K) → Projectivization L (Fin (n + 1) → L) := by
  let coordinates : (Fin (n + 1) → K) →ₛₗ[f] (Fin (n + 1) → L) :=
    { toFun := fun v i => f (v i)
      map_add' := fun v w => funext fun i => f.map_add (v i) (w i)
      map_smul' := fun a v => funext fun i => f.map_mul a (v i) }
  exact Projectivization.map coordinates (fun _ _ h => funext fun i =>
    f.injective (congrFun h i))

/-- The finite Galois descent claim in https://mathoverflow.net/questions/418349.
We model `ℙⁿ(L)` by projectivizing the space of `n + 1` coordinates over `L`.
A point is defined over `K` if it is the image of a projective point over `K`
under the coordinatewise algebra map. -/
theorem main : ∀ (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (n : ℕ)
    (x : Projectivization L (Fin (n + 1) → L)),
    (∀ σ : L ≃ₐ[K] L, mapCoordinates σ.toRingHom x = x) →
    ∃ y : Projectivization K (Fin (n + 1) → K), mapCoordinates (algebraMap K L) y = x := by
  sorry

end OMA.S_mo_418349
