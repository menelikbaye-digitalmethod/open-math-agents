import Mathlib

/-!
# Counting chain maps

Source: https://mathoverflow.net/questions/211449

The dimension of the space of chain maps between bounded finite-dimensional
complexes is the sum of the dimensions of the degreewise Hom spaces minus
the rank of the linear map of differential commutation constraints.
Use a common finite interval of degrees, shifting the lowest degree to zero.
-/

namespace OMA.S_mo_211449

open scoped BigOperators

def chainMapConstraints {F : Type*} [Field F] {n : ℕ}
    {C K : Fin (n + 1) → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Module F (K i)]
    (dC : ∀ i : Fin n, C i.succ →ₗ[F] C i.castSucc)
    (dK : ∀ i : Fin n, K i.succ →ₗ[F] K i.castSucc) :
    (∀ i, C i →ₗ[F] K i) →ₗ[F] (∀ i : Fin n, C i.succ →ₗ[F] K i.castSucc) where
  toFun f i := (dK i).comp (f i.succ) - (f i.castSucc).comp (dC i)
  map_add' f g := by
    ext i x
    simp [map_add]
    abel
  map_smul' a f := by
    ext i x
    simp [smul_sub]

theorem main : ∀ {F : Type*} [Field F] {n : ℕ}
    {C K : Fin (n + 1) → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Module F (K i)]
    [∀ i, FiniteDimensional F (C i)] [∀ i, FiniteDimensional F (K i)]
    (dC : ∀ i : Fin n, C i.succ →ₗ[F] C i.castSucc)
    (dK : ∀ i : Fin n, K i.succ →ₗ[F] K i.castSucc)
    (_zeroC : ∀ (i j : Fin n) (h : i.castSucc = j.succ) (x : C i.succ),
      dC j (h ▸ dC i x) = 0)
    (_zeroK : ∀ (i j : Fin n) (h : i.castSucc = j.succ) (x : K i.succ),
      dK j (h ▸ dK i x) = 0),
    let D := chainMapConstraints dC dK
    (∀ f, f ∈ LinearMap.ker D ↔
      ∀ i, (dK i).comp (f i.succ) = (f i.castSucc).comp (dC i)) ∧
    Module.finrank F (LinearMap.ker D) =
      (∑ i, Module.finrank F (C i) * Module.finrank F (K i)) -
        Module.finrank F (LinearMap.range D) := by
  sorry

end OMA.S_mo_211449
