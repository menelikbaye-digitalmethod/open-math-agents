import Mathlib

/-! Source: https://mathoverflow.net/questions/357689 -/

namespace OMA.S_mo_357689

open MvPolynomial

/-- A list records which partial derivatives to apply, with repetitions representing
the entries of a multi-index. -/
noncomputable def partialJet {K : Type} [Field K] {n : ℕ} :
    List (Fin n) → (MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K)
  | [] => LinearMap.id
  | j :: js => (pderiv j).toLinearMap.comp (partialJet js)

/-- The prescribed partialJet derivative evaluations, viewed as a single linear map. -/
noncomputable def jet {K : Type} [Field K] {n m : ℕ}
    (orders : Fin m → List (Fin n)) (points : Fin m → Fin n → K) :
    MvPolynomial (Fin n) K →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun i => (aeval (points i)).toLinearMap.comp (partialJet (orders i))

/-- Test the degree bound by the column rank of the derivative evaluations of
monomials up to that degree. The least successful bound is the minimum degree.
This applies also in positive characteristic, where there may be no successful bound. -/
theorem main :
    ∀ (K : Type) [Field K] (n m d : ℕ)
      (orders : Fin m → List (Fin n)) (points : Fin m → Fin n → K),
      (∀ values : Fin m → K, ∃ p : MvPolynomial (Fin n) K,
          p.totalDegree ≤ d ∧ jet orders points p = values) ↔
      Module.finrank K (Submodule.span K
        ((fun a : Fin n →₀ ℕ => jet orders points (monomial a 1)) ''
          {a | a.sum (fun _ e => e) ≤ d})) = m := by sorry

end OMA.S_mo_357689
