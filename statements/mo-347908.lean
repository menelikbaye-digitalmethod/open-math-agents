import Mathlib

/-!
# Computing a minimal polynomial from the Galois action on the roots

Source: https://mathoverflow.net/questions/347908
Credit: @marcusbuffett

Evaluate the input multivariate polynomial on every tuple obtained by
permuting the roots with the given Galois action, and discard duplicate
values. The monic polynomial with these distinct roots descends uniquely
to the base field, where it is the requested minimal polynomial.
This works in arbitrary characteristic, including characteristic two.
-/

namespace OMA.S_mo_347908

open Polynomial
open scoped BigOperators

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L] [Fintype (L ≃ₐ[K] L)] [DecidableEq L]
      (n : ℕ) (f : Polynomial K) (α : Fin n ↪ L)
      (perm : (L ≃ₐ[K] L) → Equiv.Perm (Fin n)) (g : MvPolynomial (Fin n) K),
      Irreducible f → f.natDegree = n → Module.finrank K L = n →
      Set.range α = f.rootSet L →
      (∀ σ i, σ (α i) = α (perm σ i)) →
      let y := MvPolynomial.aeval α g
      let S := Finset.univ.image fun σ => MvPolynomial.aeval (fun i => α (perm σ i)) g
      (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) ∧
      ∀ P : Polynomial K, P.map (algebraMap K L) = ∏ z ∈ S, (X - C z) →
        P = minpoly K y := by
  sorry

end OMA.S_mo_347908
