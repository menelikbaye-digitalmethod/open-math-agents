import Mathlib

/-!
# Künneth isomorphism for the internal Hom of complexes

Source: https://mathoverflow.net/questions/405665

For complexes X and Y over a field, the question asks whether degree n
cohomology of their internal Hom is isomorphic to the product of the
linear map spaces from Hⁱ(X) to Hⁱ⁺ⁿ(Y).

## Formalization notes

The source uses cohomological grading and the full product over integral
degrees. The factor indexed by i corresponds to the pair (i, i + n).
The internal Hom uses Mathlib's cochains and signed differential, retaining
the field action by bundling each degree as a module over that field.
Both complexes are arbitrary, with no boundedness or dimension assumptions.
-/

open CategoryTheory CochainComplex.HomComplex

namespace OMA.S_mo_405665

universe u

variable {k : Type u} [Field k]

/-- The internal Hom complex with its grading and scalar action. -/
noncomputable def linearHomComplex (X Y : CochainComplex (ModuleCat.{u} k) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ where
  X n := ModuleCat.of k (Cochain X Y n)
  d i j := ModuleCat.ofHom (δ_hom k X Y i j)
  shape i j h := ModuleCat.hom_ext <| LinearMap.ext fun f => δ_shape i j h f
  d_comp_d' i j l _ _ := ModuleCat.hom_ext <| LinearMap.ext fun f => δ_δ i j l f

theorem main : ∀ (k : Type u) [Field k] (X Y : CochainComplex (ModuleCat.{u} k) ℤ)
    (n : ℤ),
    Nonempty (((linearHomComplex X Y).homology n) ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n)))) := by
  sorry

end OMA.S_mo_405665
