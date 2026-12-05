import Mathlib

/-!
# Galois theory for a multivariate equation with one chosen unknown

Source: https://math.stackexchange.com/questions/2136608
Credit: @Atlascassiel

The author asks about adjoining roots. We use the projection discussed at
https://mathoverflow.net/questions/81209: variable zero is the unknown, and
the other variables are independent parameters. The choice of projection
matters. The splitting field is finite over the rational function field.
Separability gives the Galois correspondence via fixing subgroups.
-/

namespace OMA.S_mse_2136608

theorem main : ∀ (k : Type*) [Field k] (n : ℕ) (f : MvPolynomial (Fin (n + 2)) k),
    let R := MvPolynomial (Fin (n + 1)) k
    let K := FractionRing R
    let p := (MvPolynomial.finSuccEquiv k (n + 1) f).map (algebraMap R K)
    let L := p.SplittingField
    FiniteDimensional K L ∧ p.IsSplittingField K L ∧
      (p.Separable → IsGalois K L ∧
        ∃ e : IntermediateField K L ≃o (Subgroup (L ≃ₐ[K] L))ᵒᵈ,
          ∀ M, (e M).ofDual = M.fixingSubgroup) := by
  sorry

end OMA.S_mse_2136608
