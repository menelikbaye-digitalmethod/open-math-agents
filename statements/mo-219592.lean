import Mathlib

/-!
# Wild ramification in a maximal abelian extension

Source: https://mathoverflow.net/questions/219592
Credit: @romechenko

The finite cyclotomic layer obtained by adjoining a primitive `p²)-th
root of unity already answers the question negatively. At every prime above
an unramified prime of the base, this abelian layer has ramification index
`p * (p - 1)`. Its completion therefore gives a wildly ramified finite
subextension inside the completed maximal abelian extension.
-/

namespace OMA.S_mo_219592

open scoped NumberField

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [NumberField K]
      (P : Ideal (𝓞 K)), P.IsPrime →
      P.comap (algebraMap ℤ (𝓞 K)) = Ideal.span ({(p : ℤ)} : Set ℤ) →
      P.ramificationIdx ℤ = 1 →
    let L := CyclotomicField (p ^ 2) K
    IsGalois K L ∧
      (∀ a b : L ≃ₐ[K] L, a * b = b * a) ∧
      (∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.comap (algebraMap (𝓞 K) (𝓞 L)) = P →
        Q.ramificationIdx (𝓞 K) = p * (p - 1)) := by
  sorry

end OMA.S_mo_219592
