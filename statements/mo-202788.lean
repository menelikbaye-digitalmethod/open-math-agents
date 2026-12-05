import Mathlib

/-!
# Are all these K3 surfaces supersingular?

Source: https://mathoverflow.net/questions/202788
Credit: @bry789123-star

The post's computational comment states: on the field with `2 ^ q` elements the map
`X ↦ X ^ 4 + X ^ 2 + X` is `𝔽₂`-linear, and if `3 ∤ q` this map is invertible.
Both parts are stated here for an arbitrary finite field `F` with `2 ^ q` elements
(additivity is `𝔽₂`-linearity, invertibility is bijectivity of the map `F → F`).
The post's wider question (supersingularity of a family of K3 surfaces) is not what is stated.
-/

namespace OMA.S_mo_202788

theorem main : ∀ (F : Type) [Field F] [Fintype F] (q : ℕ), Fintype.card F = 2 ^ q →
    (∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y)) ∧
    (¬ 3 ∣ q → Function.Bijective (fun x : F => x ^ 4 + x ^ 2 + x)) := by
  sorry

end OMA.S_mo_202788
