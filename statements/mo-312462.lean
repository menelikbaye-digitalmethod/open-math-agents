import Mathlib

/-!
# Are these elements in a group algebra of a torsion-free group zero divisors?

Source: https://mathoverflow.net/questions/312462
Credit: @yhay81

Let `G` be a torsion-free group and `x, y ∈ G`. The question asks which of the elements
`1 + x + y`, `4 + x + x⁻¹ + y + y⁻¹` and `3 + x + x⁻¹ + y + y⁻¹` of the group algebra `ℤG`
(or `ℂG`) can be decided not to be zero divisors.

Stated here is the answer for the second element, given in a comment on the question: for every
torsion-free group `G` and all `x, y ∈ G`, the element `4 + x + x⁻¹ + y + y⁻¹` is not a zero
divisor in `ℂG`, on either side: `s * w = 0` or `w * s = 0` forces `s = 0`. Since `ℤG` is a
subring of `ℂG`, the same holds in `ℤG`. Torsion-free means that `g ^ n = 1` with `n > 0` only
for `g = 1`.

Not stated here: the elements `1 + x + y` and `3 + x + x⁻¹ + y + y⁻¹`, for which the comments
say it is not known whether they can be zero divisors.
-/

namespace OMA.S_mo_312462

/-- In the complex group algebra of a torsion-free group, `4 + x + x⁻¹ + y + y⁻¹` is neither
a left nor a right zero divisor. -/
theorem main :
    ∀ (G : Type) [Group G], (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
      ∀ x y : G,
        let w : MonoidAlgebra ℂ G :=
          4 + MonoidAlgebra.of ℂ G x + MonoidAlgebra.of ℂ G x⁻¹ +
            MonoidAlgebra.of ℂ G y + MonoidAlgebra.of ℂ G y⁻¹
        ∀ s : MonoidAlgebra ℂ G, (s * w = 0 ∨ w * s = 0) → s = 0 := by
  sorry

end OMA.S_mo_312462
