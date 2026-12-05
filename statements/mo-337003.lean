import Mathlib

/-!
# A bijection `ℤ × ℤ → ℤ` whose sums over an L-shaped triple vanish

Source: https://mathoverflow.net/questions/337003
Credit: @GarnetCullet

For a finite `S ⊆ ℤ × ℤ` the source considers `f_S (x, y) = ∑_{(a,b) ∈ S} f (x - a, y - b)` and
asks: is there a bijection `f : ℤ × ℤ → ℤ` with `f_S = 0` for the three-point set
`S = {(0,0), (0,1), (1,0)}`?

Unfolding the convolution, `f_S (x, y) = f (x, y) + f (x, y - 1) + f (x - 1, y)`. The statement
below asserts that such a bijection exists (the expected answer is "yes").
-/

namespace OMA.S_mo_337003

theorem main :
    ∃ f : ℤ × ℤ → ℤ, Function.Bijective f ∧
      ∀ x y : ℤ, f (x, y) + f (x, y - 1) + f (x - 1, y) = 0 := by
  sorry

end OMA.S_mo_337003
