import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Set.Card

/-!
# On dyadic cubes

Source: https://mathoverflow.net/questions/129276.
Credit: @yhay81

The question (after Exercise 1.1.14 of Tao's "An introduction to measure theory") calls a
dyadic cube of sidelength `2^{-n}` a half-open box
`[i_1/2^n, (i_1+1)/2^n) × ⋯ × [i_d/2^n, (i_d+1)/2^n)` with integers `n, i_1, ..., i_d`. For a
bounded set `E`, `𝓔^⋆(E, 2^{-n})` is the number of such cubes that meet `E`, `𝓔_⋆(E, 2^{-n})`
the number of them contained in `E`, and `f(n) = 𝓔^⋆(E, 2^{-n}) - 𝓔_⋆(E, 2^{-n})`.

The question asks in general how `f(n)` behaves. Its one precise claim is the example
`E = [0, π]` (in dimension `d = 1`, where the cubes are the intervals `[i/2^n, (i+1)/2^n)`):
then `f(n) = 1` for every `n`. That claim is stated here, for every integer `n`.

Not stated here: the general question about the behaviour of `f(n)` for other sets, such as
the unit disk in the plane, and the Jordan measurability criterion quoted from the exercise.
-/

namespace OMA.S_mo_129276

/-- For `E = [0, π] ⊆ ℝ` and every integer `n`, the number of dyadic intervals
`[i/2^n, (i+1)/2^n)` meeting `E` exceeds the number of those contained in `E` by exactly `1`. -/
theorem main : ∀ n : ℤ,
    (({i : ℤ | (Set.Ico ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n) ∩
        Set.Icc 0 Real.pi).Nonempty}.ncard : ℤ) -
      ({i : ℤ | Set.Ico ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n) ⊆
        Set.Icc 0 Real.pi}.ncard : ℤ)) = 1 := by
  sorry

end OMA.S_mo_129276
