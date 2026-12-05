import Mathlib

/-!
# The null dense G-delta set built from an enumeration of the rationals

Source: https://mathoverflow.net/questions/429948

The question: Let {q_i} be a list of all rationals, U_{i,n} be an open interval centered at q_i
with length of 2^{-i}/n. Then open set ⋃_i U_{i,n} has the length of 1/n and contains all
rationals. The G_δ set G = ⋂_n ⋃_i U_{i,n} has measure 0. From above, we know that G - ℚ is a
G_δ null set and contains only irrationals. We can also prove that it is dense [by the Baire
category theorem]. Then what kind of points are in G - ℚ?

The final request (describe the points of G - ℚ) is informal. `main` states the concrete claims
made in the question: for every list `q` of all rationals, the set `G` is a G_δ set of Lebesgue
measure zero, and `G` minus the rationals is dense in ℝ. (`G` minus the rationals is then
automatically a null set containing only irrationals; it is G_δ as the intersection of `G` with the
G_δ set of irrationals.) A disproof would exhibit a list for which one of these fails.

Formalization notes:
* A list of all rationals `q_1, q_2, ...` is a surjective sequence `q : ℕ → ℚ`, indexed from `0`:
  the source index `i ≥ 1` corresponds to `q (i - 1)`. The interval `U_{i,n}` of length
  `2^{-i}/n` centered at `q_i` is therefore the open interval centered at `q i` of radius
  `1 / (2 ^ (i + 2) * n)` (length `2^{-(i+1)}/n`), so that the total length is `1/n` as stated.
* The source index `n ≥ 1` is written `n + 1` with `n : ℕ`, so `n = 0` (division by zero) never
  occurs.
* Lebesgue measure is `MeasureTheory.volume` on `ℝ`; G_δ is `IsGδ`; the rationals inside `ℝ` are
  the range of the cast `ℚ → ℝ`.
-/

namespace OMA.S_mo_429948

open MeasureTheory

theorem main : ∀ q : ℕ → ℚ, Function.Surjective q →
    let G : Set ℝ := ⋂ n : ℕ, ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
    IsGδ G ∧ volume G = 0 ∧ Dense (G \ Set.range ((↑) : ℚ → ℝ)) := by
  sorry

end OMA.S_mo_429948
