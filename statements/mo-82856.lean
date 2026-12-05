import Mathlib

/-!
# Intersecting Hamming spheres: are at least `N` points covered `k` times?

Source: https://mathoverflow.net/questions/82856 (asked by Seva)

Consider a collection of `N` Hamming spheres of radius `1` in `𝔽₂ⁿ`, all centered at points of
even weight. The question asks to what extent the trivial lower bound on the number of points
covered by at least `k` spheres can be improved when `N` is reasonably large, say `N > 2^(n-2)`,
and asks: is it true, for instance, that the number of `k`-covered points is at least `N`?

Formalization notes:
* Points of `𝔽₂ⁿ` are functions `Fin n → Bool`; the weight is the number of `true` coordinates
  and the Hamming distance is the number of coordinates where two points differ.
* The unit sphere centered at `c` is the set of points at Hamming distance at most `1` from `c`.
* `main` is the affirmative claim, for all integers `n ≥ k ≥ 1` (as in the question) and every
  set `C` of even-weight centers with `|C| > 2^(n-2)`.
-/

namespace OMA.S_mo_82856

open Finset

/-- The Hamming weight of a point of `𝔽₂ⁿ`. -/
def wt {n : ℕ} (x : Fin n → Bool) : ℕ := #({i | x i = true} : Finset (Fin n))

/-- The Hamming distance between two points of `𝔽₂ⁿ`. -/
def dist {n : ℕ} (x y : Fin n → Bool) : ℕ := #({i | x i ≠ y i} : Finset (Fin n))

/-- The number of points covered by at least `k` of the unit spheres centered at points of `C`. -/
def kcov {n : ℕ} (k : ℕ) (C : Finset (Fin n → Bool)) : ℕ :=
  #({x | k ≤ #({c ∈ C | dist x c ≤ 1} : Finset (Fin n → Bool))} : Finset (Fin n → Bool))

/-- Any collection of more than `2^(n-2)` even-centered unit spheres covers at least as many
points `k` times as there are spheres. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ C : Finset (Fin n → Bool),
    (∀ c ∈ C, Even (wt c)) → 2 ^ (n - 2) < #C → #C ≤ kcov k C := by
  sorry

end OMA.S_mo_82856
