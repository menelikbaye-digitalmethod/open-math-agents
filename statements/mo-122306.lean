import Mathlib

/-!
# Unit balls in the periodic unit cube: N(5) = 2, N(6) = 4, N(7) = 8

Source: https://mathoverflow.net/questions/122306
Credit: @t1c1

The question asks for the maximum number N(d) of points of the torus R^d / Z^d pairwise at
distance at least 1, where the distance of [x] and [y] is the minimum distance between Z^d + x and
Z^d + y (centres of balls of diameter 1 with disjoint interiors in the periodic unit cube). It
records N(d) = 1 for d < 4 and N(4) = 2, and asks how N(d) compares with floor(2^d delta(d)),
whose values for d = 5, 6, 7 are 2, 4, 8. This file states N(5) = 2, N(6) = 4 and N(7) = 8.

Conventions: a torus point is represented by a point of `Fin d → ℝ`. `Sep x y` says that every
translate `x - y - k`, with `k` an integer vector, has squared Euclidean length at least 1, which is
torus distance at least 1. `Fits d n` says some `n` representatives are pairwise `Sep`; such
representatives are automatically distinct points of the torus.
-/

namespace OMA.S_mo_122306

/-- Two points of `ℝ^d` represent classes of the torus `ℝ^d / ℤ^d` at distance at least `1`:
for every integer vector `k`, the squared Euclidean length of `x - y - k` is at least `1`. -/
def Sep {d : ℕ} (x y : Fin d → ℝ) : Prop :=
  ∀ k : Fin d → ℤ, 1 ≤ ∑ i, (x i - y i - k i) ^ 2

/-- `n` balls of diameter `1` with disjoint interiors can be centred in the periodic unit cube of
dimension `d`: some `n` points of `ℝ^d` are pairwise at torus distance at least `1`. -/
def Fits (d n : ℕ) : Prop :=
  ∃ S : Finset (Fin d → ℝ), S.card = n ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Sep x y

theorem main : IsGreatest {n | Fits 5 n} 2 ∧ IsGreatest {n | Fits 6 n} 4 ∧
    IsGreatest {n | Fits 7 n} 8 := by
  sorry

end OMA.S_mo_122306
