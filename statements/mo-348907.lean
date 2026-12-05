import Mathlib

/-!
# Sulanke's recurrence for generalized Narayana numbers, small cases

For `d ≥ 2`, `C(d, n)` is the set of lattice paths with unit steps `X_1, ..., X_d` from the origin
to `(n, ..., n)` staying in the region `0 ≤ x_1 ≤ x_2 ≤ ... ≤ x_d`; an ascent of a path is a pair
of consecutive steps `X_j X_l` with `j < l`, and `N(d, n, k)` is the number of paths in `C(d, n)`
with exactly `k` ascents. The question quotes Sulanke's recurrence
`C(n+d-1, d) N(d,n,k) = ∑_{h=0}^{d} C((d-1)(n-1)-k+h, h) C(n+k+d-h-1, d-h) N(d, n-1, k-h)`.

Paths are modelled as words in `Fin d` of length `d n` (every word enumerated explicitly), with the
region condition checked on every prefix. This file formalizes the recurrence only for the finite
cases `d = 2`, `2 ≤ n ≤ 5` and `d = 3`, `n = 2`, over all `0 ≤ k ≤ (d-1)(n-1)` (with
`N(d, n-1, k-h) = 0` for `h > k`). The question's actual ask (a bijective proof) and the general
recurrence are not formalized.

Source: https://mathoverflow.net/questions/348907
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_348907

/-- All words of length `m` over the alphabet `Fin d`. -/
def words (d : ℕ) (m : ℕ) : List (List (Fin d)) :=
  Nat.rec [[]] (fun _ ih => ih.flatMap fun l => (List.finRange d).map fun s => l ++ [s]) m

/-- The word is a lattice path from the origin to `(n, ..., n)` staying in `x_1 ≤ ... ≤ x_d`. -/
def isPath (d n : ℕ) (w : List (Fin d)) : Bool :=
  (List.range (w.length + 1)).all (fun m =>
    (List.finRange d).all fun j => (List.finRange d).all fun l =>
      !(decide (j ≤ l)) || decide ((w.take m).count j ≤ (w.take m).count l)) &&
  (List.finRange d).all fun j => w.count j == n

/-- Number of ascents `p_i p_{i+1} = X_j X_l` with `j < l`. -/
def asc {d : ℕ} (w : List (Fin d)) : ℕ :=
  (w.zip w.tail).countP fun p => decide (p.1 < p.2)

/-- `N(d, n, k)`: number of lattice paths in `C(d, n)` with exactly `k` ascents. -/
def N (d n k : ℕ) : ℕ :=
  ((words d (d * n)).filter fun w => isPath d n w && (asc w == k)).length

theorem main :
    (∀ n ∈ Finset.Icc 2 5, ∀ k ∈ Finset.range ((2 - 1) * (n - 1) + 1),
      (n + 2 - 1).choose 2 * N 2 n k =
        ∑ h ∈ Finset.range 3, ((2 - 1) * (n - 1) - k + h).choose h * (n + k + 2 - h - 1).choose (2 - h) *
          (if h ≤ k then N 2 (n - 1) (k - h) else 0)) ∧
    (∀ n ∈ Finset.Icc 2 2, ∀ k ∈ Finset.range ((3 - 1) * (n - 1) + 1),
      (n + 3 - 1).choose 3 * N 3 n k =
        ∑ h ∈ Finset.range 4, ((3 - 1) * (n - 1) - k + h).choose h * (n + k + 3 - h - 1).choose (3 - h) *
          (if h ≤ k then N 3 (n - 1) (k - h) else 0)) := by
  sorry

end OMA.S_mo_348907
