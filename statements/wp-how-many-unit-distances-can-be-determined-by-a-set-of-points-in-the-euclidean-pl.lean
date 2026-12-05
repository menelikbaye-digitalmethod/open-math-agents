import Mathlib

/-!
# How many unit distances can be determined by a set of points in the Euclidean plane?

Source: https://en.wikipedia.org/wiki/Unit_distance_graph#Number_of_edges
Credit: @jarrettbranch

Wikipedia (Unit distance graph, *Number of edges*): Erdős (1946) posed the problem of estimating
how many pairs of points in a set of `n` points could be at unit distance from each other. Let
this number be `g(n)`. Erdős showed `g(n) > n^{1 + c / log log n}` for some constant `c > 0`, and
`g(n) < n^{3/2}`, and *Erdős conjectured that, for any ε > 0, g(n) = O(n^{1+ε})*. The best known
upper bound is `g(n) ≤ (29 n^4 / 4)^{1/3}`.

`main` is Erdős's conjecture as Wikipedia states it.

Conventions:
* Points live in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. A configuration is a `Finset` of
  `n` distinct points. `unitPairs P` counts unordered pairs `{p, q} ⊆ P` with `dist p q = 1`. Each
  such pair occurs exactly twice among the ordered pairs of `P.offDiag`, so the division by 2 is
  exact.
* `g n` is the maximum of `unitPairs P` over all `n`-point configurations. The set of values is
  bounded by `n^2`, so `sSup` is the maximum.
* `g(n) = O(n^{1+ε})` is stated as: there is `C` with `g n ≤ C * n^(1+ε)` for every `n`. This is
  equivalent to the big-O statement, since `g n` is finite for each `n` and `n^(1+ε) ≥ 1` for
  `n ≥ 1` (and `g 0 = 0`).

Note for provers: formal-conjectures (Erdős Problem 90) records that this conjecture was disproved
in May 2026 (W. Sawin, arXiv:2605.20579, `g(n) ≥ n^{1.014114} / C` for infinitely many `n`; Alon,
Bloom, Gowers, Litt, Sawin, Shankar, Tsimerman, Wang and Matchett Wood, arXiv:2605.20695). The
statement here is the conjecture as the source gives it, so the expected submission is an
`OMA.disproof`.
-/

namespace OMA.S_wp_how_many_unit_distances_can_be_determined_by_a_set_of_points_in_the_euclidean_pl

/-- The number of unordered pairs of points of `P` at distance exactly `1`. -/
noncomputable def unitPairs (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (P.offDiag.filter (fun x => dist x.1 x.2 = 1)).card / 2

/-- `g n`: the maximum number of unit distances determined by `n` points in the plane. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {k | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ unitPairs P = k}

/-- Erdős's unit distance conjecture, as stated on Wikipedia: for every `ε > 0`,
`g(n) = O(n^{1+ε})`. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, (g n : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  sorry

end OMA.S_wp_how_many_unit_distances_can_be_determined_by_a_set_of_points_in_the_euclidean_pl
