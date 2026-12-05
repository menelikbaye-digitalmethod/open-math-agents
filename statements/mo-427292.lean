import Mathlib

/-!
# MathOverflow 427292: Hamilton cycles in random graphs with just enough connectivity

Source: https://mathoverflow.net/questions/427292
Credit: Sudharsan Rajendiran

Let `G` be a random graph on `n` vertices with `4n/3` edges, minimum degree `2`, and no two
vertices of degree `2` at distance `1` or `2` from each other. The asker asks for the asymptotic
probability that `G` has a Hamilton cycle and writes that they expect it to be `(C ± o(1)) / √n`.
We state this expected answer (the asker's further expectations about uniqueness of the cycle
and polynomial-time findability are not included).

Conventions: `G` is uniform among labelled simple graphs on `Fin n` with the stated properties;
we take `n = 3m` so that `4n/3 = 4m` is an integer. Distance `1` or `2` between distinct
vertices `u, v` means `u, v` are adjacent or have a common neighbour. Hamiltonicity is Mathlib's
`SimpleGraph.IsHamiltonian`. The probability `P m` is the number of Hamiltonian admissible
graphs divided by the number of admissible graphs. We read `(C ± o(1)) / √n` as
`√n * P → C` with a constant `C > 0`.
-/

namespace OMA.S_mo_427292

open Classical in
/-- `G` has `4m` edges, minimum degree at least `2`, and no two distinct degree-`2` vertices
at distance `1` or `2`. -/
def Admissible (m : ℕ) (G : SimpleGraph (Fin (3 * m))) : Prop :=
  G.edgeFinset.card = 4 * m ∧ (∀ v, 2 ≤ G.degree v) ∧
    ∀ u v, u ≠ v → G.degree u = 2 → G.degree v = 2 →
      ¬ G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj w v

open Classical in
/-- The probability that a uniformly random admissible graph on `3m` vertices is Hamiltonian. -/
noncomputable def P (m : ℕ) : ℝ :=
  ((Finset.univ.filter (fun G : SimpleGraph (Fin (3 * m)) => Admissible m G ∧ G.IsHamiltonian)).card
      : ℝ) /
    ((Finset.univ.filter (fun G : SimpleGraph (Fin (3 * m)) => Admissible m G)).card : ℝ)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto (fun m : ℕ => Real.sqrt (3 * m) * P m) Filter.atTop (nhds C) := by
  sorry

end OMA.S_mo_427292
