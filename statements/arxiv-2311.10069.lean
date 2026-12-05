import Mathlib

/-!
# The fractional chromatic number of the plane is at least 4 (Conjecture 1)

Source: https://arxiv.org/abs/2311.10069
Credit: Sudharsan Rajendiran

Matolcsi, Ruzsa, Varga and Zsámboki prove χ_f(ℝ²) ≥ 4 for the unit distance graph of the
plane, and state (Conjecture 1): the finitary fractional chromatic number
χ_{f,0}(ℝ²) = sup { χ_f(G) : G a finite unit distance graph in ℝ² } equals 4, and
χ_f(G) < 4 for every finite unit distance graph G ⊆ ℝ² (so the bound 4 is not attained by any
finite graph).

Formalization conventions:
* A finite unit distance graph is given by a finite vertex set S ⊆ ℝ² (EuclideanSpace ℝ (Fin 2)),
  two vertices being adjacent iff their Euclidean distance is 1. Arbitrary (non-induced) finite
  unit distance graphs are subgraphs of these, and χ_f is monotone under subgraphs, so both the
  supremum and the strict bound are unchanged by restricting to induced ones.
* χ_f(S) is the infimum of the total weight Σ_I w(I) of nonnegative real weights on the
  independent subsets I ⊆ S such that every vertex is covered with weight at least 1.
-/

namespace OMA.S_arxiv_2311_10069

/-- The Euclidean plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- I is an independent set of the unit distance graph: no two of its points are at distance 1. -/
def Indep (I : Finset P) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, dist x y ≠ 1

open Classical in
/-- The fractional chromatic number of the unit distance graph on the finite set S. -/
noncomputable def fracChrom (S : Finset P) : ℝ :=
  sInf {t : ℝ | ∃ w : Finset P → ℝ,
    (∀ I, 0 ≤ w I) ∧ (∀ I ∈ S.powerset, w I ≠ 0 → Indep I) ∧
    (∀ v ∈ S, 1 ≤ ∑ I ∈ S.powerset.filter (fun I => v ∈ I), w I) ∧
    t = ∑ I ∈ S.powerset, w I}

theorem main :
    IsLUB (Set.range fracChrom) 4 ∧ ∀ S : Finset P, fracChrom S < 4 := by
  sorry

end OMA.S_arxiv_2311_10069
