import Mathlib

/-!
# Counting fixed-size induced subgraphs with an odd number of edges

Source: https://mathoverflow.net/questions/12310/counting-subgraphs-of-bipartite-graphs
Counting argument: Fiktor, MathOverflow answer 40954
Credit: @marcusbuffett
-/

namespace OMA.S_mo_12310

open Finset Polynomial

def degreeInto {L R : Type} (adj : L → R → Bool) (S : Finset L) (j : R) : ℕ :=
  (S.filter fun i => adj i j).card

def oddColumns {L R : Type} [Fintype R] (adj : L → R → Bool) (S : Finset L) : Finset R :=
  univ.filter fun j => degreeInto adj S j % 2 = 1

def oddCount {L R : Type} [Fintype R] (adj : L → R → Bool) (S : Finset L) (k : ℕ) : ℕ :=
  ((univ : Finset R).powersetCard k |>.filter
    fun T => (∑ j ∈ T, degreeInto adj S j) % 2 = 1).card

/-- Count the odd-edge induced subgraphs by enumerating subsets of only
one side. The term for a subset uses the numbers of vertices on the other
side with odd and even degree into that subset. The formula applies to
finite square-grid graphs. -/
theorem main :
    ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]
      (adj : L → R → Bool) (m : ℕ),
      2 * (∑ S ∈ (univ : Finset L).powerset.filter (fun S => S.card ≤ m),
        (oddCount adj S (m - S.card) : ℤ)) =
      ∑ S ∈ (univ : Finset L).powerset.filter (fun S => S.card ≤ m),
        let o := (oddColumns adj S).card
        let k := m - S.card
        (Nat.choose (Fintype.card R) k : ℤ) -
          coeff (((1 - X) ^ o * (1 + X) ^ (Fintype.card R - o)) : ℤ[X]) k := by
  sorry

end OMA.S_mo_12310
