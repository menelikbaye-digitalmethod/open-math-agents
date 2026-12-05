import Mathlib

/-!
# For which sets of $(n, m, k)$ does there exist an edge-labelling (using $k$ labels) on $K_n$, such that every single-labelled subgraph is $K_m$?

Source: https://mathoverflow.net/questions/362036
Credit: @pankajarm

What is stated: the special case (16, 4, ?) that the asker names. For a number of days k, a
schedule for 16 people is a map f : Fin k → Fin 16 → Fin 4 giving each person's subgroup on each
day; it is valid when every subgroup on every day has exactly 4 people and every two distinct
people are in the same subgroup on exactly one day. The theorem says that a valid schedule on k
days exists if and only if k = 5.
Reading choices: the meetings formulation of the question is used (the asker calls it equivalent
to the edge-labelling one: the day on which two people meet is the label of their edge, and each
label class is a disjoint union of copies of K_4). People are Fin 16, days Fin k, the four
subgroups of a day are labelled by Fin 4. Exactly once is the unique-existence quantifier over days.
Asks left out: the general classification of all triples (n, m, k) (existence of resolvable
designs / affine planes), which is open in general; only the named case n = 16, m = 4 is stated.
How it is settled: proved in the proof file. Necessity of k = 5 is the count 15 = 3k of the
meetings of person 0; sufficiency is the explicit schedule given by the five parallel classes of
the affine plane over the field with four elements, checked by computation in the kernel.
-/

namespace OMA.S_mo_362036

theorem main : ∀ k : ℕ,
    (∃ f : Fin k → Fin 16 → Fin 4,
      (∀ d g, (Finset.univ.filter (fun p => f d p = g)).card = 4) ∧
      (∀ p q, p ≠ q → ∃! d, f d p = f d q)) ↔ k = 5 := by sorry

end OMA.S_mo_362036
