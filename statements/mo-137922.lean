import Mathlib

namespace OMA.S_mo_137922

/-- The edge set of the undirected tour specified by a cyclic ordering of the vertices. -/
def cycleEdges (n : ℕ) (p : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image (fun i => s(p i, p (finRotate n i)))

/-- Tours are identified when they have the same undirected edges. -/
abbrev Tour (n : ℕ) := {s : Finset (Sym2 (Fin n)) // ∃ p, cycleEdges n p = s}

/-- TSP cost: sum one edge weight per undirected edge in the tour. -/
def cost {n : ℕ} (w : Sym2 (Fin n) → ℕ) (t : Tour n) : ℕ :=
  ∑ a ∈ t.val, w a

/-- Algorithm for Low Discrepancy Sequence of Hamilton Cycles in Complete Graphs.
Source: https://mathoverflow.net/questions/137922

For any fixed enumeration of all undirected Hamilton tours on at least four
vertices, if there is more than one tour, there is a TSP instance with weights in
`{1,2}` on which its last tour is uniquely optimal. A uniformly shuffled enumeration
(reindexed by `π.symm`, so the original last tour moves to `π (Fin.last m)`) has
probability `m/(m+1)` of encountering this optimum earlier, whereas the fixed
ordering never encounters it before the random one. The probability is stated
by counting outcomes in the uniform sample space of permutations. -/
theorem main :
    ∀ (n m : ℕ), 4 ≤ n → 1 ≤ m →
      ∀ e : Fin (m + 1) ≃ Tour n,
        ∃ w : Sym2 (Fin n) → ℕ,
          (∀ a, w a = 1 ∨ w a = 2) ∧
          (∀ i : Fin (m + 1), i ≠ Fin.last m →
            cost w (e (Fin.last m)) < cost w (e i)) ∧
          let earlier := Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
            π (Fin.last m) < Fin.last m)
          0 < earlier.card ∧
          (m + 1) * earlier.card = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
  sorry

end OMA.S_mo_137922
