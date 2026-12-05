import Mathlib

/-! Source: https://mathoverflow.net/questions/72411 -/

namespace OMA.S_mo_72411

/-- One labelled red-blue coloring corresponds to one simple red graph.
Its complement is the blue graph. -/
noncomputable def count (i j n : ℕ) : ℕ :=
  {G : SimpleGraph (Fin n) |
    (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
      (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)}.ncard

/-- An explicit bound on the total number of labelled colorings, summed
over all positive numbers of vertices. -/
theorem main : ∀ i j : ℕ,
    let R := (i + j).choose i
    (∀ n ≥ R, count i j n = 0) ∧
      (∑' n : ℕ, count i j (n + 1)) ≤
        ∑ n ∈ Finset.range (R - 1), 2 ^ (n + 1).choose 2 := by sorry

end OMA.S_mo_72411
