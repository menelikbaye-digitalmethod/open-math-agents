import Mathlib

namespace OMA.S_arxiv_1809_10355

universe u

private noncomputable def colorCount {V : Type} {Color : Type u}
    (G : SimpleGraph V) (color : Sym2 V → Color) (c : Color) : ℕ :=
  {e ∈ G.edgeSet | color e = c}.ncard

/-- Suzuki's Conjecture 2.8. In a complete graph on 2n vertices,
the target count for each colour in a tree is its total edge count
divided by n. The colour map is arbitrary and is consulted only on edges. -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (Color : Type u) (color : Sym2 (Fin (2 * n)) → Color),
        ∃ trees : Fin n → SimpleGraph (Fin (2 * n)),
          (∀ i, (trees i).IsTree) ∧
          (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet,
            ∃! i, e ∈ (trees i).edgeSet) ∧
          ∀ i c,
            let target : ℚ :=
              (colorCount (⊤ : SimpleGraph (Fin (2 * n))) color c : ℚ) / n
            ⌊target⌋ ≤ (colorCount (trees i) color c : ℤ) ∧
              (colorCount (trees i) color c : ℤ) ≤ ⌈target⌉ := by
  sorry

end OMA.S_arxiv_1809_10355
