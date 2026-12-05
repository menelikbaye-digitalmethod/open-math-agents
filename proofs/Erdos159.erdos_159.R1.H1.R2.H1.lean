import OMAReductions.R_Erdos159_erdos_159_R1_H1_R2
import Mathlib

/-!
# Step `Erdos159.erdos_159.R1.H1.R2.H1`

In a `C₄`-free graph two distinct vertices `a ≠ b` have at most one common neighbour: two
common neighbours `v ≠ w` give the cycle `a v b w`. Hence the sets of ordered pairs of
distinct neighbours of `v` inside `I` are pairwise disjoint subsets of `I.offDiag`, and the sum
of their sizes is at most `|I.offDiag|`.
-/

open scoped Classical

namespace OMAStepErdos159R1H1R2H1

theorem c4 {m : ℕ} (G : SimpleGraph (Fin m)) {a b v w : Fin m} (hva : G.Adj v a)
    (hvb : G.Adj v b) (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : a ≠ b) (hvw : v ≠ w) :
    (SimpleGraph.cycleGraph 4).IsContained G := by
  have hav : a ≠ v := (G.ne_of_adj hva).symm
  have hbv : b ≠ v := (G.ne_of_adj hvb).symm
  have haw : a ≠ w := (G.ne_of_adj hwa).symm
  have hbw : b ≠ w := (G.ne_of_adj hwb).symm
  let f : Fin 4 → Fin m := ![a, v, b, w]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> simp_all
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj'] at hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [f]; first | assumption | exact G.adj_symm ‹_›)

end OMAStepErdos159R1H1R2H1

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R2.H1 := by
  intro m G hG I T
  have hsub : T.biUnion (fun v => (I.filter (G.Adj v)).offDiag) ⊆ I.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨v, -, ⟨ha, -⟩, ⟨hb, -⟩, hne⟩ := hx
    exact ⟨ha, hb, hne⟩
  have hdisj : (T : Set (Fin m)).PairwiseDisjoint (fun v => (I.filter (G.Adj v)).offDiag) := by
    intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxv hxw
    simp only [Finset.mem_offDiag, Finset.mem_filter] at hxv hxw
    exact hG (OMAStepErdos159R1H1R2H1.c4 G hxv.1.2 hxv.2.1.2 hxw.1.2 hxw.2.1.2 hxv.2.2 hvw)
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub
