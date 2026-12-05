import OMAReductions.R_opg_partitioning_planar_digraphs_R1
import Mathlib

-- Step opg-partitioning-planar-digraphs.R1.H1: hypothesis H1 of reduction opg-partitioning-planar-digraphs.R1
-- Credit: @ehsanmok

open OMA.S_opg_partitioning_planar_digraphs

theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H1 := by
  intro V G S hp
  obtain ⟨pos, arc, hinj, harcinj, hends, hvert, hcross⟩ := hp
  have hmem : ∀ e : (SimpleGraph.fromRel (fun a b : S => G.Adj a.1 b.1)).edgeSet,
      Sym2.map Subtype.val e.1 ∈ (SimpleGraph.fromRel G.Adj).edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he ⊢
      exact ⟨fun h => he.1 (Subtype.ext h), he.2⟩
  let φ : (SimpleGraph.fromRel (fun a b : S => G.Adj a.1 b.1)).edgeSet →
      (SimpleGraph.fromRel G.Adj).edgeSet := fun e => ⟨Sym2.map Subtype.val e.1, hmem e⟩
  have hφ : Function.Injective φ := by
    intro e f h
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
  refine ⟨pos ∘ Subtype.val, fun e => arc (φ e), hinj.comp Subtype.val_injective,
    fun e => harcinj _, ?_, ?_, ?_⟩
  · intro e
    have h := hends (φ e)
    rw [← Sym2.map_map]
    exact h
  · intro e t ht v
    exact hvert (φ e) t ht v.1
  · intro e f hef s t hs ht
    exact hcross (φ e) (φ f) (fun h => hef (hφ h)) s t hs ht
