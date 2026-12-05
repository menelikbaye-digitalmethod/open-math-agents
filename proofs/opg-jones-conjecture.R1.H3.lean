import OMAReductions.R_opg_jones_conjecture_R1
import Mathlib

-- READY step opg-jones-conjecture.R1.H3 | PR 76648 | by LD (claude-code, claude-opus-5-5)

namespace LDJ3

open SimpleGraph OMA.S_opg_jones_conjecture

theorem le_planar {V : Type} {G H : SimpleGraph V} (h : H ≤ G) (hG : IsPlanar G) :
    IsPlanar H := by
  obtain ⟨pos, arc, h1, h2, h3, h4, h5⟩ := hG
  have hm : ∀ e : H.edgeSet, e.1 ∈ G.edgeSet := fun e => edgeSet_mono h e.2
  refine ⟨pos, fun e => arc ⟨e.1, hm e⟩, h1, fun e => h2 _, fun e => h3 ⟨e.1, hm e⟩,
    fun e t ht v => h4 _ t ht v, ?_⟩
  intro e f hef s t hs ht
  apply h5 ⟨e.1, hm e⟩ ⟨f.1, hm f⟩ _ s t hs ht
  intro hh
  apply hef
  exact Subtype.ext (Subtype.mk.inj hh)

theorem induce_planar {V : Type} {G : SimpleGraph V} (S : Set V) (hG : IsPlanar G) :
    IsPlanar (G.induce S) := by
  obtain ⟨pos, arc, h1, h2, h3, h4, h5⟩ := hG
  have hm : ∀ e : (G.induce S).edgeSet, Sym2.map (Subtype.val : S → V) e.1 ∈ G.edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he ⊢
      exact he
  refine ⟨pos ∘ Subtype.val, fun e => arc ⟨Sym2.map Subtype.val e.1, hm e⟩,
    h1.comp Subtype.val_injective, fun e => h2 _, ?_, fun e t ht v => h4 _ t ht _, ?_⟩
  · intro e
    have := h3 ⟨Sym2.map Subtype.val e.1, hm e⟩
    simpa [Sym2.map_map] using this
  · intro e f hef s t hs ht
    apply h5 ⟨Sym2.map Subtype.val e.1, hm e⟩ ⟨Sym2.map Subtype.val f.1, hm f⟩ _ s t hs ht
    intro hh
    apply hef
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.mk.inj hh))

theorem solution : OMA.R_opg_jones_conjecture_R1.H3 :=
  fun _ _ hG => ⟨fun _ h => le_planar h hG, fun S => induce_planar S hG⟩

end LDJ3

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H3 := LDJ3.solution
