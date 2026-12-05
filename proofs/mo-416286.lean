import OMAStatements.S_mo_416286
import Mathlib
open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_416286.main := by
  intro X Y A B _ _ _ _ _ _ _ _ f hf i j hi hdi hj hdj
  let g : X → A × B := fun x => (i x, j (f x))
  let K := closure (range g)
  have hg : Continuous g := hi.continuous.prodMk (hj.continuous.comp hf)
  let e : X → K := fun x => ⟨g x, subset_closure (mem_range_self x)⟩
  have he : Continuous e := hg.subtype_mk _
  have hp : Continuous (fun z : K => z.val.1) := continuous_subtype_val.fst
  have hq : Continuous (fun z : K => z.val.2) := continuous_subtype_val.snd
  have hc : IsCompact K := isClosed_closure.isCompact
  refine ⟨K, hc, e, ?_, ?_, hp, ?_, hq, fun x => ⟨rfl, rfl⟩⟩
  · exact hi.of_comp (f := e) (g := fun z : K => z.val.1) he hp
  · intro z
    rw [closure_subtype]
    have hr : Subtype.val '' range e = range g := by
      ext w
      constructor
      · rintro ⟨v, ⟨x, rfl⟩, rfl⟩
        exact mem_range_self x
      · rintro ⟨x, rfl⟩
        exact ⟨e x, mem_range_self x, rfl⟩
    change z.val ∈ closure (Subtype.val '' range e)
    rw [hr]
    exact z.property
  · intro a
    have hclosed : IsClosed (Prod.fst '' K) := (hc.image continuous_fst).isClosed
    have hr : range i ⊆ Prod.fst '' K := by
      rintro _ ⟨x, rfl⟩
      exact ⟨g x, (e x).property, rfl⟩
    obtain ⟨z, hz, rfl⟩ := closure_minimal hr hclosed (hdi a)
    exact ⟨⟨z, hz⟩, rfl⟩
