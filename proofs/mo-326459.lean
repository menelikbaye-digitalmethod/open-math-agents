import OMAStatements.S_mo_326459
import Mathlib
open OMA.S_mo_326459
theorem OMA.solution : type_of% @OMA.S_mo_326459.main := by
  intro V U W _ _ _ d l J Z p hl hh hp a ha b hb c hc e he
  let F (g : DR d l a b c e) : Dol d l J a (b - d (p b)) c (e - d (p e)) :=
    ⟨(g.val.1 + p b - p e, g.val.2), by
      have hg := g.property.1
      have hk := g.property.2
      have h : d (p e) = d (p b) + d g.val.1 := congrArg (fun x => d (p x)) hk |>.trans (hp b hb g.val.1)
      have hd : d (g.val.1 + p b - p e) = 0 := by
        simp only [map_sub, map_add, h]
        abel
      constructor
      · change c = a + l g.val.2 + J (d (g.val.1 + p b - p e))
        rw [hd, map_zero, add_zero]
        exact hg
      · calc
          e - d (p e) = (b + d g.val.1) - (d (p b) + d g.val.1) := congrArg₂ (· - ·) hk h
          _ = b - d (p b) := by abel⟩
  have hF : ∀ g, (F g).val = (g.val.1 + p b - p e, g.val.2) := fun _ => rfl
  have hsur : Function.Surjective F := by
    intro y
    obtain ⟨hg,hk⟩ := y.property
    have hm₀ := Z.sub_mem hc (Z.add_mem ha (hl y.val.2))
    have heq : c - (a + l y.val.2) = J (d y.val.1) := calc
      _ = a + l y.val.2 + J (d y.val.1) - (a + l y.val.2) := congrArg (· - (a + l y.val.2)) hg
      _ = _ := by abel
    have hz := hh _ (heq ▸ hm₀)
    rw [hz,map_zero,add_zero] at hg
    refine ⟨⟨(y.val.1 + p e - p b, y.val.2), hg, ?_⟩, ?_⟩
    · change e = b + d (y.val.1 + p e - p b)
      simp only [map_sub,map_add,hz,zero_add]
      calc
        e = (e - d (p e)) + d (p e) := by abel
        _ = (b - d (p b)) + d (p e) := congrArg (· + d (p e)) hk
        _ = _ := by abel
    · apply Subtype.ext
      rw [hF]
      apply Prod.ext
      · change y.val.1 + p e - p b + p b - p e = y.val.1
        abel
      · rfl
  refine ⟨F, hF, ⟨?_, hsur⟩, ?_⟩
  · intro x y h
    have h' := congrArg Subtype.val h
    rw [hF x, hF y] at h'
    have hfst := congrArg (Prod.fst : V × U → V) h'
    have hsnd := congrArg (Prod.snd : V × U → U) h'
    apply Subtype.ext
    apply Prod.ext
    · simpa using hfst
    · exact hsnd
  · rintro ⟨y⟩
    obtain ⟨x, _⟩ := hsur y
    exact ⟨x⟩
