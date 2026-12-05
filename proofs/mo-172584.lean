import OMAStatements.S_mo_172584
import Mathlib
open Filter Topology OMA.S_mo_172584
private theorem denseInc (m : ℕ) : DenseRange (@inc m) := by
  exact DenseRange.piMap (fun _ => Rat.denseRange_cast)
private theorem extData {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y]
    (a : A → X) (b : A → Y) (da : DenseRange a)
    (h : ∀ x, ∃ y, Tendsto b (comap a (𝓝 x)) (𝓝 y)) :
    ∃ F : X → Y, Continuous F ∧ ∀ q, F (a q) = b q := by
  let t : TopologicalSpace A := TopologicalSpace.induced a inferInstance
  have di : IsDenseInducing a := ⟨⟨rfl⟩, da⟩
  have hc := di.continuous_extend h
  have hb : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨y,hy⟩ := h (a q)
    rw [← di.isInducing.nhds_eq_comap] at hy
    have ey : b q = y := tendsto_nhds_unique (tendsto_pure_nhds b q) (hy.mono_left (pure_le_nhds q))
    rw [← ey] at hy
    exact hy
  exact ⟨_,hc,di.extend_eq hb⟩
theorem OMA.solution : type_of% @OMA.S_mo_172584.main := by
  intro n k D hc inst f
  have da := denseInc (n+k)
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g ∘ inc, g.surjective.denseRange.comp da g.continuous, ?_, ?_, ?_⟩
    · intro x
      exact ⟨g x, g.continuous.continuousAt.tendsto.comp tendsto_comap⟩
    · intro y
      refine ⟨g.symm y, ?_⟩
      simpa [Function.comp_def] using (g.symm.continuous.continuousAt (x := y)).tendsto.comp (tendsto_comap (f := g ∘ inc))
    · intro x
      rw [← hg x]
      exact g.continuous.continuousAt.tendsto.comp tendsto_comap
  · rintro ⟨b,db,h1,h2,h3⟩
    obtain ⟨F,cF,eF⟩ := extData inc b da h1
    obtain ⟨G,cG,eG⟩ := extData b inc db h2
    have l : Function.LeftInverse G F := fun x => da.induction_on x (isClosed_eq (cG.comp cF) continuous_id) (fun q => by simp only [eF,eG])
    have r : Function.RightInverse G F := fun x => db.induction_on x (isClosed_eq (cF.comp cG) continuous_id) (fun q => by simp only [eF,eG])
    refine ⟨⟨⟨F,G,l,r⟩,cF,cG⟩, ?_⟩
    intro x
    change F x = _
    have : NeBot (comap (@inc (n+k)) (𝓝 (x : Space (n+k)))) := comap_neBot_iff.mpr (fun _ hs => da.mem_nhds hs)
    apply tendsto_nhds_unique _ (h3 x)
    simpa only [Function.comp_def,eF] using (cF.continuousAt (x := (x : Space (n+k)))).tendsto.comp (tendsto_comap (f := @inc (n+k)))
