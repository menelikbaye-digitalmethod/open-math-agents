import OMAStatements.S_mo_369074
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_369074.main := by
  intro X _ _ _
  constructor
  · intro h F hF
    refine ⟨ConnectedComponents F, inferInstance, inferInstance, ⟨_, ConnectedComponents.continuous_coe⟩, ConnectedComponents.surjective_coe, ?_⟩
    intro d
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
    have e : ((fun y : F => (y : ConnectedComponents F)) ⁻¹' {↑x}) = connectedComponent x := Set.ext fun _ => ConnectedComponents.coe_eq_coe'
    change IsPathConnected (Subtype.val '' ((fun y : F => (y : ConnectedComponents F)) ⁻¹' {↑x}))
    rw [e]
    exact h _ (hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent) (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
  · intro h s hs hc
    obtain ⟨D, t, td, f, hf, hpc⟩ := h s hs
    haveI : ConnectedSpace s := isConnected_iff_connectedSpace.mp hc
    obtain ⟨x⟩ := (inferInstance : Nonempty s)
    have he : ∀ y, f y = f x := fun y => IsPreconnected.subsingleton (isPreconnected_range f.continuous) ⟨y,rfl⟩ ⟨x,rfl⟩
    have hu : f ⁻¹' {f x} = univ := by ext y; simp [he y]
    have hp := hpc (f x)
    simpa [hu] using hp
