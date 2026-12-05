import OMAStatements.S_mo_503433
import Mathlib
open Set TopologicalSpace OMA.S_mo_503433
theorem OMA.solution : type_of% @OMA.S_mo_503433.main := by
  intro K hc hi
  haveI := isCompact_iff_compactSpace.mp hc.isCompact
  let _ : TopologicalSpace (S ≃ₜ S) := TopologicalSpace.induced (fun h : S ≃ₜ S => (⟨h,h.continuous⟩ : C(S,S))) inferInstance
  have eqv (h : S ≃ₜ S) (f : E K) : move h (record f) = record ⟨(⟨h,h.continuous⟩ : C(S,S)).comp f.1, h.isEmbedding.comp f.2⟩ := by
    funext c
    ext y
    simp [move, record, image_image]
  have cm : Continuous (fun p : (S ≃ₜ S) × (Compacts K → Compacts S) => move p.1 p.2) := by
    apply continuous_pi
    intro c
    unfold move
    have HH : Continuous (fun h : S ≃ₜ S => (⟨h,h.continuous⟩ : C(S,S))) := continuous_induced_dom
    have HH' : Continuous (fun p : ((S ≃ₜ S) × (Compacts K → Compacts S)) × S => p.1.1 p.2) := (HH.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
    fun_prop
  refine ⟨?_, isClosed_closure.isCompact, inferInstance, cm, ?_, eqv⟩
  · constructor
    · constructor
      apply le_antisymm
      · apply Continuous.le_induced
        apply continuous_pi
        intro c
        unfold record
        fun_prop
      · change induced Subtype.val ContinuousMap.compactOpen ≥ _
        rw [ContinuousMap.compactOpen_eq, induced_generateFrom_eq]
        apply le_generateFrom_iff_subset_isOpen.mpr
        rintro _ ⟨_, ⟨C, hC, U, hU, rfl⟩, rfl⟩
        apply isOpen_induced_iff.mpr
        refine ⟨{z | (z (⟨C,hC⟩ : Compacts K) : Set S) ⊆ U}, ?_, ?_⟩
        · let V : Set (Compacts S) := {q | (q : Set S) ⊆ U}
          change IsOpen ((fun z : Compacts K → Compacts S => z (⟨C,hC⟩ : Compacts K)) ⁻¹' V)
          apply IsOpen.preimage (continuous_apply _)
          change IsOpen {q : Compacts S | (q : Set S) ⊆ U}
          have hU' : IsOpen U := hU
          aesop
          refine ⟨{q : Set S | q ⊆ U}, ?_, rfl⟩
          apply GenerateOpen.basic
          first | exact Or.inl ⟨U,hU',rfl⟩ | exact Or.inr ⟨U,hU',rfl⟩
        · ext f
          change (f.1 '' C ⊆ U) ↔ MapsTo f.1 C U
          exact image_subset_iff
    · intro f g e
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      have q := congrFun e (⟨{x}, isCompact_singleton⟩ : Compacts K)
      simpa [record, Compacts.ext_iff] using q
  · intro h
    apply MapsTo.closure _ (cm.comp (continuous_const.prodMk continuous_id))
    rintro _ ⟨f,rfl⟩
    exact ⟨_, (eqv h f).symm⟩
