import OMAStatements.S_mo_391509
import Mathlib

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_391509.main := by
  intro X t cw hT hR hnc
  constructor
  · let e : X → (C(X, ℝ) → ℝ) := fun x f => f x
    refine ⟨e, IsInducing.isEmbedding ⟨le_antisymm ?_ ?_⟩⟩
    · exact continuous_iff_le_induced.mp (continuous_pi fun f => f.continuous)
    · intro s hs
      apply (@isOpen_iff_forall_mem_open X (TopologicalSpace.induced e Pi.topologicalSpace) s).mpr
      intro x hx
      obtain ⟨u, hu, hzero, hone⟩ := CompletelyRegularSpace.completely_regular x sᶜ hs.isClosed_compl (by simpa using hx)
      let f : C(X, ℝ) := ⟨fun y => (u y : ℝ), continuous_subtype_val.comp hu⟩
      let V : Set (C(X, ℝ) → ℝ) := {p | p f < 1}
      refine ⟨e ⁻¹' V, ?_, ⟨V, isOpen_lt (continuous_apply f) continuous_const, rfl⟩, ?_⟩
      · intro y hy
        by_contra h
        have hyone := hone h
        change (u y : ℝ) < 1 at hy
        change u y = 1 at hyone
        simp [hyone] at hy
      · change (u x : ℝ) < 1
        simp [hzero]
  · rintro n ⟨g, hg⟩
    exact hnc hg.secondCountableTopology
