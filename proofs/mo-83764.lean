import OMAStatements.S_mo_83764
import Mathlib
open OMA.S_mo_83764
theorem OMA.solution : type_of% @OMA.S_mo_83764.main := by
  classical
  intro n m hn hm U V hU hV ψ φ hψ hφ hl hr hd he F
  constructor
  · rintro ⟨M, hM⟩ y hy z ⟨u, rfl⟩
    exact ⟨F y (M y u), ⟨M y u, rfl⟩, (hM y hy u).symm⟩
  · intro h
    let A := fun y => (fderiv ℝ ψ y).toLinearMap.comp (F y)
    have hf (y) (hy : y ∈ U) (u : Rn m) : ∃ w, A y w = F (ψ y) u := by
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h y hy (show F (ψ y) u ∈ LinearMap.range (F (ψ y)) from ⟨u, rfl⟩)
      exact ⟨w, hw⟩
    let b := Pi.basisFun ℝ (Fin m)
    let L := fun y (hy : y ∈ U) => b.constr ℝ (fun i => (hf y hy (b i)).choose)
    refine ⟨fun y => if hy : y ∈ U then L y hy else 0, ?_⟩
    intro y hy u
    simp only [dif_pos hy]
    have eq : (A y).comp (L y hy) = F (ψ y) := by
      apply b.ext
      intro i
      simpa [L] using (hf y hy (b i)).choose_spec
    exact (DFunLike.congr_fun eq u).symm
