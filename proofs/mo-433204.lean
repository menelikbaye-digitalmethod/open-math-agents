import OMAStatements.S_mo_433204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433204.main := by
  classical
  intro X P _
  constructor
  · intro h x
    obtain ⟨n, ⟨e⟩⟩ := h x
    let b (i : Fin n) := e.symm (Pi.single i 1)
    have H (m : Fin n → ℕ) : e (∑ i, m i • b i) = m := by
      rw [map_sum]
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [b]
      · intro i _ hij
        simp [b, Pi.single_eq_of_ne (Ne.symm hij)]
      · simp
    refine ⟨n, b, fun a => ⟨e a, e.injective (H _), ?_⟩⟩
    intro m hm
    exact (H m).symm.trans (congrArg e hm)
  · intro h x
    obtain ⟨k, b, hb⟩ := h x
    let F : (Fin k → ℕ) →+ P x :=
      { toFun := fun m => ∑ i, m i • b i
        map_zero' := by simp
        map_add' := by intro m n; simp [add_nsmul, Finset.sum_add_distrib] }
    have hF : Function.Bijective F := by
      constructor
      · intro m n hmn
        obtain ⟨w, _, hw⟩ := hb (F n)
        exact (hw m hmn).trans (hw n rfl).symm
      · intro a
        obtain ⟨w, hw, _⟩ := hb a
        exact ⟨w, hw⟩
    exact ⟨k, ⟨(AddEquiv.ofBijective F hF).symm⟩⟩
