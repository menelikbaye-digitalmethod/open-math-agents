import OMAStatements.S_mo_62673
import Mathlib
open OMA.S_mo_62673
theorem OMA.solution : type_of% @OMA.S_mo_62673.main := by
  constructor
  · intro X F E _ _ _ _ _ _ n
    constructor
    · intro s
      exact ⟨FiberBundle.pullback s⟩
    · intro c
      let inclusion : C(↥(imageSupport c), X) := ⟨Subtype.val, continuous_subtype_val⟩
      exact ⟨FiberBundle.pullback inclusion⟩
  · intro X _ x
    let s2 : Simplex X 2 := ContinuousMap.const _ x
    let s1 : Simplex X 1 := ContinuousMap.const _ x
    have hc (n : ℕ) (i : Fin (n+2)) :
        (ContinuousMap.const (↥(stdSimplex ℝ (Fin (n+2)))) x).comp
          ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩ =
        ContinuousMap.const (↥(stdSimplex ℝ (Fin (n+1)))) x := by
      ext t
      rfl
    have h2 : boundary 1 (Finsupp.single s2 1) = Finsupp.single s1 1 := by
      simp [boundary, s2, s1, hc, Fin.sum_univ_succ]
    have h1 : boundary 0 (Finsupp.single s1 1) = 0 := by
      simp [boundary, s1, hc, Fin.sum_univ_succ]
    refine ⟨Finsupp.single s2 1, ?_, ?_, ?_⟩
    · rw [h2, h1]
    · rw [h2]
      refine ⟨s1, ?_, ?_⟩
      · simp
      · have ht : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) ∈ stdSimplex ℝ (Fin 2) := by
          constructor
          · intro i
            change 0 ≤ (if i = 0 then (1 : ℝ) else 0)
            split_ifs <;> norm_num
          · simp
        exact ⟨⟨_, ht⟩, rfl⟩
    · ext y
      simp [imageSupport]
