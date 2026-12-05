import OMAStatements.S_mo_237681
import Mathlib
open OMA.S_mo_237681
private def b : Tensor := fun i j => if (i,j)=(2,3) then e 5 else if (i,j)=(2,4) then e 0 else if (i,j)=(2,5) then e 3 else if (i,j)=(3,4) then e 2 else if (i,j)=(3,5) then e 4 else if (i,j)=(4,5) then e 1 else 0
private noncomputable def a : Tensor := fun i j => b i j - b j i
private theorem hl (u v : V) : lin a u v = 0 := by
  ext k
  simp +decide [lin, bracket, e, Fin.sum_univ_succ, a, b]
theorem OMA.solution : type_of% @OMA.S_mo_237681.main := by
  refine ⟨a, (by intro i j; simp [a]), ?_, ?_, (by simp +decide [a,b]), ?_⟩
  · intro j
    apply Finset.sum_eq_zero
    intro i _
    fin_cases i <;> fin_cases j <;> simp +decide [a,b,e]
  · apply top_unique
    intro z _
    let S := Submodule.span ℂ (Set.range (fun p : Fin 6 × Fin 6 => a p.1 p.2))
    have h (i j : Fin 6) : a i j ∈ S := Submodule.subset_span ⟨(i,j),rfl⟩
    have hh (i : Fin 6) : e i ∈ S := by
      fin_cases i
      all_goals first | simpa +decide [a,b] using h 2 4 | simpa +decide [a,b] using h 4 5 | simpa +decide [a,b] using h 3 4 | simpa +decide [a,b] using h 2 5 | simpa +decide [a,b] using h 3 5 | simpa +decide [a,b] using h 2 3
    have hz : z = ∑ i, z i • e i := by ext k; simp [e, Finset.sum_apply, mul_ite]
    rw [hz]
    exact S.sum_mem fun i _ => S.smul_mem _ (hh i)
  · refine ⟨e 2, e 3, ?_, ?_, ?_, ?_⟩
    · simp +decide [OMA.S_mo_237681.tail,e]
    · simp +decide [OMA.S_mo_237681.tail,e]
    · simp [hl, OMA.S_mo_237681.residual]
    · rintro ⟨u,v,_,_,H⟩
      have h5 := congrFun H 5
      simp +decide [hl, OMA.S_mo_237681.residual, OMA.S_mo_237681.bracket, e, a, b, Fin.sum_univ_succ] at h5
