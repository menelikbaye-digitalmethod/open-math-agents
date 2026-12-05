import OMAStatements.S_mo_337397

namespace OMA.P337397
open OMA.S_mo_337397 Polynomial
noncomputable def A : Matrix (Fin 1) (Fin 2) ℤ[X] := fun _ j => if j = 0 then 2 else X
theorem row_gen : GeneratedBy (rowSpace A) 1 :=
  ⟨fun i => fun j => A i j, rfl⟩
theorem col_not_gen : ¬ GeneratedBy (colSpace A) 1 := by
  rintro ⟨s, hs⟩
  rw [show Set.range s = {s 0} from Set.range_unique] at hs
  have hcol (j : Fin 2) : (fun i : Fin 1 => A i j) ∈ Submodule.span ℤ[X] {s 0} := by
    rw [hs]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hcol 0)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hcol 1)
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ[X]).mp
    (by rw [← hs]; exact Submodule.mem_span_singleton_self _ : s 0 ∈ colSpace A)
  have hc0 : c * s 0 0 = 2 := by simpa [A] using congrFun hc 0
  have hd0 : d * s 0 0 = X := by simpa [A] using congrFun hd 0
  have he0 : e 0 * 2 + e 1 * X = s 0 0 := by simpa [A, Fin.sum_univ_two] using congrFun he 0
  set p := s 0 0
  have hp0 : p.eval 0 = 2 * (e 0).eval 0 := by rw [← he0]; simp; ring
  have hc00 : c.eval 0 * p.eval 0 = 2 := by simpa using congrArg (eval 0) hc0
  have hdz : d.eval 0 = 0 := (mul_eq_zero.1 (by simpa using congrArg (eval 0) hd0 : d.eval 0 * p.eval 0 = 0)).resolve_right
    fun h => by simp [h] at hc00
  obtain ⟨f, rfl⟩ : X ∣ d := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  have hfp0 : f.eval 0 * p.eval 0 = 1 := by
    simpa using congrArg (eval 0) (mul_left_cancel₀ X_ne_zero (by rw [mul_one, ← mul_assoc]; exact hd0) : f * p = 1)
  rw [hp0] at hfp0
  have : (2 : ℤ) * (f.eval 0 * (e 0).eval 0) = 1 := by rw [← hfp0]; ring
  omega
end OMA.P337397
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337397.main) := fun h =>
  OMA.P337397.col_not_gen ((h _ 1 2 OMA.P337397.A 1).mp OMA.P337397.row_gen)
