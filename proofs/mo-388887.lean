import OMAStatements.S_mo_388887
open OMA.S_mo_388887

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  have two (x : F) : 2 • x = 0 := by
    fin_cases x <;> decide
  have allzero (f : F →+ F) (hf : Realized f) : f = 0 := by
    obtain ⟨B, inst, i, q, hi, hq, hk, h⟩ := hf
    ext x
    obtain ⟨b, rfl⟩ := hq x
    have hb : 2 • b ∈ q.ker := by
      change q (2 • b) = 0
      rw [map_nsmul, two]
    rw [hk] at hb
    obtain ⟨a, ha⟩ := hb
    apply hi
    change i (f (q b)) = i 0
    rw [h, map_zero]
    calc
      4 • b = 2 • (2 • b) := by rw [← mul_nsmul]
      _ = 2 • i a := by rw [ha]
      _ = i (2 • a) := (map_nsmul i 2 a).symm
      _ = 0 := by rw [two, map_zero]
  refine ⟨allzero, fun h => ?_⟩
  have he := DFunLike.congr_fun (allzero _ h) (1 : F)
  exact one_ne_zero (show (1 : F) = 0 from he)
