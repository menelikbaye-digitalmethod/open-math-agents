import OMAStatements.S_mo_368717

theorem OMA.solution : type_of% @OMA.S_mo_368717.main := by
  refine ⟨fun x y => x + y + x * y, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro x y z
    ring
  · intro x
    ring
  · rintro ⟨h, hinj, hadd⟩
    have h0 := hadd (-1) 0
    have h1 := hadd (-1) 1
    norm_num at h0 h1
    have heq : h 0 = h 1 := by linarith
    have : (0 : ℝ) = 1 := hinj heq
    norm_num at this