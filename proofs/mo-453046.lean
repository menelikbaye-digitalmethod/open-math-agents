import OMAStatements.S_mo_453046

open OMA.S_mo_453046
private def curve (p : Perimeter) : Fin 3 → ℝ := ![p.1.1, p.1.2, p.1.1 * p.1.2]
theorem OMA.solution : type_of% @OMA.S_mo_453046.main := by
  let pp : Perimeter := ⟨(1,1),by norm_num⟩
  let pm : Perimeter := ⟨(1,-1),by norm_num⟩
  let mp : Perimeter := ⟨(-1,1),by norm_num⟩
  let mm : Perimeter := ⟨(-1,-1),by norm_num⟩
  refine ⟨curve, continuous_pi fun i => ?_, fun p q h => Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1)),
    ⟨⟨pp, by norm_num [pp,curve]⟩, by rintro _ ⟨p,rfl⟩; exact (le_max_left _ _).trans p.2.le⟩,
    ⟨⟨pp, by norm_num [pp,curve]⟩, by rintro _ ⟨p,rfl⟩; exact (le_max_right _ _).trans p.2.le⟩, fun n b hn => ?_⟩
  · fin_cases i <;> simp [curve] <;> fun_prop
  by_contra h
  push Not at h
  have h1 := h pp
  have h2 := h pm
  have h3 := h mp
  have h4 := h mm
  norm_num [planeDist, curve, pp, pm, mp, mm, Fin.sum_univ_succ] at h1 h2 h3 h4 hn
  nlinarith only [hn, (sq_lt_one_iff_abs_lt_one _).2 h1, (sq_lt_one_iff_abs_lt_one _).2 h2,
    (sq_lt_one_iff_abs_lt_one _).2 h3, (sq_lt_one_iff_abs_lt_one _).2 h4, sq_nonneg b]
