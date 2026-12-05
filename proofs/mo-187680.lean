import OMAStatements.S_mo_187680

theorem OMA.solution : type_of% @OMA.S_mo_187680.main := by
  intro K _ a b hab
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  constructor
  · simpa [Matrix.det_fin_two] using hba
  · intro p q h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change p.1+a*p.2 = q.1+a*q.2 at ha
    change p.1+b*p.2 = q.1+b*q.2 at hb
    have hmul : (b-a)*(p.2-q.2)=0 := by linear_combination hb-ha
    have h₂ : p.2=q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hba)
    rw [h₂] at ha
    exact Prod.ext (add_right_cancel ha) h₂