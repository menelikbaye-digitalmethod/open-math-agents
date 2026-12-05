import OMAStatements.S_mo_383355
open OMA.S_mo_383355 Finset
theorem OMA.solution : type_of% @OMA.S_mo_383355.main := by
  intro q t hq hQ ht hT
  have ht2 : t^2 < 1 := pow_lt_one₀ ht.le hT (by decide)
  have h1 : q*t < 1 := lt_trans (mul_lt_mul_of_pos_left hT hq) (by simpa using hQ)
  have htq : 0 < 1+q := by linarith
  have twistP : 0 < twist q t := by unfold twist; positivity
  have twistL : twist q t < 1 := by unfold twist; apply (div_lt_iff₀ htq).mpr; nlinarith
  have h1' : twist q t * t < 1 := lt_trans (mul_lt_mul_of_pos_left hT twistP) (by simpa using twistL)
  refine ⟨?_,?_,twistP,twistL,?_,?_,?_⟩
  · intro a ha h
    funext n
    induction n with
    | zero => simpa [coeff] using ha
    | succ n ih =>
      have hn : q^(n+1) < 1 := pow_lt_one₀ hq.le hQ (by omega)
      have := h n
      rw [ih] at this
      unfold coeff at *
      rw [prod_range_succ]
      field_simp [ne_of_gt (sub_pos.mpr hn)]
      linarith
  · unfold g mix
    rw [pow_one,pow_one]
    have hsum : 0 < ((1-q)/(1-t))^2 + (1-q^2)/(1-t^2) := by
      have hq2 : q^2 < 1 := pow_lt_one₀ hq.le hQ (by decide)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (sub_pos.mpr hq2) (sub_pos.mpr ht2))
    apply (div_eq_div_iff hsum.ne' (sub_pos.mpr h1).ne').mpr
    field_simp [sub_ne_zero.mpr hT.ne',sub_ne_zero.mpr ht2.ne']
    <;> ring
  · unfold twist
    field_simp
  · simp [twist]
  · constructor
    · intro he
      unfold mix at he
      have hc := (div_eq_div_iff (sub_pos.mpr h1').ne' (sub_pos.mpr h1).ne').mp he
      have hf : (1-t)*(1+t)*(twist q t-q)=0 := by linear_combination hc
      have htw : twist q t=q := by
        have hprod : (1-t)*(1+t) ≠ 0 := by apply mul_ne_zero <;> linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hprod)
      unfold twist at htw
      have hh := (div_eq_iff htq.ne').mp htw
      have heq : q*(t-q)=0 := by linarith
      exact ((sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hq.ne')).symm)
    · rintro rfl
      congr 1
      unfold twist
      field_simp
