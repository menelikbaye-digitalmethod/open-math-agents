import OMAStatements.S_mo_92928
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_92928
theorem OMA.solution : type_of% @OMA.S_mo_92928.main := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨a,b,c,d,h1,h2,h3,h4⟩
    by_cases h : a+d=0
    · have h' : a= -d := by linarith
      rw [h'] at h1;nlinarith only [h1,h4]
    · have z : b*(a+d)=0 := by nlinarith only [h2]
      have bz := (mul_eq_zero.mp z).resolve_right h
      rw [bz] at h1;nlinarith only [h1,sq_nonneg a]
  · intro G inst t ht hsq
    rintro ⟨m,sym,act⟩
    have h := act t 1 t
    rw [mul_one,hsq,sym t 1] at h
    apply ht
    exact mul_right_cancel (show t*m 1 t = 1*m 1 t by simpa using h.symm)
  · intro p q hp hq
    refine ⟨Real.sqrt (p*q),⟨Real.sqrt_pos.2 (mul_pos hp hq),?_⟩,?_⟩
    · rw [←sq,Real.sq_sqrt (mul_pos hp hq).le]
    · rintro x ⟨hx,h⟩
      apply (mul_self_inj_of_nonneg hx.le (Real.sqrt_nonneg _)).mp
      rw [h,←sq,Real.sq_sqrt (mul_pos hp hq).le]
  · intro X metr prop n hn p
    let E := fun z : X => ∑ i, dist z (p i)^2
    let a := p 0
    have nonneg (z : X) : 0 ≤ E z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have cont : Continuous E := by dsimp [E];fun_prop
    let K := Metric.closedBall a (E a+1)
    have mem : a ∈ K := Metric.mem_closedBall_self (by linarith [nonneg a])
    obtain ⟨m,hm,hmin⟩ := (isCompact_closedBall a (E a+1)).exists_isMinOn ⟨a,mem⟩ cont.continuousOn
    refine ⟨m,?_⟩; intro z
    by_cases hz : z ∈ K
    · exact hmin hz
    · have far : E a+1 < dist z a := lt_of_not_ge (fun h => hz (Metric.mem_closedBall.2 h))
      have term : dist z a^2 ≤ E z :=
        Finset.single_le_sum (f:=fun i => dist z (p i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin n))
      have q : 1 < dist z a := by linarith [nonneg a]
      have hma : E m ≤ E a := hmin mem
      change E m ≤ E z
      nlinarith only [far,term,hma,mul_nonneg (dist_nonneg : 0≤dist z a) (sub_nonneg.mpr q.le)]
