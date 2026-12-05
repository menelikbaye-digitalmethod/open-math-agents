import OMAStatements.S_mo_396846

open OMA.S_mo_396846

private theorem sun (b d t : ℝ) :
    Real.exp ((b-d)*t) = 1+(b-d)*clock b d t := by
  by_cases h : b=d
  · simp [clock,h]
  · unfold clock
    rw [if_neg h]
    field_simp [sub_ne_zero.mpr h]
    <;> ring

private theorem nonnegU (b d t : ℝ) (ht : 0 ≤ t) : 0 ≤ clock b d t := by
  unfold clock
  split_ifs with h
  · exact ht
  · rcases lt_or_gt_of_ne h with h | h
    · apply div_nonneg_of_nonpos _ (by linarith)
      have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) ht)
      linarith
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
        (mul_nonneg (sub_nonneg.mpr h.le) ht))) (sub_nonneg.mpr h.le)

private theorem addU (b d t s : ℝ) :
    clock b d (t+s) = clock b d s + Real.exp ((b-d)*s)*clock b d t := by
  by_cases h : b=d
  · simp [clock,h,add_comm]
  · unfold clock
    simp only [if_neg h, mul_add, Real.exp_add]
    field_simp [sub_ne_zero.mpr h]
    <;> ring

private theorem dExp (b d t : ℝ) : HasDerivAt (fun x => Real.exp ((b-d)*x))
    (Real.exp ((b-d)*t)*(b-d)) t := by
  simpa using ((hasDerivAt_id t).const_mul (b-d)).exp

private theorem dClock (b d t : ℝ) :
    HasDerivAt (clock b d) (Real.exp ((b-d)*t)) t := by
  change HasDerivAt (fun x => clock b d x) _ _
  by_cases h : b = d
  · simpa [clock,h] using (hasDerivAt_id' t)
  · have H := ((dExp b d t).sub_const 1).div_const (b-d)
    simpa [clock,h,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)] using H

private noncomputable def piece (q : ℝ) (k i : ℕ) : ℝ :=
  if k=0 then if i=0 then 1 else 0 else
    if k ≤ i then ((i-1).choose (k-1):ℝ)*q^(i-k) else 0


private theorem partials (b d t z : ℝ) (hw : 0 < 1+b*clock b d t*(1-z)) :
    let E := Real.exp ((b-d)*t)
    let W := 1+b*clock b d t*(1-z)
    HasDerivAt (fun x => flow b d x z) ((1-z)*(d-b*z)*(E/W^2)) t ∧
    HasDerivAt (flow b d t) (E/W^2) z := by
  dsimp only
  constructor
  · have H := ((((dExp b d t).mul_const (1-z)).div
      ((((dClock b d t).const_mul b).mul_const (1-z)).const_add 1) hw.ne').const_sub 1)
    convert H using 1 <;> try rfl
    try dsimp
    field_simp [hw.ne']
    rw [sun b d t]
    ring
  · have Z := (hasDerivAt_id z).const_sub 1
    have H := (((Z.const_mul (Real.exp ((b-d)*t))).div
      ((Z.const_mul (b*clock b d t)).const_add 1) hw.ne').const_sub 1)
    convert H using 1 <;> try rfl
    try dsimp
    field_simp [hw.ne']
    ring

private theorem compFlow (b d t s z : ℝ) (hb : 0 < b) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hz : z < 1) :
    flow b d (t+s) z = flow b d t (flow b d s z) := by
  have us := nonnegU b d s hs
  have ut := nonnegU b d t ht
  have U : 0 < 1 + b*clock b d s*(1-z) := by positivity
  have W : 0 < 1 + b*(clock b d s+Real.exp ((b-d)*s)*clock b d t)*(1-z) := by positivity
  have V : 0 < 1 + b*clock b d t*(Real.exp ((b-d)*s)*(1-z)/
      (1+b*clock b d s*(1-z))) := by positivity
  have den : 1+b*clock b d t*(Real.exp ((b-d)*s)*(1-z)/(1+b*clock b d s*(1-z))) =
      (1+b*(clock b d s+Real.exp ((b-d)*s)*clock b d t)*(1-z))/(1+b*clock b d s*(1-z)) := by
    set D := 1+b*clock b d s*(1-z) with hD
    field_simp [U.ne']
    rw [hD]
    ring
  simp only [flow, addU, mul_add (b-d), Real.exp_add, sub_sub_cancel]
  rw [den,div_div_eq_mul_div]
  congr 1
  apply (div_left_inj' W.ne').2
  set D := 1+b*clock b d s*(1-z) with hD
  field_simp [U.ne']
  <;> ring

private theorem seriesPiece (q z : ℝ) (hzq : ‖q*z‖ < 1) (k : ℕ) :
    HasSum (fun i => piece q k i*z^i) ((z/(1-q*z))^k) := by
  cases k with
  | zero =>
    simpa [piece] using (hasSum_single (f:=fun i : ℕ => piece q 0 i*z^i) 0
      (by intro i hi; simp [piece,hi]))
  | succ k =>
    rw [← hasSum_nat_add_iff' (k+1)]
    rw [Finset.sum_eq_zero (by intro i hi; have := Finset.mem_range.mp hi
                               simp [piece, Nat.not_le.mpr this]),sub_zero]
    have H := (hasSum_choose_mul_geometric_of_norm_lt_one k hzq).mul_right (z^(k+1))
    rw [div_pow, show z^(k+1)/(1-q*z)^(k+1) = (1/(1-q*z)^(k+1))*z^(k+1) by ring]
    apply H.congr_fun
    intro n
    simp [piece, show n + (k+1) - 1 = n+k by omega, pow_add, mul_pow]
    <;> ring

private theorem seriesCol (b d l t z : ℝ) (j : ℕ)
    (hb : 0 < b) (ht : 0 ≤ t) (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun i => entry b d l t i j*z^i) (col b d l j t z) := by
  let u := clock b d t
  let q := b*u/(1+b*u)
  let a := d*u/(1+b*u)
  let h := Real.exp ((b-d)*t)/(1+b*u)^2
  have hu : 0 ≤ u := nonnegU _ _ _ ht
  have hb' : 0 < 1+b*u := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one hb').2 (by linarith)
  have hqz : q*z < 1 := mul_lt_one_of_nonneg_of_lt_one_left hq hq1 hz'.le
  have hQ : 0 < 1-q*z := by linarith
  have W : 0 < 1+b*u*(1-z) := by positivity
  have form : flow b d t z = h*(z/(1-q*z))+a := by
    change 1-Real.exp ((b-d)*t)*(1-z)/(1+b*u*(1-z)) = _
    have den : 1-q*z=(1+b*u*(1-z))/(1+b*u) := by
      dsimp [q]
      field_simp [hb'.ne']
      <;> ring
    rw [den,div_div_eq_mul_div]
    dsimp only [h,a]
    set D := 1+b*u*(1-z) with hD
    set B := 1+b*u with hB
    field_simp [hb'.ne',W.ne']
    simp only [hD,hB,sun b d t]
    dsimp only [u]
    ring
  have hnorm : ‖q*z‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq hz.le)] using hqz
  have H (k : ℕ) := (seriesPiece q z hnorm k).mul_left ((j.choose k:ℝ)*a^(j-k)*h^k)
  have S := (hasSum_sum (s:=Finset.range (j+1)) (fun k _ => H k)).mul_left (Real.exp (-l*t))
  convert S using 1 <;> try rfl
  · funext i
    dsimp [entry,piece,a,q,h,u]
    rw [mul_assoc,Finset.sum_mul]
    apply congrArg (fun x : ℝ => Real.exp (-l*t) * x)
    apply Finset.sum_congr rfl
    intro k hk
    ring
  · unfold col
    rw [form,add_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_pow]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_396846.main := by
  intro b d l hb hd j s t z hs ht hz hz'
  have hu := nonnegU b d t ht
  have hw : 0 < 1+b*clock b d t*(1-z) := by positivity
  obtain ⟨ft,fz⟩ := partials b d t z hw
  refine ⟨seriesCol _ _ _ _ _ _ hb ht hz hz', ?_, compFlow _ _ _ _ _ hb hs ht hz', ?_⟩
  · simp [col,flow,clock]
  · have Dz := (fz.fun_pow j).const_mul (Real.exp (-l*t))
    have L := ((hasDerivAt_id t).const_mul (-l)).exp
    have Dt := L.mul (ft.fun_pow j)
    change HasDerivAt _ ((1-z)*(d-b*z)*deriv (fun w => Real.exp (-l*t)*flow b d t w ^ j) z -
      l*(Real.exp (-l*t)*flow b d t z ^ j)) _
    rw [Dz.deriv]
    convert Dt using 1 <;> (first | rfl | (simp only [id_eq, Pi.mul_apply]; ring))
