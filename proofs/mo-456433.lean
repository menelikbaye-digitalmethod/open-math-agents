import OMAStatements.S_mo_456433

namespace OMA.Mo456433

open Filter Finset Asymptotics
open scoped Topology BigOperators

noncomputable section

private def p (x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (x + (i : ℝ))

@[simp] private theorem p_zero (x : ℝ) : p x 0 = 1 := by simp [p]

private theorem p_succ (x : ℝ) (n : ℕ) : p x (n+1) = p x n * (x+n) := by
  simp [p, prod_range_succ]

private theorem p_add (x : ℝ) (m n : ℕ) : p x (m+n) = p x m * p (x+m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, p_succ, ih, p_succ, Nat.cast_add]
    ring

private theorem p_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < p x n := by
  unfold p
  exact prod_pos fun i _ => add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg i)

@[simp] private theorem p_one (n : ℕ) : p 1 n = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [p_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

private theorem p_shift (x : ℝ) (n : ℕ) : x * p (x+1) n = (x+n) * p x n := by
  have h := p_add x 1 n
  rw [Nat.cast_one, Nat.add_comm, p_succ, p_succ, p_zero] at h
  simpa only [one_mul, mul_one, Nat.cast_zero, add_zero, mul_comm] using h.symm

private theorem p_double (x : ℝ) (n : ℕ) :
    p (2*x) (2*n) = 4^n * p x n * p (x+1/2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, p_succ, p_succ, ih, p_succ, p_succ, pow_succ]
    push_cast
    ring

private theorem p_triple (x : ℝ) (n : ℕ) :
    p (3*x) (3*n) = 27^n * p x n * p (x+1/3) n * p (x+2/3) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+1+1+1 by omega, p_succ, p_succ, p_succ, ih,
      p_succ, p_succ, p_succ, pow_succ]
    push_cast
    ring

private def np (x : ℝ) (n : ℕ) : ℝ := p x n / ((n.factorial : ℝ) * (n : ℝ) ^ (x-1))

set_option maxHeartbeats 1500000 in
private theorem np_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (np x) atTop (𝓝 (1 / Real.Gamma x)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ)+x)) atTop (𝓝 1) := by
    have hl := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul x
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hl
    have hi := h.inv₀ (by norm_num : (1 + x * 0 : ℝ) ≠ 0)
    simp only [mul_zero, add_zero, inv_one] at hi
    refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp
    field_simp [hn'.ne', (show (n : ℝ) + x ≠ 0 by positivity)]
  have h := hn.div (Real.GammaSeq_tendsto_Gamma x) (Real.Gamma_pos_of_pos hx).ne'
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change ((n : ℝ) / ((n : ℝ)+x)) / Real.GammaSeq x n = np x n
  unfold Real.GammaSeq np
  change ((n : ℝ) / ((n : ℝ)+x)) /
    ((n : ℝ)^x * (n.factorial : ℝ) / p x (n+1)) = _
  rw [p_succ, Real.rpow_sub hn', Real.rpow_one]
  field_simp [(p_pos hx n).ne', (Real.rpow_pos_of_pos hn' x).ne', hn'.ne',
    (show (n : ℝ)+x ≠ 0 by positivity), (show x+(n : ℝ) ≠ 0 by positivity),
    (show (n.factorial : ℝ) ≠ 0 by positivity)]
  ring

private def ratio (a b c d e f : ℝ) (n : ℕ) : ℝ :=
  p a n * p b n * p c n / (p d n * p e n * p f n)

set_option maxHeartbeats 1500000 in
private theorem ratio_lim {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    Tendsto (fun n => ratio a b c d e f n / (n : ℝ) ^ (a+b+c-d-e-f)) atTop
      (𝓝 (Real.Gamma d * Real.Gamma e * Real.Gamma f /
        (Real.Gamma a * Real.Gamma b * Real.Gamma c))) := by
  have h := ((np_lim ha).mul (np_lim hb) |>.mul (np_lim hc)).div
    ((np_lim hd).mul (np_lim he) |>.mul (np_lim hf)) (by
      have := Real.Gamma_pos_of_pos hd
      have := Real.Gamma_pos_of_pos he
      have := Real.Gamma_pos_of_pos hf
      positivity)
  convert h.congr' ?_ using 1
  · have := Real.Gamma_pos_of_pos ha
    have := Real.Gamma_pos_of_pos hb
    have := Real.Gamma_pos_of_pos hc
    have := Real.Gamma_pos_of_pos hd
    have := Real.Gamma_pos_of_pos he
    have := Real.Gamma_pos_of_pos hf
    congr 1
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    change np a n * np b n * np c n / (np d n * np e n * np f n) = _
    unfold np ratio
    rw [show a+b+c-d-e-f = ((a-1)+(b-1)+(c-1))-((d-1)+(e-1)+(f-1)) by ring,
      Real.rpow_sub hp ((a-1)+(b-1)+(c-1)) ((d-1)+(e-1)+(f-1))]
    simp only [Real.rpow_add hp]
    have hd' := p_pos hd n
    have he' := p_pos he n
    have hf' := p_pos hf n
    field_simp

private theorem ratio_summable {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : a+b+c-d-e-f < -1) : Summable (ratio a b c d e f) :=
  summable_of_isBigO_nat (Real.summable_nat_rpow.mpr h)
    (isBigO_of_div_tendsto_nhds (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have : 0 < (n : ℝ) := by exact_mod_cast hn
      exact fun hz => ((Real.rpow_pos_of_pos this _).ne' hz).elim) _ (ratio_lim ha hb hc hd he hf))

/-- The factor left after taking the factor `d+n` out of a Watson summand. -/
private def w (a b c t : ℝ) (n j : ℕ) : ℝ :=
  4^n * p (c-a+1/2) n * p (c-b+1/2) n * p (c+t) (n+j) *
    p (2*a+t) j * p (2*b+t) j /
      (p (1+c-a-b+1/2) n * p (2*c+t) (2*n+j) * p (1+t) j * p (a+b+1/2+t) j)

private def f (a b c t : ℝ) (n j : ℕ) : ℝ := (c-a-b+1/2+n) * w a b c t n j

private def v (a b c t : ℝ) (n j : ℕ) : ℝ :=
  (j+t) * (a+b+j+t-1/2) / (2*c+t+2*n+j) * w a b c t n j

private def good (a b c t : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 ≤ t ∧ 0 ≤ c-a-b+1/2

private theorem w_pos {a b c t : ℝ} (h : good a b c t) (n j : ℕ) : 0 < w a b c t n j := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  unfold w
  have h1 := p_pos (show 0 < c-a+1/2 by linarith) n
  have h2 := p_pos (show 0 < c-b+1/2 by linarith) n
  have h3 := p_pos (show 0 < c+t by positivity) (n+j)
  have h4 := p_pos (show 0 < 2*a+t by positivity) j
  have h5 := p_pos (show 0 < 2*b+t by positivity) j
  have h6 := p_pos (show 0 < 1+c-a-b+1/2 by linarith) n
  have h7 := p_pos (show 0 < 2*c+t by positivity) (2*n+j)
  have h8 := p_pos (show 0 < 1+t by positivity) j
  have h9 := p_pos (show 0 < a+b+1/2+t by positivity) j
  positivity

private theorem w_step_n {a b c t : ℝ} (h : good a b c t) (n j : ℕ) :
    w a b c t (n+1) j =
      (4*(c-a+1/2+n)*(c-b+1/2+n)*(c+t+n+j) /
      ((1+c-a-b+1/2+n)*(2*c+t+2*n+j)*(2*c+t+2*n+j+1))) * w a b c t n j := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  unfold w
  rw [show n+1+j = n+j+1 by omega, show 2*(n+1)+j = 2*n+j+1+1 by omega]
  simp only [pow_succ, p_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  rw [div_mul_div_comm]
  congr 1 <;> ring

private theorem w_step_j {a b c t : ℝ} (h : good a b c t) (n j : ℕ) :
    w a b c t n (j+1) =
      ((c+t+n+j)*(2*a+t+j)*(2*b+t+j) /
      ((2*c+t+2*n+j)*(1+t+j)*(a+b+1/2+t+j))) * w a b c t n j := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  unfold w
  simp only [← Nat.add_assoc, p_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  rw [div_mul_div_comm]
  congr 1 <;> ring

set_option maxHeartbeats 1500000 in
/-- The Watson contiguous relation in the upper parameter `c`. -/
private theorem contiguous {a b c t : ℝ} (h : good a b c t) (n j : ℕ) :
    f a b c t (n+1) j - f a b c t n j = v a b c t n (j+1) - v a b c t n j := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  unfold f v
  rw [w_step_n ⟨ha,hb,hc,ht,hd⟩, w_step_j ⟨ha,hb,hc,ht,hd⟩]
  simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hj := Nat.cast_nonneg (α := ℝ) j
  have h1 : 0 < 1+c-a-b+1/2+(n : ℝ) := by linarith
  have h2 : 0 < 2*c+t+2*(n : ℝ)+j := by positivity
  have h3 : 0 < 2*c+t+2*(n : ℝ)+j+1 := by positivity
  have h4 : 0 < 1+t+(j : ℝ) := by positivity
  have h5 : 0 < a+b+1/2+t+(j : ℝ) := by positivity
  have hnorm1 : c-a-b+1/2+((n : ℝ)+1) = 1+c-a-b+1/2+n := by ring
  have hnorm2 : 2*c+t+2*(n : ℝ)+((j : ℝ)+1) = 2*c+t+2*n+j+1 := by ring
  have hnorm3 : ((j : ℝ)+1)+t = 1+t+j := by ring
  have hnorm4 : a+b+((j : ℝ)+1)+t-1/2 = a+b+1/2+t+j := by ring
  rw [hnorm1,hnorm2,hnorm3,hnorm4]
  generalize w a b c t n j = z
  field_simp (disch := first | positivity | linarith)
  ring

private theorem w_factor (a b c t : ℝ) (n j : ℕ) :
    w a b c t n j = w a b c t n 0 *
      ratio (c+t+n) (2*a+t) (2*b+t) (2*c+t+2*n) (1+t) (a+b+1/2+t) j := by
  unfold w ratio
  rw [p_add (c+t) n j, p_add (2*c+t) (2*n) j]
  simp only [Nat.add_zero, p_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_mul_div_comm]
  congr 1 <;> ring

private theorem f_summable {a b c t : ℝ} (h : good a b c t) (n : ℕ)
    (hn : 0 < c-a-b+1/2+(n : ℝ)) : Summable (f a b c t n) := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  have hns := Nat.cast_nonneg (α := ℝ) n
  have hs := ratio_summable (a := c+t+n) (b := 2*a+t) (c := 2*b+t)
    (d := 2*c+t+2*n) (e := 1+t) (f := a+b+1/2+t)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by linarith)
  exact (hs.mul_left ((c-a-b+1/2+n)*w a b c t n 0)).congr (by
    intro j; rw [f,w_factor a b c t n j]; ring)

private theorem linear_ratio_lim (a b : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ)+a)/((n : ℝ)+b)) atTop (𝓝 1) := by
  have hp := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hp.const_mul a)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).add (hp.const_mul b)
  simp only [mul_zero, add_zero] at h h'
  have h'' := h.div h' one_ne_zero
  rw [div_one] at h''
  refine h''.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hh : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp
  rw [show 1 + a * (n : ℝ)⁻¹ = ((n : ℝ)+a)/(n : ℝ) by field_simp <;> ring,
    show 1 + b * (n : ℝ)⁻¹ = ((n : ℝ)+b)/(n : ℝ) by field_simp <;> ring]
  rw [div_div_div_cancel_right₀ hh]

set_option maxHeartbeats 1500000 in
private theorem v_lim {a b c t : ℝ} (h : good a b c t) (n : ℕ) :
    Tendsto (v a b c t n) atTop (𝓝 (if c-a-b+1/2+(n : ℝ) = 0 then
      w a b c t n 0 * (Real.Gamma (2*c+t+2*n) * Real.Gamma (1+t) * Real.Gamma (a+b+1/2+t) /
      (Real.Gamma (c+t+n) * Real.Gamma (2*a+t) * Real.Gamma (2*b+t))) else 0)) := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  have hns := Nat.cast_nonneg (α := ℝ) n
  let d : ℝ := c-a-b+1/2+n
  have hh := ratio_lim (a := c+t+n) (b := 2*a+t) (c := 2*b+t)
    (d := 2*c+t+2*n) (e := 1+t) (f := a+b+1/2+t)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  rw [show c+t+(n : ℝ)+(2*a+t)+(2*b+t)-(2*c+t+2*n)-(1+t)-(a+b+1/2+t) = -d-1 by dsimp [d]; ring] at hh
  have hpow : Tendsto (fun j : ℕ => (j : ℝ)^(-d)) atTop (𝓝 (if d=0 then 1 else 0)) := by
    by_cases hz : d = 0
    · simp [hz]
    · have hp : 0 < d := lt_of_le_of_ne (by dsimp [d]; linarith) (Ne.symm hz)
      simpa [hz, Function.comp_def] using (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := (((linear_ratio_lim t 0).mul (linear_ratio_lim (a+b+t-1/2) (2*c+t+2*n))).mul
    (hh.const_mul (w a b c t n 0))).mul hpow
  simp only [one_mul] at hm
  rw [mul_ite, mul_one, mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  rw [show -d-1 = -d + (-1) by ring, Real.rpow_add hj', Real.rpow_neg_one, v, w_factor a b c t n j]
  have hpow' := Real.rpow_pos_of_pos hj' (-d)
  have hden : 0 < (j : ℝ)+(2*c+t+2*n) := by positivity
  field_simp
  ring

private theorem row_difference {a b c t : ℝ} (h : good a b c t) (n m : ℕ)
    (hn : 0 < c-a-b+1/2+(n : ℝ)) :
    (∑' j : ℕ, f a b c t n (m+j)) - (∑' j : ℕ, f a b c t (n+1) (m+j)) = v a b c t n m := by
  have hs := (f_summable h n hn).comp_injective (fun i j e => Nat.add_left_cancel e :
    Function.Injective (fun j : ℕ => m+j))
  have hs' := (f_summable h (n+1) (by push_cast; linarith)).comp_injective
    (fun i j e => Nat.add_left_cancel e : Function.Injective (fun j : ℕ => m+j))
  have hv := (v_lim h n).comp (tendsto_atTop_mono (fun j : ℕ => by omega : ∀ j, j ≤ m+j) tendsto_id)
  simp only [hn.ne', if_false, Function.comp_def] at hv
  have hf := hs.hasSum.tendsto_sum_nat.sub hs'.hasSum.tendsto_sum_nat
  have hv' := (tendsto_const_nhds (x := v a b c t n m)).sub hv
  simp only [sub_zero] at hv'
  apply tendsto_nhds_unique hf (hv'.congr (fun k => ?_))
  change v a b c t n m - v a b c t n (m+k) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ← Nat.add_assoc]
    have he := contiguous h n (m+k)
    simp only [Function.comp_apply] at ih ⊢
    linarith

private def diag (a b c t : ℝ) (n : ℕ) : ℝ := f a b c t (n+1) n + v a b c t n n

private def rowLimit (a b c t : ℝ) : ℝ :=
  Real.Gamma (1+c-a-b+1/2) * Real.Gamma (c+t/2) * Real.Gamma (c+t/2+1/2) /
    (Real.Gamma (c-a+1/2) * Real.Gamma (c-b+1/2) * Real.Gamma (c+t))

private theorem row0_lim {a b c t : ℝ} (h : good a b c t) :
    Tendsto (fun n => f a b c t n 0) atTop (𝓝 (rowLimit a b c t)) := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  have h1 : 0 < c-a+1/2 := by linarith
  have h2 : 0 < c-b+1/2 := by linarith
  have h3 : 0 < 1+c-a-b+1/2 := by linarith
  have hr := ratio_lim h1 h2 (show 0 < c+t by positivity) h3
    (show 0 < c+t/2 by positivity) (show 0 < c+t/2+1/2 by positivity)
  rw [show c-a+1/2+(c-b+1/2)+(c+t)-(1+c-a-b+1/2)-(c+t/2)-(c+t/2+1/2) = -1 by ring] at hr
  have hh := (linear_ratio_lim (c-a-b+1/2) 0).mul hr
  simp only [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold ratio f w
  simp only [Nat.add_zero, p_zero, mul_one, Pi.mul_apply, add_zero, Real.rpow_neg_one]
  rw [show 2*c+t=2*(c+t/2) by ring, p_double]
  have he : (0 : ℝ) < 4^n := by positivity
  field_simp [hn'.ne', he.ne']
  ring

private theorem row_ratio_le {a b c t : ℝ} (h : good a b c t) (n j : ℕ) :
    ratio (c+t+n) (2*a+t) (2*b+t) (2*c+t+2*n) (1+t) (a+b+1/2+t) j ≤
      ratio (c+t) (2*a+t) (2*b+t) (2*c+t) (1+t) (a+b+1/2+t) j := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold ratio
  have he (x y : ℝ) : p x j / p y j = ∏ i ∈ range j, (x+(i : ℝ))/(y+i) := by simp [p, prod_div_distrib]
  rw [show p (c+t+n) j * p (2*a+t) j * p (2*b+t) j /
      (p (2*c+t+2*n) j * p (1+t) j * p (a+b+1/2+t) j) =
      p (c+t+n) j / p (2*c+t+2*n) j *
        (p (2*a+t) j * p (2*b+t) j / (p (1+t) j * p (a+b+1/2+t) j)) by ring,
    show p (c+t) j * p (2*a+t) j * p (2*b+t) j /
      (p (2*c+t) j * p (1+t) j * p (a+b+1/2+t) j) =
      p (c+t) j / p (2*c+t) j *
        (p (2*a+t) j * p (2*b+t) j / (p (1+t) j * p (a+b+1/2+t) j)) by ring, he, he]
  have hp := p_pos (show 0 < 2*a+t by positivity) j
  have hq := p_pos (show 0 < 2*b+t by positivity) j
  have hs := p_pos (show 0 < 1+t by positivity) j
  have ht' := p_pos (show 0 < a+b+1/2+t by positivity) j
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine prod_le_prod (fun i _ => by positivity) fun i _ => ?_
  have hi := Nat.cast_nonneg (α := ℝ) i
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg hn ht, mul_nonneg hn hi]

set_option maxHeartbeats 1500000 in
/-- Summing the contiguous relation over the tails beginning at the diagonal. -/
private theorem diag_sum {a b c t : ℝ} (h : good a b c t) (hd : 0 < c-a-b+1/2)
    (hs : Summable (diag a b c t)) :
    (∑' n, diag a b c t n) = ∑' j, f a b c t 0 j := by
  let T (n : ℕ) := ∑' j : ℕ, f a b c t n (n+j)
  have hT (n : ℕ) : T n - T (n+1) = diag a b c t n := by
    have h' := row_difference h n n (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hs' := (f_summable h (n+1) (by have := Nat.cast_nonneg (α := ℝ) (n+1); linarith)).comp_injective
      (fun i j e => Nat.add_left_cancel e : Function.Injective (fun j : ℕ => n+j))
    have hv := hs'.tsum_eq_zero_add
    simp only [Function.comp_apply] at hv
    rw [hv] at h'
    simp only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm n _ 1, T, diag] at h' ⊢
    linarith
  have hpart (n : ℕ) : ∑ j ∈ range n, diag a b c t j = T 0 - T n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, ← hT]; ring
  let L := rowLimit a b c t
  have hL : Tendsto (fun n => f a b c t n 0) atTop (𝓝 L) := row0_lim h
  let r := ratio (c+t) (2*a+t) (2*b+t) (2*c+t) (1+t) (a+b+1/2+t)
  obtain ⟨ha,hb,hc,ht,_⟩ := h
  have hr : Summable r := ratio_summable (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by linarith)
  have htail := hr.hasSum.tendsto_sum_nat.const_sub (∑' j, r j)
  simp only [sub_self] at htail
  have hRt (n : ℕ) : (∑' j : ℕ, r (n+j)) = (∑' j, r j) - ∑ j ∈ range n, r j := by
    have hh := hr.sum_add_tsum_nat_add n
    simp only [add_comm _ n] at hh
    linarith
  have hlim : Tendsto T atTop (𝓝 0) := by
    have hbnd := htail.const_mul (L+1)
    rw [mul_zero] at hbnd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hbnd.congr (f₂ := fun n => (L+1) * ∑' j : ℕ, r (n+j)) ?_) ?_ ?_
    · intro n
      rw [hRt]
    · exact Eventually.of_forall fun n => tsum_nonneg fun j =>
        mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (w_pos ⟨ha,hb,hc,ht,hd.le⟩ _ _).le
    · filter_upwards [(tendsto_order.1 hL).2 (L+1) (by linarith)] with n hn
      have hs' := (f_summable ⟨ha,hb,hc,ht,hd.le⟩ n (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).comp_injective
        (fun i j e => Nat.add_left_cancel e : Function.Injective (fun j : ℕ => n+j))
      have hr' := (hr.comp_injective (fun i j e => Nat.add_left_cancel e : Function.Injective (fun j : ℕ => n+j))).mul_left (L+1)
      rw [← tsum_mul_left]
      apply hs'.tsum_le_tsum _ hr'
      intro j
      change f a b c t n (n+j) ≤ (L+1)*r (n+j)
      rw [f, w_factor a b c t n (n+j)]
      have hp : 0 ≤ c-a-b+1/2+(n : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hw := (w_pos ⟨ha,hb,hc,ht,hd.le⟩ n 0).le
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (row_ratio_le ⟨ha,hb,hc,ht,hd.le⟩ n (n+j))
        (mul_nonneg hp hw)).trans (mul_le_mul_of_nonneg_right hn.le (by
          unfold ratio
          exact div_nonneg (mul_nonneg (mul_nonneg (p_pos (by positivity) _).le (p_pos (by positivity) _).le)
            (p_pos (by positivity) _).le) (mul_nonneg (mul_nonneg (p_pos (by positivity) _).le
            (p_pos (by positivity) _).le) (p_pos (by positivity) _).le)))
  have hfin := (hlim.const_sub (T 0)).congr (fun n => (hpart n).symm)
  simp only [sub_zero] at hfin
  simpa [T] using tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hfin

private def halfSeries (a b : ℝ) (j : ℕ) : ℝ :=
  (1/2)^j * (p (2*a) j * p (2*b) j / (p 1 j * p (a+b+1/2) j))

private theorem row_entry_lim {a b c : ℝ} (h : good a b c 0) (j : ℕ) :
    Tendsto (fun n => f a b c 0 n j) atTop (𝓝 (rowLimit a b c 0 * halfSeries a b j)) := by
  have h' (i : ℕ) : Tendsto (fun n : ℕ => (c+n+i)/(2*c+2*n+i)) atTop (𝓝 (1/2)) := by
    have H := (linear_ratio_lim (c+i) (c+(i : ℝ)/2)).const_mul (1/2)
    norm_num at H
    have hc := h.2.2.1
    exact H.congr fun n => by
      have hd : 0 < (n : ℝ)+(c+(i : ℝ)/2) := by positivity
      rw [show 2*c+2*(n : ℝ)+i = 2*((n : ℝ)+(c+(i : ℝ)/2)) by ring]
      field_simp [hd.ne']
      ring
  have hprod := tendsto_finset_prod (range j) (fun i _ => h' i)
  simp only [prod_const, card_range] at hprod
  have hh := (row0_lim h).mul (hprod.mul_const (p (2*a) j * p (2*b) j /
    (p 1 j * p (a+b+1/2) j)))
  refine hh.congr fun n => ?_
  have hf := w_factor a b c 0 n j
  simp only [f, hf]
  change f a b c 0 n 0 * ((∏ i ∈ range j, (c+(n : ℝ)+i)/(2*c+2*(n : ℝ)+i)) * _) = _
  have hp : (∏ i ∈ range j, (c+(n : ℝ)+i)/(2*c+2*(n : ℝ)+i)) =
      p (c+n) j / p (2*c+2*n) j := by simp [p, prod_div_distrib, add_assoc]
  simp only [hp, f, ratio, add_zero, zero_add]
  ring

set_option maxHeartbeats 1500000 in
private theorem row_tsum_lim {a b c : ℝ} (h : good a b c 0) :
    Tendsto (fun n => ∑' j, f a b c 0 n j) atTop
      (𝓝 (rowLimit a b c 0 * ∑' j, halfSeries a b j)) := by
  obtain ⟨ha,hb,hc,ht,hd⟩ := h
  have hD : 0 < c-a-b+1/2+1 := by linarith
  let r := ratio (c+0+(1 : ℕ)) (2*a+0) (2*b+0) (2*c+0+2*(1 : ℕ)) (1+0) (a+b+1/2+0)
  have hs : Summable r := ratio_summable (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by push_cast; linarith)
  have hr (j : ℕ) : 0 ≤ r j := by
    unfold r ratio
    have H : ∀ (x : ℝ), 0 < x → 0 < p x j := fun x hx => p_pos hx j
    have := H (c+0+(1 : ℕ)) (by positivity)
    have := H (2*a+0) (by positivity)
    have := H (2*b+0) (by positivity)
    have := H (2*c+0+2*(1 : ℕ)) (by positivity)
    have := H (1+0) (by positivity)
    have := H (a+b+1/2+0) (by positivity)
    positivity
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left (rowLimit a b c 0+1))
    (row_entry_lim ⟨ha,hb,hc,ht,hd⟩) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_order.1 (row0_lim ⟨ha,hb,hc,ht,hd⟩)).2 (rowLimit a b c 0+1) (by linarith)] with n hn hL j
  have hN := Nat.cast_nonneg (α := ℝ) n
  rw [f, Real.norm_of_nonneg (mul_nonneg (by linarith) (w_pos ⟨ha,hb,hc,ht,hd⟩ n j).le),
    w_factor a b c 0 n j, ← mul_assoc]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he := row_ratio_le (a := a) (b := b) (c := c+1) (t := 0)
    ⟨ha,hb,by positivity,by norm_num,by linarith⟩ m j
  push_cast at he ⊢
  simp only [Nat.cast_one, add_zero, zero_add] at he ⊢
  have hle : ratio (c+(1+(m:ℝ))) (2*a) (2*b) (2*c+2*(1+(m:ℝ))) 1 (a+b+1/2) j ≤ r j := by
    convert he using 2 <;> first | ring | simp [r] <;> ring
  have hnn : 0 ≤ f a b c 0 (1+m) 0 := mul_nonneg (by linarith) (w_pos ⟨ha,hb,hc,ht,hd⟩ _ _).le
  have hf : f a b c 0 (1+m) 0 = (c-a-b+1/2+(1+(m:ℝ)))*w a b c 0 (1+m) 0 := by
    simp only [f, Nat.cast_add, Nat.cast_one]
  rw [← hf]
  exact (mul_le_mul_of_nonneg_left hle hnn).trans (mul_le_mul_of_nonneg_right hL.le (hr j))

set_option maxHeartbeats 1500000 in
/-- The flux at zero excess evaluates the first convergent row. -/
private theorem watson {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbase : 0 < a+b-1/2) (hd : 0 < c-a-b+1/2) :
    (∑' j, f a b c 0 0 j) = rowLimit a b c 0 *
      (Real.Gamma (2*(a+b-1/2)) * Real.Gamma 1 * Real.Gamma (a+b+1/2) /
        (Real.Gamma (a+b-1/2) * Real.Gamma (2*a) * Real.Gamma (2*b))) /
      rowLimit a b (a+b-1/2) 0 := by
  let c₀ := a+b-1/2
  have h : good a b c 0 := ⟨ha,hb,hc,by norm_num,hd.le⟩
  have h₀ : good a b c₀ 0 := ⟨ha,hb,hbase,by norm_num,by dsimp [c₀]; linarith⟩
  have hconst (z : ℝ) (hz : good a b z 0) (n : ℕ) (hn : 0 < z-a-b+1/2+(n : ℝ)) :
      (∑' j, f a b z 0 n j) = ∑' j, f a b z 0 (n+1) j := by
    have he := row_difference hz n 0 hn
    simp [v] at he
    linarith
  have hreg : (∑' j, f a b c 0 0 j) = rowLimit a b c 0 * ∑' j, halfSeries a b j := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := ∑' j, f a b c 0 0 j)).congr (fun n => ?_)) (row_tsum_lim h)
    induction n with
    | zero => rfl
    | succ n ih => rw [← hconst c h n (by have := Nat.cast_nonneg (α := ℝ) n; linarith), ← ih]
  have hs := f_summable h₀ 1 (by dsimp [c₀]; norm_num; linarith)
  have hres : (∑' j, f a b c₀ 0 1 j) =
      Real.Gamma (2*c₀) * Real.Gamma 1 * Real.Gamma (a+b+1/2) /
        (Real.Gamma c₀ * Real.Gamma (2*a) * Real.Gamma (2*b)) := by
    have hv := v_lim h₀ 0
    have hdz : c₀-a-b+1/2+(0 : ℕ) = 0 := by dsimp [c₀]; norm_num; ring
    have hdz' : c₀-a-b+1/2 = 0 := by dsimp [c₀]; ring
    have hw : w a b c₀ 0 0 0 = 1 := by simp [w]
    simp only [Nat.cast_zero, mul_zero, add_zero, hdz', if_true, hw, one_mul] at hv
    apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (hv.congr fun m => ?_)
    change v a b c₀ 0 0 m = ∑ j ∈ range m, f a b c₀ 0 1 j
    induction m with
    | zero => simp [v]
    | succ m ih =>
      have he := contiguous h₀ 0 m
      have hf : f a b c₀ 0 0 m = 0 := by unfold f; rw [hdz, zero_mul]
      rw [hf, sub_zero, Nat.zero_add] at he
      rw [sum_range_succ, ← ih]
      linarith
  have hborder : (∑' j, f a b c₀ 0 1 j) = rowLimit a b c₀ 0 * ∑' j, halfSeries a b j := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := ∑' j, f a b c₀ 0 1 j)).congr (fun n => ?_))
      ((row_tsum_lim h₀).comp (tendsto_add_atTop_nat 1))
    change (∑' j, f a b c₀ 0 1 j) = ∑' j, f a b c₀ 0 (n+1) j
    induction n with
    | zero => rfl
    | succ n ih => rw [← hconst c₀ h₀ (n+1) (by dsimp [c₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]), ← ih]
  have hpos : 0 < rowLimit a b c₀ 0 := by
    unfold rowLimit
    have (z : ℝ) (hz : 0 < z) : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz
    have h1 := this (1+c₀-a-b+1/2) (by dsimp [c₀]; linarith)
    have h2 := this (c₀+0/2) (by dsimp [c₀]; linarith)
    have h3 := this (c₀+0/2+1/2) (by dsimp [c₀]; linarith)
    have h4 := this (c₀-a+1/2) (by dsimp [c₀]; linarith)
    have h5 := this (c₀-b+1/2) (by dsimp [c₀]; linarith)
    have h6 := this (c₀+0) (by dsimp [c₀]; linarith)
    positivity
  rw [hreg]
  rw [hres] at hborder
  apply (eq_div_iff hpos.ne').2
  linear_combination -(rowLimit a b c 0) * hborder

private def P (n : ℕ) : ℝ := 66 * (n : ℝ)^2 + 37*n + 4

private def B (x : ℝ) (n : ℕ) : ℝ := (16/27)^n * p (1/3) n * p (2/3) n *
  p (1/4+x/2) n * p (3/4+x/2) n / (p 1 n * p (1+x) n * p (1+2*x) n * p (3/2) n)

set_option maxHeartbeats 1500000 in
private theorem B_zero (n : ℕ) : B 0 n = OMA.S_mo_456433.c n := by
  have h2 := p_double (1/2) n
  have h4 := p_double (1/2) (2*n)
  have hd := p_double (1/4) n
  have h3 := p_triple (1/3) n
  have h5 := p_shift (1/2) n
  norm_num [p_one] at h2 h4 hd h3 h5
  have hh : 2*(2*n) = 4*n := by omega
  rw [hh, show (4:ℝ)^(2*n)=(4^n)^2 by rw [← pow_mul, Nat.mul_comm]] at h4
  unfold B OMA.S_mo_456433.c
  simp only [zero_div, add_zero, mul_zero, Nat.cast_mul]
  rw [Nat.cast_choose ℝ (by omega : n ≤ 2*n), Nat.cast_choose ℝ (by omega : n ≤ 3*n),
    Nat.cast_choose ℝ (by omega : 2*n ≤ 4*n),
    show 2*n-n = n by omega, show 3*n-n = 2*n by omega, show 4*n-2*n=2*n by omega]
  have e3 : ((3*n).factorial : ℝ) = 27^n * p (1/3) n * p (2/3) n * n.factorial := by
    linear_combination h3
  have e2 : ((2*n).factorial : ℝ) = 4^n * p (1/2) n * n.factorial := h2
  have e4 : ((4*n).factorial : ℝ) = (4^n)^2 * (4^n * p (1/4) n * p (3/4) n) * (4^n * p (1/2) n * n.factorial) := by
    rw [h4,hd,e2]
  have ep : (2*(n : ℝ)+1)*p (1/2) n = p (3/2) n := by linear_combination -2*h5
  simp only [p_one]
  rw [e4,e3,e2,div_pow,show (16:ℝ)^n=(4^n)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num,
    show (729:ℝ)^n=(27^n)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
  have ha := p_pos (by norm_num : (0:ℝ)<1/2) n
  have hb := p_pos (by norm_num : (0:ℝ)<3/2) n
  have hc : 0 < (2*(n : ℝ)+1) := by positivity
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [← ep]
  field_simp [ha.ne',hc.ne',hf.ne',show (0:ℝ)<4^n by positivity,show (0:ℝ)<27^n by positivity] <;> ring

private theorem B_bound {x : ℝ} (hx : |x| ≤ 1/100) (n : ℕ) :
    0 ≤ B x n ∧ B x n ≤ (16/27)^n := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ p a n / p b n ∧ p a n / p b n ≤ 1 := by
    have hb := p_pos (ha.trans_le hab) n
    refine ⟨(div_pos (p_pos ha n) hb).le, (div_le_one₀ hb).2 ?_⟩
    exact prod_le_prod (fun i _ => by positivity) fun i _ => add_le_add_left hab _
  obtain ⟨h₁,h₁'⟩ := hp (a := 1/3) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨h₂,h₂'⟩ := hp (a := 2/3) (b := 1+x) (by norm_num) (by linarith)
  obtain ⟨h₃,h₃'⟩ := hp (a := 1/4+x/2) (b := 1+2*x) (by linarith) (by linarith)
  obtain ⟨h₄,h₄'⟩ := hp (a := 3/4+x/2) (b := 3/2) (by linarith) (by linarith)
  rw [show B x n = (16/27)^n * (p (1/3) n/p 1 n * (p (2/3) n/p (1+x) n) *
      (p (1/4+x/2) n/p (1+2*x) n) * (p (3/4+x/2) n/p (3/2) n)) by unfold B; ring]
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ h₁' h₂ h₂') h₃ h₃') h₄ h₄')⟩

set_option maxHeartbeats 1500000 in
private theorem diag_two {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/100) (n : ℕ) :
    18 * diag (1/3-x) (2/3-x) (1/2-x) (2*x) n =
      (P n+(60*(n : ℝ)+26)*x) * B x n := by
  have h : good (1/3-x) (2/3-x) (1/2-x) (2*x) := ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  unfold diag f v
  rw [w_step_n h]
  simp only [Nat.cast_succ]
  have h1 : (1/2-x)-(1/3-x)-(2/3-x)+1/2 = x := by ring
  have h2 : (1/2-x)-(1/3-x)+1/2 = 2/3 := by ring
  have h3 : (1/2-x)-(2/3-x)+1/2 = 1/3 := by ring
  have h4 : 2*(1/2-x)+2*x = 1 := by ring
  have h5 : 1/3-x+(2/3-x)+1/2+2*x = 3/2 := by ring
  have h6 : (1/2-x)+2*x = 1/2+x := by ring
  have h7 : 2*(1/3-x)+2*x = 2/3 := by ring
  have h8 : 2*(2/3-x)+2*x = 4/3 := by ring
  have h9 : 1+(1/2-x)-(1/3-x)-(2/3-x)+1/2 = 1+x := by ring
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9]
  unfold w B P
  simp only [h2,h3,h4,h5,h6,h7,h8,h9]
  rw [show n+n=2*n by omega, show 2*n+n=3*n by omega,
    show (1/2+x:ℝ)=2*(1/4+x/2) by ring, p_double,
    show (1:ℝ)=3*(1/3) by norm_num, p_triple]
  have hr := p_shift (1/3) n
  have hp : p (4/3) n = (3*(n : ℝ)+1)*p (1/3) n := by
    norm_num at hr ⊢
    linear_combination 3*hr
  rw [hp, div_pow, show (16:ℝ)^n = 4^n * 4^n by rw [← mul_pow]; norm_num]
  have H (y : ℝ) (hy : 0 < y) : 0 < p y n := p_pos hy n
  have := H (1/3) (by norm_num)
  have := H (2/3) (by norm_num)
  have := H 1 (by norm_num)
  have := H (1+x) (by positivity)
  have := H (1+2*x) (by positivity)
  have := H (3/2) (by norm_num)
  have hn := Nat.cast_nonneg (α := ℝ) n
  ring_nf at *
  field_simp
  ring

private theorem summable_poly_geom (a b c d : ℝ) :
    Summable fun n : ℕ => (a*(n : ℝ)^3+b*(n : ℝ)^2+c*n+d)*(16/27)^n := by
  have h : ‖(16/27:ℝ)‖ < 1 := by norm_num
  have h₃ := (summable_pow_mul_geometric_of_norm_lt_one 3 h).mul_left a
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 h).mul_left b
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left c
  have h₀ := (summable_geometric_of_norm_lt_one h).mul_left d
  exact (((h₃.add h₂).add h₁).add h₀).congr (by intro n; simp only [pow_one]; ring)

private def q₂ (x : ℝ) (n : ℕ) : ℝ := P n+(60*(n : ℝ)+26)*x

private def q₃ (x : ℝ) (n : ℕ) : ℝ := P n+(12*(n : ℝ)-15)*x-54*x^2

private def B₃ (x : ℝ) (n : ℕ) : ℝ := (16/27)^n * p (1/3+x) n * p (2/3+x) n *
  p (1/4) n * p (3/4) n / (p (1+x) n * p (1-x) n * p (1-3*x) n * p (3/2+x) n)

set_option maxHeartbeats 1500000 in
private theorem diag_three {x : ℝ} (hx : x ≤ 0) (hx' : -(1/100 : ℝ) ≤ x) (n : ℕ) :
    (18+54*x) * diag (1/3+2*x) (2/3+2*x) (1/2+3*x) (-3*x) n = q₃ x n * B₃ x n := by
  have h : good (1/3+2*x) (2/3+2*x) (1/2+3*x) (-3*x) :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h1 : (1/2+3*x)-(1/3+2*x)-(2/3+2*x)+1/2 = -x := by ring
  have h2 : (1/2+3*x)-(1/3+2*x)+1/2 = 2/3+x := by ring
  have h3 : (1/2+3*x)-(2/3+2*x)+1/2 = 1/3+x := by ring
  have h4 : 2*(1/2+3*x)+(-3*x) = 1+3*x := by ring
  have h5 : 1/3+2*x+(2/3+2*x)+1/2+(-3*x) = 3/2+x := by ring
  have h6 : (1/2+3*x)+(-3*x) = 1/2 := by ring
  have h7 : 2*(1/3+2*x)+(-3*x) = 2/3+x := by ring
  have h8 : 2*(2/3+2*x)+(-3*x) = (1/3+x)+1 := by ring
  have h9 : 1+(1/2+3*x)-(1/3+2*x)-(2/3+2*x)+1/2 = 1-x := by ring
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hA : 0 < 1/3+x := by linarith
  have hA' : 0 < 1/3+x+(n:ℝ) := by positivity
  have hw : w (1/3+2*x) (2/3+2*x) (1/2+3*x) (-3*x) n n =
      (1/3+x+n)/(1/3+x)*B₃ x n := by
    unfold w B₃
    simp only [h2,h3,h4,h5,h6,h7,h8,h9]
    rw [show n+n=2*n by omega, show 2*n+n=3*n by omega,
      show (1/2:ℝ)=2*(1/4) by norm_num, p_double,
      show (1+3*x:ℝ)=3*(1/3+x) by ring, p_triple]
    have hr := p_shift (1/3+x) n
    rw [show (1/3+x)+1/3 = 2/3+x by ring, show (1/3+x)+2/3 = 1+x by ring,
      show (1/4+1/2:ℝ) = 3/4 by norm_num]
    rw [show p (1/3+x+1) n = (1/3+x+n)*p (1/3+x) n/(1/3+x) by
      apply (eq_div_iff hA.ne').2; linear_combination hr,
      div_pow, show (16:ℝ)^n = 4^n * 4^n by rw [← mul_pow]; norm_num]
    have H (y : ℝ) (hy : 0 < y) : 0 < p y n := p_pos hy n
    have := H (1/3+x) hA
    have := H (2/3+x) (by linarith)
    have := H (1+x) (by linarith)
    have := H (1-x) (by linarith)
    have := H (1+-3*x) (by linarith)
    have := H (1-3*x) (by linarith)
    have := H (3/2+x) (by linarith)
    rw [show (1+-3*x:ℝ)=1-3*x by ring]
    field_simp <;> ring
  unfold diag f v
  rw [w_step_n h]
  simp only [Nat.cast_succ,h1,h2,h3,h4,h6,h9]
  rw [hw]
  unfold q₃ P
  generalize B₃ x n = z
  have hB : 0 < 2/3+x+(n:ℝ) := by linarith
  have hD : 0 < 1-x+(n:ℝ) := by linarith
  rw [show -x+((n:ℝ)+1)=1-x+n by ring,
    show 1+3*x+2*(n:ℝ)+n = 3*(1/3+x+n) by ring,
    show 3*(1/3+x+(n:ℝ))+1=3*(2/3+x+n) by ring]
  field_simp (disch := first | positivity | linarith)
  ring

private theorem B₃_zero (n : ℕ) : B₃ 0 n = B 0 n := by simp [B₃,B]

private theorem gamma_thirds : Real.Gamma (1/3) * Real.Gamma (2/3) = 2*Real.pi/Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/3)
  rw [show (1-1/3:ℝ)=2/3 by norm_num, show Real.pi*(1/3) = Real.pi/3 by ring,
    Real.sin_pi_div_three] at h
  rw [h, div_div_eq_mul_div, mul_comm Real.pi]

private theorem rowLimit_zero {a b c : ℝ} (hc : 0 < c) : rowLimit a b c 0 =
    Real.Gamma (1+c-a-b+1/2)*Real.Gamma (c+1/2) /
      (Real.Gamma (c-a+1/2)*Real.Gamma (c-b+1/2)) := by
  simp only [rowLimit, zero_div, add_zero]
  rw [mul_right_comm _ (Real.Gamma c), mul_div_mul_right _ _ (Real.Gamma_pos_of_pos hc).ne']

private def W₂ (x : ℝ) : ℝ := 27 * Real.Gamma (1+x)^2 /
  (Real.Gamma (1/3+x)*Real.Gamma (2/3+x))

set_option maxHeartbeats 1500000 in
private theorem base_two {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/100) :
    18 * (∑' j, f (1/3-x) (2/3-x) (1/2-x) (2*x) 0 j) = W₂ x := by
  have he (j : ℕ) : f (1/3-x) (2/3-x) (1/2-x) (2*x) 0 j = f (1/3) (2/3) (1/2+x) 0 0 j := by
    unfold f w
    simp only [Nat.cast_zero, add_zero, Nat.zero_add, p_zero, pow_zero, mul_one, one_mul, Nat.mul_zero]
    rw [show 1/2-x-(1/3-x)-(2/3-x)+1/2 = x by ring,
      show 1/2+x-1/3-2/3+1/2 = x by ring, show 1/2-x+2*x = 1/2+x by ring,
      show 2*(1/3-x)+2*x = 2*(1/3) by ring, show 2*(2/3-x)+2*x = 2*(2/3) by ring,
      show 2*(1/2-x)+2*x = 1 by ring, show 2*(1/2+x) = 1+2*x by ring,
      show 1/3-x+(2/3-x)+1/2+2*x = 1/3+2/3+1/2 by ring]
    ring
  simp_rw [he]
  rw [watson (by norm_num : (0:ℝ)<1/3) (by norm_num : (0:ℝ)<2/3) (by linarith)
    (by norm_num) (by linarith), rowLimit_zero (by linarith), rowLimit_zero (by norm_num)]
  have h1 : (1+(1/2+x)-1/3-2/3+1/2:ℝ)=1+x := by ring
  have h2 : (1/2+x+1/2:ℝ)=1+x := by ring
  have h3 : (1/2+x-1/3+1/2:ℝ)=2/3+x := by ring
  have h4 : (1/2+x-2/3+1/2:ℝ)=1/3+x := by ring
  have h5 : Real.Gamma (4/3) = (1/3)*Real.Gamma (1/3) := by
    simpa only [show (1/3+1:ℝ)=4/3 by norm_num] using
      Real.Gamma_add_one (by norm_num : (1/3:ℝ) ≠ 0)
  have h6 : Real.Gamma (3/2) = Real.Gamma (1/2)/2 := by
    have hh := Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0)
    rw [show (1/2+1:ℝ)=3/2 by norm_num] at hh
    linear_combination hh
  simp only [h1,h2,h3,h4]
  norm_num only [show (1/3+2/3-1/2:ℝ)=1/2 by norm_num, show (2*(1/2):ℝ)=1 by norm_num,
    show (1/3+2/3+1/2:ℝ)=3/2 by norm_num, show (2*(1/3):ℝ)=2/3 by norm_num,
    show (2*(2/3):ℝ)=4/3 by norm_num, show (1+1/2-1/3-2/3+1/2:ℝ)=1 by norm_num,
    show (1/2+1/2:ℝ)=1 by norm_num, show (1/2-1/3+1/2:ℝ)=2/3 by norm_num,
    show (1/2-2/3+1/2:ℝ)=1/3 by norm_num, Real.Gamma_one, one_mul, h5, h6]
  unfold W₂
  have := Real.Gamma_pos_of_pos (show (0:ℝ)<1/3 by norm_num)
  have := Real.Gamma_pos_of_pos (show (0:ℝ)<2/3 by norm_num)
  have := Real.Gamma_pos_of_pos (show (0:ℝ)<1/2 by norm_num)
  have := Real.Gamma_pos_of_pos (show (0:ℝ)<1/3+x by linarith)
  have := Real.Gamma_pos_of_pos (show (0:ℝ)<2/3+x by linarith)
  field_simp
  ring

private def H (a : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, (a+(i : ℝ))⁻¹

private theorem H_succ (a : ℝ) (n : ℕ) : H a (n+1) = H a n + (a+(n : ℝ))⁻¹ := by
  simp [H, sum_range_succ]

private theorem H_bound {a : ℝ} (ha : 1/8 ≤ a) (n : ℕ) : 0 ≤ H a n ∧ H a n ≤ 8*(n : ℝ) := by
  unfold H
  have h (i : ℕ) : 0 < a+(i : ℝ) := by have := Nat.cast_nonneg (α := ℝ) i; linarith
  refine ⟨sum_nonneg (fun i _ => (inv_pos.mpr (h i)).le), ?_⟩
  calc
    (∑ i ∈ range n, (a+(i : ℝ))⁻¹) ≤ ∑ _i ∈ range n, (8 : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [inv_le_iff_one_le_mul₀ (h i)]
      have := Nat.cast_nonneg (α := ℝ) i
      linarith
    _ = _ := by simp [mul_comm]

private theorem H_one (n : ℕ) : H 1 n = (harmonic n : ℝ) := by
  simp [H, harmonic, Rat.cast_sum, Rat.cast_inv, add_comm]

private theorem H_shift (a : ℝ) (n : ℕ) : H (a+1) n = H a n + (a+(n : ℝ))⁻¹-a⁻¹ := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [H_succ, ih, H_succ, Nat.cast_succ, show a+1+(n : ℝ)=a+(n+1) by ring]
    ring

private theorem H_double {a : ℝ} (ha : 0 < a) (n : ℕ) :
    H a n + H (a+1/2) n = 2*H (2*a) (2*n) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [H_succ, H_succ, show 2*(n+1)=2*n+1+1 by omega, H_succ, H_succ]
    push_cast
    rw [show 2*a+2*(n : ℝ)=2*(a+n) by ring,
      show 2*a+(2*(n : ℝ)+1)=2*(a+1/2+n) by ring]
    rw [mul_inv, mul_inv]
    linear_combination ih

private theorem H_triple {a : ℝ} (ha : 0 < a) (n : ℕ) :
    H a n + H (a+1/3) n + H (a+2/3) n = 3*H (3*a) (3*n) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [H_succ, H_succ, H_succ, show 3*(n+1)=3*n+1+1+1 by omega, H_succ, H_succ, H_succ]
    push_cast
    rw [show 3*a+3*(n : ℝ)=3*(a+n) by ring,
      show 3*a+(3*(n : ℝ)+1)=3*(a+1/3+n) by ring,
      show 3*a+(3*(n : ℝ)+2)=3*(a+2/3+n) by ring]
    rw [mul_inv, mul_inv, mul_inv]
    linear_combination ih

private theorem affine_deriv (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => a + b*y) b x := by
  simpa using ((hasDerivAt_id x).const_mul b).const_add a

private theorem p_deriv {a b x : ℝ} (ha : 0 < a+b*x) (n : ℕ) :
    HasDerivAt (fun y => p (a+b*y) n) (p (a+b*x) n * (b*H (a+b*x) n)) x := by
  induction n with
  | zero => simpa [H] using (hasDerivAt_const x (1:ℝ))
  | succ n ih =>
    have he := (affine_deriv a b x).add_const (n:ℝ)
    have hh := ih.mul he
    simp only [p_succ, H_succ]
    have h : 0 < a+b*x+(n:ℝ) := by positivity
    convert hh using 1 <;> first | rfl | (field_simp [h.ne'] <;> ring)

private theorem mul_log_deriv {f g : ℝ → ℝ} {a b x : ℝ}
    (hf : HasDerivAt f (f x*a) x) (hg : HasDerivAt g (g x*b) x) :
    HasDerivAt (fun y => f y*g y) ((f x*g x)*(a+b)) x := by
  convert hf.mul hg using 1 <;> first | rfl | ring

private theorem div_log_deriv {f g : ℝ → ℝ} {a b x : ℝ}
    (hf : HasDerivAt f (f x*a) x) (hg : HasDerivAt g (g x*b) x) (h : g x ≠ 0) :
    HasDerivAt (fun y => f y/g y) ((f x/g x)*(a-b)) x := by
  convert hf.div hg h using 1 <;> first | rfl | (field_simp <;> ring)

private def L₂ (x : ℝ) (n : ℕ) : ℝ := ((1/2)*H (1/4+x/2) n+(1/2)*H (3/4+x/2) n) -
  (H (1+x) n+2*H (1+2*x) n)

private def L₃ (x : ℝ) (n : ℕ) : ℝ := (H (1/3+x) n+H (2/3+x) n) -
  (H (1+x) n-H (1-x) n-3*H (1-3*x) n+H (3/2+x) n)

private theorem B_deriv {x : ℝ} (hx : |x| ≤ 1/100) (n : ℕ) :
    HasDerivAt (fun y => B y n) (B x n * L₂ x n) x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h1 := p_pos (show 0 < 1+x by linarith) n
  have h2 := p_pos (show 0 < 1+2*x by linarith) n
  have hd := p_pos (by norm_num : (0:ℝ)<3/2) n
  have he := p_pos (by norm_num : (0:ℝ)<1) n
  have D₁ := p_deriv (a := 1/4) (b := 1/2) (x := x) (by linarith) n
  have D₂ := p_deriv (a := 3/4) (b := 1/2) (x := x) (by linarith) n
  have D₃ := p_deriv (a := 1) (b := 1) (x := x) (by linarith) n
  have D₄ := p_deriv (a := 1) (b := 2) (x := x) (by linarith) n
  have hhalf (y : ℝ) : (1/2:ℝ)*y = y/2 := by ring
  simp only [hhalf, one_mul] at D₁ D₂ D₃ D₄
  have hh := div_log_deriv (mul_log_deriv D₁ D₂) (mul_log_deriv D₃ D₄)
    (show p (1+x) n*p (1+2*x) n ≠ 0 by positivity)
  have hf := hh.const_mul ((16/27)^n*p (1/3) n*p (2/3) n/(p 1 n*p (3/2) n))
  convert hf using 1 <;> try rfl
  · funext y
    unfold B
    ring
  · unfold B L₂
    ring

private theorem B₃_deriv {x : ℝ} (hx : |x| ≤ 1/100) (n : ℕ) :
    HasDerivAt (fun y => B₃ y n) (B₃ x n * L₃ x n) x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h1 := p_pos (show 0 < 1+x by linarith) n
  have h2 := p_pos (show 0 < 1-x by linarith) n
  have h3 := p_pos (show 0 < 1-3*x by linarith) n
  have h4 := p_pos (show 0 < 3/2+x by linarith) n
  have D₁ := p_deriv (a := 1/3) (b := 1) (x := x) (by linarith) n
  have D₂ := p_deriv (a := 2/3) (b := 1) (x := x) (by linarith) n
  have D₃ := p_deriv (a := 1) (b := 1) (x := x) (by linarith) n
  have D₄ := p_deriv (a := 1) (b := -1) (x := x) (by linarith) n
  have D₅ := p_deriv (a := 1) (b := -3) (x := x) (by linarith) n
  have D₆ := p_deriv (a := 3/2) (b := 1) (x := x) (by linarith) n
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, neg_mul] at D₁ D₂ D₃ D₄ D₅ D₆
  have hn := mul_log_deriv D₁ D₂
  have hd := mul_log_deriv (mul_log_deriv (mul_log_deriv D₃ D₄) D₅) D₆
  have hh := div_log_deriv hn hd (by positivity)
  have h := (hh.const_mul ((16/27)^n*p (1/4) n*p (3/4) n))
  convert h using 1 <;> try rfl
  · funext y
    unfold B₃
    ring
  · unfold B₃ L₃
    ring

private theorem B₃_bound {x : ℝ} (hx : |x| ≤ 1/100) (n : ℕ) :
    0 ≤ B₃ x n ∧ B₃ x n ≤ (16/27)^n := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ p a n / p b n ∧ p a n / p b n ≤ 1 := by
    have hb := p_pos (ha.trans_le hab) n
    refine ⟨(div_pos (p_pos ha n) hb).le, (div_le_one₀ hb).2 ?_⟩
    exact prod_le_prod (fun i _ => by positivity) fun i _ => add_le_add_left hab _
  obtain ⟨h₁,h₁'⟩ := hp (a := 1/3+x) (b := 1+x) (by linarith) (by linarith)
  obtain ⟨h₂,h₂'⟩ := hp (a := 2/3+x) (b := 1-x) (by linarith) (by linarith)
  obtain ⟨h₃,h₃'⟩ := hp (a := 1/4) (b := 1-3*x) (by norm_num) (by linarith)
  obtain ⟨h₄,h₄'⟩ := hp (a := 3/4) (b := 3/2+x) (by norm_num) (by linarith)
  rw [show B₃ x n = (16/27)^n * (p (1/3+x) n/p (1+x) n * (p (2/3+x) n/p (1-x) n) *
      (p (1/4) n/p (1-3*x) n) * (p (3/4) n/p (3/2+x) n)) by unfold B₃; ring]
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ h₁' h₂ h₂') h₃ h₃') h₄ h₄')⟩

private theorem L_bound {x : ℝ} (hx : |x| ≤ 1/100) (n : ℕ) :
    |L₂ x n| ≤ 64*(n : ℝ) ∧ |L₃ x n| ≤ 64*(n : ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₁ := H_bound (a := 1/4+x/2) (by linarith) n
  have h₂ := H_bound (a := 3/4+x/2) (by linarith) n
  have h₃ := H_bound (a := 1+x) (by linarith) n
  have h₄ := H_bound (a := 1+2*x) (by linarith) n
  have h₅ := H_bound (a := 1/3+x) (by linarith) n
  have h₆ := H_bound (a := 2/3+x) (by linarith) n
  have h₇ := H_bound (a := 1-x) (by linarith) n
  have h₈ := H_bound (a := 1-3*x) (by linarith) n
  have h₉ := H_bound (a := 3/2+x) (by linarith) n
  have hn := Nat.cast_nonneg (α := ℝ) n
  exact ⟨abs_le.mpr ⟨by unfold L₂; linarith [h₁.1,h₂.1,h₃.2,h₄.2],
      by unfold L₂; linarith [h₁.2,h₂.2,h₃.1,h₄.1]⟩,
    abs_le.mpr ⟨by unfold L₃; linarith [h₅.1,h₆.1,h₃.2,h₇.1,h₈.1,h₉.2],
      by unfold L₃; linarith [h₅.2,h₆.2,h₃.1,h₇.2,h₈.2,h₉.1]⟩⟩

private def dq₂ (_ : ℝ) (n : ℕ) : ℝ := 60*(n : ℝ)+26
private def dq₃ (x : ℝ) (n : ℕ) : ℝ := 12*(n : ℝ)-15-108*x

private theorem q₂_deriv (x : ℝ) (n : ℕ) : HasDerivAt (fun y => q₂ y n) (dq₂ x n) x :=
  affine_deriv _ _ _

private theorem q₃_deriv (x : ℝ) (n : ℕ) : HasDerivAt (fun y => q₃ y n) (dq₃ x n) x := by
  have h := (affine_deriv (P n) (12*(n : ℝ)-15) x).sub (((hasDerivAt_id x).pow 2).const_mul 54)
  convert h using 1
  all_goals first | rfl | (simp [dq₃] <;> ring)

private theorem q_bounds {x : ℝ} (hx : |x| ≤ 1/100) (n : ℕ) :
    (|q₂ x n| ≤ 200*((n : ℝ)+1)^2 ∧ |dq₂ x n| ≤ 200*((n : ℝ)+1)^2) ∧
    (|q₃ x n| ≤ 200*((n : ℝ)+1)^2 ∧ |dq₃ x n| ≤ 200*((n : ℝ)+1)^2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hx1 : x^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  have hlow := mul_nonneg hn (show 0 ≤ 1+x by linarith)
  have hhigh := mul_nonneg hn (show 0 ≤ 1-x by linarith)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    apply abs_le.mpr
    simp only [q₂, q₃, dq₂, dq₃, P]
    constructor <;> nlinarith [sq_nonneg (n : ℝ), sq_nonneg x]

set_option maxHeartbeats 1500000 in
private theorem family_sum {A L q dq : ℝ → ℕ → ℝ}
    (hA : ∀ x, |x| ≤ 1/100 → ∀ n, 0 ≤ A x n ∧ A x n ≤ (16/27)^n)
    (hL : ∀ x, |x| ≤ 1/100 → ∀ n, |L x n| ≤ 64*(n : ℝ))
    (hAd : ∀ x, |x| ≤ 1/100 → ∀ n, HasDerivAt (fun y => A y n) (A x n*L x n) x)
    (hq : ∀ x, |x| ≤ 1/100 → ∀ n, |q x n| ≤ 200*((n : ℝ)+1)^2 ∧ |dq x n| ≤ 200*((n : ℝ)+1)^2)
    (hqd : ∀ x n, HasDerivAt (fun y => q y n) (dq x n) x) :
    (∀ x, |x| ≤ 1/100 → Summable (fun n => q x n*A x n)) ∧
    Summable (fun n => (dq 0 n + q 0 n*L 0 n)*A 0 n) ∧
    HasDerivAt (fun x => ∑' n, q x n*A x n) (∑' n, (dq 0 n+q 0 n*L 0 n)*A 0 n) 0 := by
  let u (n : ℕ) := 13000*((n : ℝ)+1)^3*(16/27)^n
  have hu : Summable u := (summable_poly_geom 13000 39000 39000 13000).congr (by intro n; unfold u; ring)
  have H (x : ℝ) (hx : |x| ≤ 1/100) (n : ℕ) :
      ‖q x n*A x n‖ ≤ u n ∧ ‖(dq x n+q x n*L x n)*A x n‖ ≤ u n := by
    have ⟨ha, ha'⟩ := hA x hx n
    have ⟨hb, hb'⟩ := hq x hx n
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hm : 0 ≤ 200*((n : ℝ)+1)^2 := by positivity
    have hg : 0 ≤ ((16/27:ℝ)^n) := by positivity
    have hnl := hL x hx n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha]
    refine ⟨?_, ?_⟩
    · apply (mul_le_mul hb ha' ha hm).trans
      apply mul_le_mul_of_nonneg_right _ hg
      nlinarith [mul_nonneg hn (sq_nonneg ((n : ℝ)+1))]
    · have hsum : |dq x n+q x n*L x n| ≤ 13000*((n : ℝ)+1)^3 := calc
        _ ≤ |dq x n|+|q x n*L x n| := abs_add_le ..
        _ ≤ 200*((n : ℝ)+1)^2 + (200*((n : ℝ)+1)^2)*(64*n) := by
          rw [abs_mul]
          exact add_le_add hb' (mul_le_mul hb hnl (abs_nonneg _) hm)
        _ ≤ _ := by nlinarith [mul_nonneg hn (sq_nonneg ((n : ℝ)+1))]
      exact mul_le_mul hsum ha' ha (by positivity)
  refine ⟨fun x hx => .of_norm_bounded hu (fun n => (H x hx n).1),
    .of_norm_bounded hu (fun n => (H 0 (by norm_num) n).2), ?_⟩
  let s := Set.Ioo (-(1/100:ℝ)) (1/100)
  have hs : (0:ℝ) ∈ s := by norm_num [s]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n x => q x n*A x n)
    (g' := fun n x => (dq x n+q x n*L x n)*A x n) hu isOpen_Ioo (convex_Ioo ..).isPreconnected ?_ ?_ hs
    (.of_norm_bounded hu (fun n => (H 0 (by norm_num) n).1)) hs
  · intro n x hx
    have hx' : |x| ≤ 1/100 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    convert (hqd x n).mul (hAd x hx' n) using 1 <;> first | rfl | ring
  · intro n x hx
    exact (H x (abs_le.mpr ⟨hx.1.le,hx.2.le⟩) n).2

set_option maxHeartbeats 1500000 in
private theorem gamma_mul_three {x : ℝ} (hx : |x| ≤ 1/100) :
    Real.Gamma (1/3+x)*Real.Gamma (2/3+x)*Real.Gamma (1+x)*(3:ℝ)^(3*x) =
      Real.Gamma (1/3)*Real.Gamma (2/3)*Real.Gamma (1+3*x) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have ha : 0 < 1/3+x := by linarith
  have hb : 0 < 2/3+x := by linarith
  have hc : 0 < 1+x := by linarith
  have hd : 0 < 1+3*x := by linarith
  have he := ratio_lim ha hb hc (by norm_num : (0:ℝ)<1/3) (by norm_num : (0:ℝ)<2/3) zero_lt_one
  rw [show (1/3+x+(2/3+x)+(1+x)-1/3-2/3-1:ℝ)=3*x by ring, Real.Gamma_one,mul_one] at he
  have hn : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show n ≤ 3*n by omega) tendsto_id
  have hh := ((np_lim hd).comp hn).const_mul ((3:ℝ)^(3*x))
  have heq : ∀ᶠ n : ℕ in atTop,
      (3:ℝ)^(3*x)*np (1+3*x) (3*n) = ratio (1/3+x) (2/3+x) (1+x) (1/3) (2/3) 1 n / (n:ℝ)^(3*x) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hpp := p_triple (1/3+x) n
    have hpp' := p_triple (1/3) n
    rw [show 3*(1/3+x)=1+3*x by ring, show (1/3+x)+1/3=2/3+x by ring,
      show (1/3+x)+2/3=1+x by ring] at hpp
    norm_num only [show (3*(1/3):ℝ)=1 by norm_num, show (1/3+1/3:ℝ)=2/3 by norm_num,
      show (1/3+2/3:ℝ)=1 by norm_num] at hpp'
    unfold np ratio
    rw [show 1+3*x-1=3*x by ring, ← p_one (3*n), hpp,hpp', Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num : (0:ℝ)≤3) hnp.le]
    have hpw := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3) (3*x)
    have hpn := Real.rpow_pos_of_pos hnp (3*x)
    have hp1 := p_pos (by norm_num : (0:ℝ)<1/3) n
    have hp2 := p_pos (by norm_num : (0:ℝ)<2/3) n
    have hp3 := p_pos (by norm_num : (0:ℝ)<1) n
    have h27 : (0:ℝ)<27^n := by positivity
    field_simp <;> ring
  have hlim := tendsto_nhds_unique he (hh.congr' heq)
  have hp := mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos ha).ne' (Real.Gamma_pos_of_pos hb).ne')
    (Real.Gamma_pos_of_pos hc).ne'
  rw [mul_one_div] at hlim
  have h := (div_eq_div_iff hp (Real.Gamma_pos_of_pos hd).ne').1 hlim
  linear_combination -h

private theorem G_affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun x => Real.Gamma (a+b*x)) ((deriv Real.Gamma a)*b) 0 := by
  have h := (Real.differentiableAt_Gamma (s := a) (fun m => by have := Nat.cast_nonneg (α := ℝ) m; linarith)).hasDerivAt
  have ha' := affine_deriv a b 0
  have h' : HasDerivAt Real.Gamma (deriv Real.Gamma a) ((fun x : ℝ => a+b*x) 0) := by simpa using h
  exact h'.comp 0 ha'

private def C₀ : ℝ := 27 / (Real.Gamma (1/3)*Real.Gamma (2/3))

private theorem C₀_eq : C₀ = 27*Real.sqrt 3/(2*Real.pi) := by
  rw [C₀, gamma_thirds, div_div_eq_mul_div]

private theorem W₂_zero : W₂ 0 = C₀ := by simp [W₂,C₀,Real.Gamma_one]

set_option maxHeartbeats 1500000 in
private theorem W₂_deriv : HasDerivAt W₂ (C₀*(3*Real.log 3)) 0 := by
  have hd : HasDerivAt (fun x : ℝ => C₀ * (3:ℝ)^(3*x) *
      (Real.Gamma (1+x)^3/Real.Gamma (1+3*x))) (C₀*(3*Real.log 3)) 0 := by
    have hpow : HasDerivAt (fun x : ℝ => (3:ℝ)^(3*x)) (3*Real.log 3) 0 := by
      simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
      have hp := ((hasDerivAt_id (0:ℝ)).const_mul (3:ℝ)).mul_const (Real.log 3)
      simpa [Real.exp_zero, mul_comm, mul_left_comm] using hp.exp
    have hq := (((G_affine (a := 1) zero_lt_one 1).pow 3).div
      (G_affine (a := 1) zero_lt_one 3) (by simp [Real.Gamma_one]))
    simp only [Pi.mul_def, Pi.div_def, Pi.pow_def, one_mul, mul_zero, add_zero, Real.Gamma_one, one_pow, mul_one, div_one] at hq
    have hq' : HasDerivAt (fun x : ℝ => Real.Gamma (1+x)^3/Real.Gamma (1+3*x)) 0 0 := by
      convert hq using 1 <;> first | rfl | ring
    have h := (hpow.const_mul C₀).mul hq'
    simpa [Pi.mul_def, Real.Gamma_one] using h
  apply hd.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/100)] with x hx
  have hx' : |x| ≤ 1/100 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hx).le
  have ⟨hl,hu⟩ := abs_le.mp hx'
  have he := gamma_mul_three hx'
  unfold W₂ C₀
  have ha := Real.Gamma_pos_of_pos (show (0:ℝ)<1/3+x by linarith)
  have hb := Real.Gamma_pos_of_pos (show (0:ℝ)<2/3+x by linarith)
  have hc := Real.Gamma_pos_of_pos (show (0:ℝ)<1+3*x by linarith)
  have hd := Real.Gamma_pos_of_pos (show (0:ℝ)<1/3 by norm_num)
  have hf := Real.Gamma_pos_of_pos (show (0:ℝ)<2/3 by norm_num)
  generalize Real.Gamma (1/3+x) = A at ha he ⊢
  generalize Real.Gamma (2/3+x) = B at hb he ⊢
  generalize Real.Gamma (1+3*x) = C at hc he ⊢
  generalize Real.Gamma (1/3) = D at hd he ⊢
  generalize Real.Gamma (2/3) = E at hf he ⊢
  generalize Real.Gamma (1+x) = F at he ⊢
  generalize (3:ℝ)^(3*x) = T at he ⊢
  field_simp
  nlinarith only [congrArg (fun z : ℝ => F^2*z) he]

private theorem family₂ :
    (∀ x, |x| ≤ 1/100 → Summable (fun n => q₂ x n*B x n)) ∧
    Summable (fun n => (dq₂ 0 n+q₂ 0 n*L₂ 0 n)*B 0 n) ∧
    HasDerivAt (fun x => ∑' n, q₂ x n*B x n) (∑' n, (dq₂ 0 n+q₂ 0 n*L₂ 0 n)*B 0 n) 0 :=
  family_sum (A := B) (L := L₂) (q := q₂) (dq := dq₂)
  (fun _ hx => B_bound hx) (fun _ hx n => (L_bound hx n).1) (fun _ hx => B_deriv hx)
  (fun _ hx n => (q_bounds hx n).1) q₂_deriv

private theorem family₃ :
    (∀ x, |x| ≤ 1/100 → Summable (fun n => q₃ x n*B₃ x n)) ∧
    Summable (fun n => (dq₃ 0 n+q₃ 0 n*L₃ 0 n)*B₃ 0 n) ∧
    HasDerivAt (fun x => ∑' n, q₃ x n*B₃ x n) (∑' n, (dq₃ 0 n+q₃ 0 n*L₃ 0 n)*B₃ 0 n) 0 :=
  family_sum (A := B₃) (L := L₃) (q := q₃) (dq := dq₃)
  (fun _ hx => B₃_bound hx) (fun _ hx n => (L_bound hx n).2) (fun _ hx => B₃_deriv hx)
  (fun _ hx n => (q_bounds hx n).2) q₃_deriv

private def sum₂ (x : ℝ) : ℝ := ∑' n, q₂ x n*B x n
private def sum₃ (x : ℝ) : ℝ := ∑' n, q₃ x n*B₃ x n

private theorem sum₂_eq {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/100) : sum₂ x = W₂ x := by
  have hb := family₂.1 x (by rwa [abs_of_pos hx])
  have h : good (1/3-x) (2/3-x) (1/2-x) (2*x) := ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hd := (hb.mul_left (18:ℝ)⁻¹).congr (g := diag (1/3-x) (2/3-x) (1/2-x) (2*x)) (by
    intro n
    rw [q₂, ← diag_two hx.le hx' n]
    ring)
  rw [sum₂, ← base_two hx hx', ← diag_sum h (by linarith) hd, ← tsum_mul_left]
  exact tsum_congr fun n => (diag_two hx.le hx' n).symm

private theorem agree_right {F G : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt F a 0) (hg : HasDerivAt G b 0) (he : F =ᶠ[𝓝[>] (0:ℝ)] G) :
    F 0 = G 0 ∧ a=b := by
  have h₀ := tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  refine ⟨h₀, tendsto_nhds_unique hf.tendsto_slope_zero_right (hg.tendsto_slope_zero_right.congr' ?_)⟩
  filter_upwards [he] with x hx
  simp only [zero_add,hx,h₀]

private theorem sum₂_value_and_deriv :
    sum₂ 0 = C₀ ∧ (∑' n, (dq₂ 0 n + q₂ 0 n*L₂ 0 n)*B 0 n) = C₀*(3*Real.log 3) := by
  have he : sum₂ =ᶠ[𝓝[>] (0:ℝ)] W₂ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1/100 by norm_num))] with x hx hx'
    exact sum₂_eq hx hx'.le
  have hh := agree_right family₂.2.2 W₂_deriv he
  exact ⟨hh.1.trans W₂_zero,hh.2⟩

private def G₁ (x : ℝ) : ℝ := Real.Gamma (1-x)*Real.Gamma (1+2*x)/Real.Gamma (1+x)
private def Gₐ (a x : ℝ) : ℝ := Real.Gamma (a+x/2)/(Real.Gamma (a-x/2)*Real.Gamma (a+x))
private def W₃ (x : ℝ) : ℝ := (27+54*x)*G₁ x*Gₐ (1/3) x*Gₐ (2/3) x

private theorem G₁_deriv : HasDerivAt G₁ 0 0 := by
  have h := ((G_affine (a := 1) zero_lt_one (-1)).mul (G_affine (a := 1) zero_lt_one 2)).div
    (G_affine (a := 1) zero_lt_one 1) (by simp [Real.Gamma_one])
  simp only [Pi.mul_def,Pi.div_def,one_mul,mul_zero,add_zero,Real.Gamma_one,mul_one,one_pow,div_one,neg_one_mul] at h
  convert h using 1 <;> try rfl
  simp only [neg_zero,add_zero,Real.Gamma_one,one_mul]
  ring

private theorem Gₐ_deriv {a : ℝ} (ha : 0 < a) : HasDerivAt (Gₐ a) 0 0 := by
  have hp := Real.Gamma_pos_of_pos ha
  have h := (G_affine ha (1/2)).div ((G_affine ha (-1/2)).mul (G_affine ha 1)) (by simp; positivity)
  simp only [Pi.mul_def,Pi.div_def,one_mul,mul_zero,add_zero] at h
  convert h using 1 <;> try rfl
  · funext x
    change Real.Gamma (a+x/2)/(Real.Gamma (a-x/2)*Real.Gamma (a+x)) = _
    rw [show (a-x/2:ℝ)=a+(-1/2)*x by ring, show (a+x/2:ℝ)=a+(1/2)*x by ring]
  · symm
    apply div_eq_zero_iff.mpr
    left
    ring

private theorem W₃_zero : W₃ 0 = C₀ := by
  have h1 := Real.Gamma_pos_of_pos (show (0:ℝ)<1/3 by norm_num)
  have h2 := Real.Gamma_pos_of_pos (show (0:ℝ)<2/3 by norm_num)
  simp only [W₃,G₁,Gₐ,C₀,mul_zero,sub_zero,add_zero,Real.Gamma_one,mul_one,div_one,zero_div]
  field_simp

private theorem W₃_deriv : HasDerivAt W₃ (2*C₀) 0 := by
  have h1 := Real.Gamma_pos_of_pos (show (0:ℝ)<1/3 by norm_num)
  have h2 := Real.Gamma_pos_of_pos (show (0:ℝ)<2/3 by norm_num)
  have h := (((affine_deriv 27 54 0).mul G₁_deriv).mul (Gₐ_deriv (by norm_num : (0:ℝ)<1/3))).mul
    (Gₐ_deriv (by norm_num : (0:ℝ)<2/3))
  unfold W₃
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply, G₁,Gₐ,C₀,mul_zero,sub_zero,add_zero,Real.Gamma_one,mul_one,div_one,zero_div,zero_mul,zero_add]
  field_simp <;> ring

private def row₃ (x : ℝ) : ℕ → ℝ := f (1/3+2*x) (2/3+2*x) (1/2+3*x) (-3*x) 0
private def ref₃ (x : ℝ) : ℕ → ℝ := f (1/3+x/2) (2/3+x/2) (1/2) 0 0

set_option maxHeartbeats 1500000 in
private theorem ref₃_eval {x : ℝ} (hx : x < 0) (hx' : -(1/100 : ℝ) ≤ x) :
    (18+54*x)*(∑' j, ref₃ x j) = W₃ x := by
  let a := (1/3+x/2 : ℝ)
  let b := (2/3+x/2 : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hd : 0 < 1/2-a-b+1/2 := by dsimp [a,b]; linarith
  have hc : 0 < a+b-1/2 := by dsimp [a,b]; linarith
  unfold ref₃
  change (18+54*x)*(∑' j, f a b (1/2) 0 0 j) = W₃ x
  rw [watson ha hb (by norm_num) hc hd, rowLimit_zero (by norm_num),rowLimit_zero hc]
  have h₁ : (1+1/2-a-b+1/2)=1-x := by dsimp [a,b]; ring
  have h₂ : (1/2-a+1/2)=2/3-x/2 := by dsimp [a]; ring
  have h₃ : (1/2-b+1/2)=1/3-x/2 := by dsimp [b]; ring
  have h₄ : 2*(a+b-1/2)=1+2*x := by dsimp [a,b]; ring
  have h₅ : a+b+1/2=3/2+x := by dsimp [a,b]; ring
  have h₆ : a+b-1/2=1/2+x := by dsimp [a,b]; ring
  have h₇ : 2*a=2/3+x := by dsimp [a]; ring
  have h₈ : 2*b=4/3+x := by dsimp [b]; ring
  have h₉ : 1+(a+b-1/2)-a-b+1/2=1 := by ring
  have h₁₀ : a+b-1/2+1/2=1+x := by dsimp [a,b]; ring
  have h₁₁ : a+b-1/2-a+1/2=b := by ring
  have h₁₂ : a+b-1/2-b+1/2=a := by ring
  simp only [h₁,h₂,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,
    show (1/2+1/2:ℝ)=1 by norm_num,Real.Gamma_one,one_mul,mul_one]
  rw [h₆]
  have hp : 0 < 1/2+x := by linarith
  have hp' : 0 < 1/3+x := by linarith
  rw [show Real.Gamma (3/2+x) = (1/2+x)*Real.Gamma (1/2+x) by
    rw [← Real.Gamma_add_one hp.ne']; congr 1; ring,
    show Real.Gamma (4/3+x) = (1/3+x)*Real.Gamma (1/3+x) by
    rw [← Real.Gamma_add_one hp'.ne']; congr 1; ring]
  unfold W₃ G₁ Gₐ
  change _ = (27+54*x)*_*(Real.Gamma a/_)*(Real.Gamma b/_)
  have hg (u : ℝ) (hu : 0 < u) : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  have hA := hg (1+x) (by linarith)
  have hB := hg (1/3-x/2) (by linarith)
  have hC := hg (2/3-x/2) (by linarith)
  have hD := hg (1/3+x) hp'
  have hE := hg (2/3+x) (by linarith)
  have hF := hg (1/2+x) hp
  have hG := hg a ha
  have hH := hg b hb
  generalize Real.Gamma (1+x) = A at hA ⊢
  generalize Real.Gamma (1/3-x/2) = B at hB ⊢
  generalize Real.Gamma (2/3-x/2) = C at hC ⊢
  generalize Real.Gamma (1/3+x) = D at hD ⊢
  generalize Real.Gamma (2/3+x) = E at hE ⊢
  generalize Real.Gamma (1/2+x) = F at hF ⊢
  generalize Real.Gamma a = G at hG ⊢
  generalize Real.Gamma b = H at hH ⊢
  have hI : 0 < 3*x+1 := by linarith
  field_simp (disch := first | positivity | linarith)
  ring

/-- A symmetric shift of the two lower parameters affects the sum to second order. -/
private def Z (x : ℝ) (n : ℕ) : ℝ := p (1-3*x) n*p (1+3*x) n/(p 1 n)^2

set_option maxHeartbeats 1500000 in
private theorem Z_bounds {x : ℝ} (hx : |x| ≤ 1/100) (n : ℕ) :
    1-18*x^2 ≤ Z x n ∧ Z x n ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hp (n : ℕ) : 0 < Z x n := by
    unfold Z
    have := p_pos (show 0 < 1-3*x by linarith) n
    have := p_pos (show 0 < 1+3*x by linarith) n
    have := p_pos zero_lt_one n
    positivity
  suffices hh : 1-18*x^2*(1-1/((n:ℝ)+1)) ≤ Z x n ∧ Z x n ≤ 1 by
    refine ⟨le_trans ?_ hh.1,hh.2⟩
    have hp' : 0 ≤ 1/((n:ℝ)+1) := by positivity
    nlinarith [mul_nonneg (sq_nonneg x) hp']
  induction n with
  | zero => norm_num [Z]
  | succ n ih =>
    have he : Z x (n+1) = Z x n*(1-(3*x/((n:ℝ)+1))^2) := by
      unfold Z
      rw [p_succ,p_succ,p_succ]
      have := p_pos (show (0:ℝ)<1 by norm_num) n
      have hN : 0 < (n:ℝ)+1 := by positivity
      have hN' : 0 < 1+(n:ℝ) := by positivity
      field_simp
      ring
    have hΔ : (3*x/((n:ℝ)+1))^2 ≤ 18*x^2*(1/((n:ℝ)+1)-1/((n:ℝ)+2)) := by
      have h₁ : 0 < (n:ℝ)+1 := by positivity
      have h₂ : 0 < (n:ℝ)+2 := by positivity
      rw [show 1/((n:ℝ)+1)-1/((n:ℝ)+2) = 1/(((n:ℝ)+1)*((n:ℝ)+2)) by field_simp; ring,
        div_pow,mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ (n:ℝ)*((n:ℝ)+1) by positivity)]
    rw [he]
    refine ⟨?_, (mul_le_of_le_one_right (hp n).le (by nlinarith [sq_nonneg (3*x/((n:ℝ)+1))])).trans ih.2⟩
    have hm := mul_le_of_le_one_left (sq_nonneg (3*x/((n:ℝ)+1))) ih.2
    rw [Nat.cast_succ, show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    nlinarith only [ih.1,hΔ,hm]

private theorem row_adjust {x : ℝ} (hx : x < 0) (hx' : -(1/100 : ℝ) ≤ x) (j : ℕ) :
    ref₃ x j = Z x j*row₃ x j := by
  unfold row₃ ref₃ f w Z
  simp only [Nat.cast_zero, add_zero, Nat.zero_add, p_zero, pow_zero, mul_one, one_mul, Nat.mul_zero]
  simp only [show 1/2-(1/3+x/2)-(2/3+x/2)+1/2=-x by ring,
    show 1/2+3*x-(1/3+2*x)-(2/3+2*x)+1/2=-x by ring,
    show 2*(1/3+x/2)=2/3+x by ring,show 2*(2/3+x/2)=4/3+x by ring,
    show (2*(1/2):ℝ)=1 by norm_num,
    show 1/3+x/2+(2/3+x/2)+1/2=3/2+x by ring,
    show 1/2+3*x+(-3*x)=1/2 by ring,
    show 2*(1/3+2*x)+(-3*x)=2/3+x by ring,show 2*(2/3+2*x)+(-3*x)=4/3+x by ring,
    show 2*(1/2+3*x)+(-3*x)=1+3*x by ring,
    show 1+(-3*x)=1-3*x by ring,
    show 1/3+2*x+(2/3+2*x)+1/2+(-3*x)=3/2+x by ring]
  have h₁ := p_pos (show 0 < 1-3*x by linarith) j
  have h₂ := p_pos (show 0 < 1+3*x by linarith) j
  have h₃ := p_pos (show 0 < 3/2+x by linarith) j
  have h₄ := p_pos zero_lt_one j
  generalize p (1-3*x) j = A at h₁ ⊢
  generalize p (1+3*x) j = B at h₂ ⊢
  field_simp <;> ring

set_option maxHeartbeats 1500000 in
private theorem sum₃_bounds {x : ℝ} (hx : x < 0) (hx' : -(1/100 : ℝ) ≤ x) :
    (1-18*x^2)*sum₃ x ≤ W₃ x ∧ W₃ x ≤ sum₃ x := by
  have hx'' : |x| ≤ 1/100 := abs_le.mpr ⟨hx', by linarith⟩
  have hb := family₃.1 x hx''
  have h : good (1/3+2*x) (2/3+2*x) (1/2+3*x) (-3*x) :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hd : 0 < (1/2+3*x)-(1/3+2*x)-(2/3+2*x)+1/2 := by linarith
  have hm : 0 < 18+54*x := by linarith
  have hdiag := (hb.mul_left ((18+54*x)⁻¹)).congr (g := diag (1/3+2*x) (2/3+2*x) (1/2+3*x) (-3*x)) (by
    intro n
    rw [← diag_three hx.le hx' n]
    rw [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul])
  have he : sum₃ x = (18+54*x)*∑' j, row₃ x j := by
    rw [row₃, ← diag_sum h hd hdiag, ← tsum_mul_left]
    exact tsum_congr fun n => (diag_three hx.le hx' n).symm
  have hR : Summable (row₃ x) := f_summable h 0 (by simpa using hd)
  have hS : Summable (ref₃ x) := f_summable (by
    exact ⟨by linarith, by linarith, by norm_num, by rfl, by linarith⟩) 0 (by push_cast; linarith)
  have hB (j : ℕ) : 0 ≤ row₃ x j := by
    unfold row₃ f
    exact mul_nonneg (by simpa using hd.le) (w_pos h 0 j).le
  have hLo := ((hR.mul_left (1-18*x^2)).tsum_le_tsum (g := ref₃ x) (fun j => by
    rw [row_adjust hx hx']; exact mul_le_mul_of_nonneg_right (Z_bounds hx'' j).1 (hB j)) hS)
  have hHi := hS.tsum_le_tsum (g := row₃ x) (fun j => by
    rw [row_adjust hx hx']; exact mul_le_of_le_one_left (hB j) (Z_bounds hx'' j).2) hR
  rw [tsum_mul_left] at hLo
  rw [he, ← ref₃_eval hx hx']
  refine ⟨?_,mul_le_mul_of_nonneg_left hHi hm.le⟩
  simpa only [mul_left_comm (1-18*x^2) (18+54*x)] using mul_le_mul_of_nonneg_left hLo hm.le

private theorem sum₃_derivative :
    (∑' n, (dq₃ 0 n+q₃ 0 n*L₃ 0 n)*B₃ 0 n) = 2*C₀ := by
  have h₀ : sum₃ 0 = W₃ 0 := by
    rw [W₃_zero, ← sum₂_value_and_deriv.1]
    exact tsum_congr fun n => by simp [q₂,q₃,B₃_zero]
  have he : ∀ᶠ x in 𝓝[<] (0:ℝ), (1-18*x^2)*sum₃ x ≤ W₃ x ∧ W₃ x ≤ sum₃ x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show -(1/100:ℝ)<0 by norm_num))] with x hx hx'
    exact sum₃_bounds hx hx'.le
  let d := ∑' n, (dq₃ 0 n+q₃ 0 n*L₃ 0 n)*B₃ 0 n
  have hD : HasDerivAt sum₃ d 0 := family₃.2.2
  have hcut : HasDerivAt (fun x : ℝ => 1-18*x^2) 0 0 := by
    simpa [Pi.sub_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (((hasDerivAt_id (0:ℝ)).pow 2).const_mul 18)
  have hmul : HasDerivAt (fun x => (1-18*x^2)*sum₃ x) d 0 := by simpa [Pi.mul_def] using hcut.mul hD
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto hD.tendsto_slope_zero_left W₃_deriv.tendsto_slope_zero_left
    filter_upwards [he,self_mem_nhdsWithin] with x hb hx
    simp only [zero_add, smul_eq_mul, ← div_eq_inv_mul, h₀]
    exact (div_le_div_right_of_neg (show x<0 from hx)).2 (sub_le_sub_right hb.2 _)
  · apply le_of_tendsto_of_tendsto W₃_deriv.tendsto_slope_zero_left hmul.tendsto_slope_zero_left
    filter_upwards [he,self_mem_nhdsWithin] with x hb hx
    simp only [zero_add,smul_eq_mul,← div_eq_inv_mul,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,one_mul,h₀]
    exact (div_le_div_right_of_neg (show x<0 from hx)).2 (sub_le_sub_right hb.1 _)

private theorem L₂_zero (n : ℕ) : L₂ 0 n =
    2*(harmonic (4*n):ℝ)-harmonic (2*n)-3*harmonic n := by
  have h₁ := H_double (by norm_num : (0:ℝ)<1/4) n
  have h₂ := H_double (by norm_num : (0:ℝ)<1/2) (2*n)
  norm_num only [show (1/4+1/2:ℝ)=3/4 by norm_num, show (2*(1/4):ℝ)=1/2 by norm_num,
    show (1/2+1/2:ℝ)=1 by norm_num, show (2*(1/2):ℝ)=1 by norm_num,
    show 2*(2*n)=4*n by omega, H_one] at h₁ h₂
  simp only [L₂,zero_div,add_zero,mul_zero,H_one]
  linear_combination h₁/2+h₂

private theorem L₃_zero (n : ℕ) : L₃ 0 n =
    3*(harmonic (3*n):ℝ)-2*harmonic (2*n)+3*harmonic n + 2 - 2/(2*(n:ℝ)+1) := by
  have h₁ := H_triple (by norm_num : (0:ℝ)<1/3) n
  have h₂ := H_double (by norm_num : (0:ℝ)<1/2) n
  have h₃ := H_shift (1/2) n
  norm_num only [show (1/3+1/3:ℝ)=2/3 by norm_num, show (1/3+2/3:ℝ)=1 by norm_num,
    show (3*(1/3):ℝ)=1 by norm_num, show (1/2+1/2:ℝ)=1 by norm_num,
    show (2*(1/2):ℝ)=1 by norm_num, show (1/2+1:ℝ)=3/2 by norm_num, H_one] at h₁ h₂ h₃
  have h₄ : (1/2+(n:ℝ))⁻¹ = 2/(2*(n:ℝ)+1) := by
    have h : 0 < 1/2+(n:ℝ) := by positivity
    have h' : 0 < 2*(n:ℝ)+1 := by positivity
    field_simp
    ring
  rw [h₄] at h₃
  simp only [L₃,sub_zero,add_zero,mul_zero,H_one]
  linear_combination h₁-h₂-h₃

open OMA.S_mo_456433 (c)

private theorem first_sum : HasSum (fun n : ℕ => P n*c n) C₀ := by
  have ha := family₂.1 0 (by norm_num)
  have he (n : ℕ) : q₂ 0 n*B 0 n = P n*c n := by simp [q₂,B_zero]
  have h := ha.hasSum
  change HasSum _ (sum₂ 0) at h
  rw [sum₂_value_and_deriv.1] at h
  exact h.congr (fun s => sum_congr rfl (fun n _ => he n))

private theorem second_sum :
    HasSum (fun n : ℕ => c n * (P n*(2*(harmonic (4*n):ℝ)-harmonic (2*n)-3*harmonic n)+60*n+26))
      (C₀*(3*Real.log 3)) := by
  have h := family₂.2.1.hasSum
  rw [sum₂_value_and_deriv.2] at h
  apply h.congr
  intro s
  refine sum_congr rfl fun n _ => ?_
  simp only [L₂_zero,B_zero,q₂,dq₂,mul_zero,add_zero]
  ring

private theorem third_sum :
    HasSum (fun n : ℕ => c n * (P n*(3*(harmonic (3*n):ℝ)-2*harmonic (2*n)+3*harmonic n)-
      (108*(n:ℝ)^2+92*n+23)/(2*n+1))) 0 := by
  have h := family₃.2.1.hasSum
  rw [sum₃_derivative] at h
  have h' := h.sub (first_sum.mul_left 2)
  rw [sub_self] at h'
  apply h'.congr
  intro s
  refine sum_congr rfl fun n _ => ?_
  simp only [Pi.sub_apply, B₃_zero,B_zero,L₃_zero,q₃,dq₃,mul_zero,sub_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0)]
  unfold P
  have hpos : 0 < 2*(n:ℝ)+1 := by positivity
  field_simp
  ring

end
end OMA.Mo456433

open OMA.Mo456433 in
theorem OMA.solution : type_of% @OMA.S_mo_456433.main := by
  refine ⟨?_, ?_, third_sum⟩
  · simpa only [P,C₀_eq] using first_sum
  · have h : C₀*(3*Real.log 3) = 81*Real.sqrt 3*Real.log 3/(2*Real.pi) := by
      rw [C₀_eq]
      ring
    simpa only [P,h] using second_sum
