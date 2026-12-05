import OMAStatements.S_oeis_a193418

namespace OMA.S_oeis_a193418.Proof

open scoped NNReal
open Polynomial Filter

private def agrees (n : Nat) (p q : Polynomial ℝ≥0) : Prop :=
  ∀ i < n, p.coeff i=q.coeff i

private theorem mul_agrees {n : Nat} {p p' q q' : Polynomial ℝ≥0}
    (a : agrees n p p') (b : agrees n q q') : agrees n (p*q) (p'*q') := by
  intro i hi
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ij h
  have ds : ij.1+ij.2=i := by simpa using h
  rw [a ij.1 (by omega),b ij.2 (by omega)]

private theorem tree_step {n : Nat} {p q : Polynomial ℝ≥0} (h : agrees n p q) :
    agrees (n+1) (1+C (1/3)*X*(p^3+C 2*p.comp (X^3)))
      (1+C (1/3)*X*(q^3+C 2*q.comp (X^3))) := by
  have cube : agrees n (p^3) (q^3) := by simpa [pow_succ] using mul_agrees (mul_agrees h h) h
  intro i hi
  rw [show C (1/3:ℝ≥0)*X=X*C (1/3) by ring]
  simp only [mul_assoc,coeff_add]
  cases i with
  | zero => simp
  | succ i =>
    simp only [coeff_X_mul,coeff_C_mul,coeff_add]
    rw [cube i (by omega),← expand_eq_comp_X_pow,← expand_eq_comp_X_pow,
      coeff_expand (by decide : 0 < 3),coeff_expand (by decide : 0 < 3),h (i/3) (by omega)]

private theorem spine_step {n : Nat} {p q b c : Polynomial ℝ≥0}
    (h : agrees n p q) (a : agrees n b c) :
    agrees (n+1) (1+X*p^2*b) (1+X*q^2*c) := by
  have two : agrees n (p^2*b) (q^2*c) := by simpa [pow_two] using mul_agrees (mul_agrees h h) a
  intro i hi
  simp only [mul_assoc,coeff_add]
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_X_mul,two i (by omega)]

private theorem stable_step (h : Nat) :
    agrees (h+1) (planted h) (planted (h+1)) ∧ agrees (h+1) (spine h) (spine (h+1)) := by
  induction h with
  | zero =>
    constructor <;> intro i hi <;> have e : i=0 := by omega
    all_goals subst i; simp [planted,spine]
  | succ h ih => exact ⟨tree_step ih.1,spine_step ih.1 ih.2⟩

/-- No future height iteration can change the coefficient being used
for A005960. -/
theorem stable_coefficient (n h : Nat) (nh : n ≤ h) :
    (spine h).coeff n=(spine n).coeff n := by
  induction h,nh using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact ((stable_step k).2 n (by omega)).symm.trans ih

private noncomputable def val (p : Polynomial ℝ≥0) (x : ℝ≥0) : ℝ := ((p.eval x : ℝ≥0) : ℝ)

private theorem val_nonneg (p : Polynomial ℝ≥0) (x : ℝ≥0) : 0 ≤ val p x := (p.eval x).property

private theorem tree_rule (h : Nat) (x : ℝ≥0) :
    val (planted (h+1)) x=1+(x:ℝ)/3*(val (planted h) x^3+2*val (planted h) (x^3)) := by
  simp [val,planted,eval_comp]
  ring_nf; simp

private theorem spine_rule (h : Nat) (x : ℝ≥0) :
    val (spine (h+1)) x=1+(x:ℝ)*val (planted h) x^2*val (spine h) x := by
  simp [val,spine]

private theorem small (h : Nat) (x : ℝ≥0) (hx : (x:ℝ) ≤ 1/50) :
    val (planted h) x ≤ 21/20 := by
  induction h generalizing x with
  | zero => norm_num [val,planted]
  | succ h ih =>
    have p : (x:ℝ) ≤ 1 := by linarith
    have cub : (x:ℝ)^3 ≤ (x:ℝ) := by
      have t : (x:ℝ)^3 ≤ (x:ℝ)^1 := pow_le_pow_of_le_one x.property p (by decide : 1 ≤ 3)
      rwa [pow_one] at t
    have x3 : ((x^3:ℝ≥0):ℝ) ≤ 1/50 := by simpa using cub.trans hx
    rw [tree_rule]
    calc
      _ ≤ 1+(1/50:ℝ)/3*((21/20:ℝ)^3+2*(21/20:ℝ)) := by
        have a := ih x hx
        have b := ih (x^3) x3
        have c := pow_le_pow_left₀ (val_nonneg (planted h) x) a 3
        have d : 0 ≤ val (planted h) x^3+2*val (planted h) (x^3) :=
          add_nonneg (pow_nonneg (val_nonneg _ _) _) (mul_nonneg (by norm_num) (val_nonneg _ _))
        have est := mul_le_mul (show (x:ℝ)/3 ≤ (1/50:ℝ)/3 by linarith)
          (show val (planted h) x^3+2*val (planted h) (x^3) ≤ (21/20:ℝ)^3+2*(21/20:ℝ) by linarith)
          d (by norm_num)
        linarith only [est]
      _ ≤ _ := by norm_num

private noncomputable def r : ℝ≥0 := 4/15
private theorem r_value : (r:ℝ)=4/15 := by norm_num [r]
private theorem tree_bound (h : Nat) : val (planted h) r ≤ 3/2 := by
  induction h with
  | zero => norm_num [val,planted]
  | succ h ih =>
    rw [tree_rule,r_value]
    have sm := small h (r^3) (by norm_num [r])
    calc
      _ ≤ 1+(4/15:ℝ)/3*((3/2:ℝ)^3+2*(21/20:ℝ)) := by
        gcongr; exact val_nonneg _ _
      _ ≤ _ := by norm_num

private theorem spine_bound (h : Nat) : val (spine h) r ≤ 5/2 := by
  induction h with
  | zero => norm_num [val,spine]
  | succ h ih =>
    rw [spine_rule,r_value]
    calc
      _ ≤ 1+(4/15:ℝ)*(3/2:ℝ)^2*(5/2:ℝ) := by
        have tree := tree_bound h
        gcongr <;> exact val_nonneg _ _
      _ ≤ _ := by norm_num

private theorem single_coeff (p : Polynomial ℝ≥0) (n : Nat) :
    p.coeff n*r^n ≤ p.eval r := by
  let d := max (p.natDegree+1) (n+1)
  rw [eval_eq_sum_range' (n:=d) (by dsimp [d]; omega)]
  have hn : n ∈ Finset.range d := Finset.mem_range.mpr (by dsimp [d]; omega)
  exact Finset.single_le_sum (f:=fun i => p.coeff i*r^i) (fun i _ => bot_le) hn

theorem chemical_bound (n : Nat) : chemical n ≤ (5/2:ℝ)*(15/4:ℝ)^n := by
  have hc := single_coeff (spine n) n
  have ce : chemical n*(4/15:ℝ)^n ≤ val (spine n) r := by
    unfold chemical val
    rw [← r_value]
    exact_mod_cast hc
  have e := mul_le_mul_of_nonneg_right (ce.trans (spine_bound n)) (show (0:ℝ) ≤ (15/4:ℝ)^n by positivity)
  rwa [mul_assoc,← mul_pow,show (4/15:ℝ)*(15/4)=1 by norm_num,one_pow,mul_one] at e

private theorem ordinary_bound (n : Nat) : comparison n ≤ 9*3^n := by
  have sum_bound (m : Nat) : (∑ i ∈ Finset.range m, 3^i) ≤ 3^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ]
      omega
  calc comparison n ≤ ∑ i ∈ Finset.range (n+2), 3^i := by
         apply Finset.sum_le_sum
         intro i _
         exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
       _ ≤ _ := by simpa [pow_add,mul_comm] using sum_bound (n+2)

private theorem diff_bound (n : Nat) :
    |chemical n-comparison n| ≤ 12*(15/4:ℝ)^n := by
  have a := chemical_bound n
  have b : (comparison n:ℝ) ≤ 9*(3:ℝ)^n := by exact_mod_cast ordinary_bound n
  have c : (3:ℝ)^n ≤ (15/4:ℝ)^n := by gcongr; norm_num
  have p := val_nonneg (spine n) r
  have nn : 0 ≤ chemical n := ((spine n).coeff n).property
  have nc : (0:ℝ) ≤ comparison n := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [a,b,c,nn,nc,pow_nonneg (by norm_num : (0:ℝ) ≤ 15/4) n]

private theorem log_bound (n : Nat) :
    Real.log (chemical n-comparison n) ≤ Real.log 12+(n:ℝ)*Real.log (15/4) := by
  by_cases zero : chemical n-comparison n=0
  · rw [zero,Real.log_zero]
    positivity
  have l := Real.log_le_log (abs_pos.mpr zero) (diff_bound n)
  rwa [Real.log_abs,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at l

theorem wrong_exponential_rate :
    ¬ Tendsto (fun n : Nat => Real.log (chemical n-comparison n)/
      (Real.log 2*(2*(n:ℝ)-11))) atTop (nhds 1) := by
  intro claim
  have small (v : ℝ) : Tendsto (fun n : Nat => v/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat v
  have scale : Tendsto (fun n : Nat => Real.log 2*(2-11/(n:ℝ))) atTop (nhds (Real.log 2*2)) := by
    simpa using (tendsto_const_nhds (x:=Real.log 2)).mul
      ((tendsto_const_nhds (x:=(2:ℝ))).sub (small 11))
  have actual : Tendsto (fun n : Nat => Real.log (chemical n-comparison n)/(n:ℝ))
      atTop (nhds (Real.log 2*2)) := by
    apply (show Tendsto _ _ (nhds (Real.log 2*2)) by simpa using claim.mul scale).congr'
    filter_upwards [eventually_ge_atTop 6] with n hn
    have nn : (6:ℝ) ≤ n := by exact_mod_cast hn
    have d : 2*(n:ℝ)-11≠0 := by linarith
    have l : Real.log 2≠0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  have up : Tendsto (fun n : Nat => Real.log 12/(n:ℝ)+Real.log (15/4)) atTop
      (nhds (Real.log (15/4))) := by simpa using (small (Real.log 12)).add_const (Real.log (15/4))
  have contra := le_of_tendsto_of_tendsto' actual up (fun n => by
    by_cases z : n=0
    · subst n
      simp
      positivity
    · have pos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero z
      rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
      simpa [mul_comm] using log_bound n)
  have lt : Real.log (15/4)<Real.log (2^2) :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_pow] at lt
  norm_num at lt
  linarith

end OMA.S_oeis_a193418.Proof

open OMA.S_oeis_a193418.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a193418.main) := by
  exact wrong_exponential_rate
