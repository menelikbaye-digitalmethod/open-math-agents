import OMAStatements.S_oeis_a392058

namespace OMA.P392058

open OMA.S_oeis_a392058 PowerSeries

private noncomputable abbrev D := PowerSeries.derivative ℚ

private noncomputable def val (F : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ)*coeff n F

private theorem fac_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'

private theorem v_zero (F : PowerSeries ℚ) : val F 0=constantCoeff F := by simp [val]

private theorem ext_v {F L : PowerSeries ℚ} (h : ∀ n, val F n=val L n) : F=L := by
  ext n
  exact (mul_left_cancel₀ (fac_ne n)) (h n)

private theorem v_der (F : PowerSeries ℚ) (n : ℕ) : val (D F) n = val F (n+1) := by
  simp only [val,coeff_derivative,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

private theorem v_exp (n : ℕ) : val (exp ℚ) n=1 := by
  simp [val,coeff_exp]
  exact mul_inv_cancel₀ (fac_ne n)

private theorem product (F L : PowerSeries ℚ) (n : ℕ) : val (F*L) n =
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ)*val F j*val L (n-j) := by
  rw [val,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j L) n,Finset.mul_sum]
  simp only [val]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := by have h := Finset.mem_range.mp hj; omega
  have h : (n.choose j : ℚ)*(j.factorial : ℚ)*((n-j).factorial : ℚ)=(n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [← h]
  ring

private theorem product_der (S R : PowerSeries ℚ) (k : ℕ) : val (D (S*R)) k =
    val R (k+1)*val S 0 +
      ∑ j ∈ Finset.range (k+1), ((k+1).choose j : ℚ)*val R j*val S (k+1-j) := by
  rw [v_der,mul_comm S R,product,Finset.sum_range_succ]
  simp [add_comm]

private theorem zero_entry (k : ℕ) : entry 0 k=1 := by rw [entry]

private theorem next_entry (n k : ℕ) : entry (n+1) k=entry n (k+1) +
    ∑ j ∈ Finset.range (k+1), (k+1).choose j * entry n j * entry (k-j) 0 := by
  rw [entry,Fin.sum_univ_eq_sum_range (fun j => (k+1).choose j * entry n j * entry (k-j) 0) (k+1)]

private noncomputable def R (n : ℕ) : PowerSeries ℚ := mk fun k => (entry n k : ℚ)/k.factorial

private theorem v_row (n k : ℕ) : val (R n) k=(entry n k : ℚ) := by
  simp only [val,R,coeff_mk]
  field_simp [fac_ne]

private theorem v_G_zero : val G 0=1 := by simp [val,G]

private theorem v_G_next (n : ℕ) : val G (n+1)=(entry n 0 : ℚ) := by
  simp only [val,G,coeff_mk]
  field_simp [fac_ne]

private theorem cc_G : constantCoeff G=1 := by rw [← v_zero,v_G_zero]

private theorem row_zero : R 0=exp ℚ := ext_v (fun k => by rw [v_row,v_exp,zero_entry]; norm_num)

private theorem row_step (n : ℕ) : D (G*R n)=R (n+1) := by
  apply ext_v
  intro k
  rw [product_der,v_G_zero,mul_one,v_row,v_row,next_entry]
  push_cast
  apply congrArg (fun t : ℚ => (entry n (k+1) : ℚ)+t)
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [show k+1-j=(k-j)+1 by omega,v_G_next,v_row]

private theorem cc_primitive (S : PowerSeries ℚ) : constantCoeff (primitive S)=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [primitive]

private theorem d_primitive (S : PowerSeries ℚ) : D (primitive S) = S⁻¹ := by
  ext n
  simp only [coeff_derivative,primitive,coeff_mk,Nat.cast_succ]
  have hn : (n:ℚ)+1≠0 := by positivity
  field_simp

private theorem cc_comp (S F : PowerSeries ℚ) : constantCoeff (subst (primitive S) F)=constantCoeff F := by
  have hs := HasSubst.of_constantCoeff_zero' (cc_primitive S)
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst' hs,finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro n hn
    simp [coeff_zero_eq_constantCoeff,cc_primitive,zero_pow hn]

private noncomputable def jet (F : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => F
  | n+1 => D (jet F n)

private theorem v_jet (F : PowerSeries ℚ) (n k : ℕ) : val (jet F n) k=val F (k+n) := by
  induction n generalizing k with
  | zero => simp [jet]
  | succ n ih => rw [jet,v_der,ih,show k+1+n=k+(n+1) by omega]

private theorem comp_step (S : PowerSeries ℚ) (hs : constantCoeff S=1) (n : ℕ) :
    S*D (subst (primitive S) (jet S n)) = subst (primitive S) (jet S (n+1)) := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (cc_primitive S)),d_primitive,jet]
  have hu := PowerSeries.mul_inv_cancel S (by rw [hs]; norm_num)
  linear_combination (subst (primitive S) (D (jet S n)))*hu

private theorem comp_value (S : PowerSeries ℚ) (n : ℕ) :
    val (subst (primitive S) (jet S n)) 0 = val S n := by
  rw [v_zero,cc_comp,← v_zero,v_jet,Nat.zero_add]

private theorem tower (S : PowerSeries ℚ) (hs : constantCoeff S=1)
    (f g : ℕ → PowerSeries ℚ) (hf : ∀ n, S*D (f n)=f (n+1)) (hg : ∀ n, S*D (g n)=g (n+1))
    (hc : ∀ n, val (f n) 0 = val (g n) 0) : ∀ n, f n=g n := by
  have recover (v w : PowerSeries ℚ) (h : S*v=w) : v=S⁻¹*w := by
    rw [← h,← mul_assoc,mul_comm S⁻¹ S,PowerSeries.mul_inv_cancel S (by rw [hs]; norm_num),one_mul]
  have coeffs : ∀ k n : ℕ, val (f n) k = val (g n) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n
      cases k with
      | zero => exact hc n
      | succ k =>
        rw [← v_der,← v_der,recover _ _ (hf n),recover _ _ (hg n),product,product]
        apply Finset.sum_congr rfl
        intro j _
        rw [ih (k-j) (by omega) (n+1)]
  intro n
  exact ext_v (fun k => coeffs k n)

private noncomputable def U : ℕ → PowerSeries ℚ
  | 0 => exp ℚ
  | n+1 => G*R n

private theorem U_step : ∀ n, G*D (U n)=U (n+1)
  | 0 => by simp [U,derivative_exp,row_zero]
  | n+1 => by rw [U,U,row_step]

private theorem U_zero : ∀ n, val (U n) 0=val G n
  | 0 => by rw [U,v_exp,v_G_zero]
  | n+1 => by rw [U,v_zero,map_mul,cc_G,one_mul,← v_zero,v_row,v_G_next]

private theorem existence : realizes G := by
  refine ⟨cc_G,?_⟩
  have h := tower G cc_G (fun n => subst (primitive G) (jet G n)) U (comp_step G cc_G) U_step
    (fun n => (comp_value G n).trans (U_zero n).symm) 0
  exact h

private noncomputable def rowOf (S : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => exp ℚ
  | n+1 => D (S*rowOf S n)

private theorem rows_comp (S : PowerSeries ℚ) (hs : realizes S) : ∀ n,
    S*rowOf S n = subst (primitive S) (jet S (n+1))
  | 0 => by
      have e := comp_step S hs.1 0
      rw [show jet S 0=S by rfl,hs.2,derivative_exp] at e
      exact e
  | n+1 => by rw [rowOf,rows_comp S hs n,comp_step S hs.1]

private theorem source_col (S : PowerSeries ℚ) (hs : realizes S) (n : ℕ) :
    val (rowOf S n) 0 = val S (n+1) := by
  have e := congrArg (val · 0) (rows_comp S hs n)
  rw [v_zero,map_mul,hs.1,one_mul,comp_value] at e
  simpa only [v_zero] using e

private theorem agree (S : PowerSeries ℚ) (hs : realizes S) :
    ∀ n k : ℕ, val (rowOf S n) k = (entry n k : ℚ)
  | 0,k => by rw [rowOf,v_exp,zero_entry]; norm_num
  | n+1,k => by
      rw [rowOf,product_der,show val S 0=1 from (v_zero S).trans hs.1,mul_one,agree S hs n (k+1),next_entry]
      push_cast
      apply congrArg (fun z : ℚ => (entry n (k+1) : ℚ)+z)
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [show k+1-j=(k-j)+1 by omega,← source_col S hs (k-j),agree S hs n j,agree S hs (k-j) 0]
termination_by n k => (n+k,n)
decreasing_by
  all_goals first
    | apply Prod.Lex.left; omega
    | rw [show n+(k+1)=n.succ+k by omega]; apply Prod.Lex.right; omega

private theorem controls :
    [entry 0 0,entry 1 0,entry 2 0,entry 3 0,entry 4 0,entry 5 0] =
      [1,2,7,38,292,2975] := by
  norm_num [next_entry,zero_entry,Finset.sum_range_succ]
  decide

theorem solution : type_of% @OMA.S_oeis_a392058.main := by
  refine ⟨existence,?_⟩
  intro S hs n
  exact (source_col S hs n).symm.trans (agree S hs n 0)

end OMA.P392058

theorem OMA.solution : type_of% @OMA.S_oeis_a392058.main := OMA.P392058.solution
