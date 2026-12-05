import OMAStatements.S_oeis_a188266

/-!
Robert Leshner, with Codex (GPT-6). A coefficientwise proof of Kotesovec’s
asymptotic conjecture for the reciprocal series in Munarini’s A188266.
-/

namespace OMA.S_oeis_a188266

/-! Wallis’s product gives both the total renewal mass and the local coefficient asymptotic. -/

open Filter PowerSeries Real
open scoped Topology BigOperators

private noncomputable def c : ℕ → ℝ
  | 0 => 1
  | n+1 => c n*(2*n+1)/(2*n+2)

private lemma c_succ (n : ℕ) : c (n+1)=c n*(2*(n:ℝ)+1)/(2*n+2) := rfl

private noncomputable def b : ℕ → ℝ
  | 0 => 0
  | n+1 => (c (n+1))^2/(2*n+1)

private noncomputable def beta : ℝ := 1-2/Real.pi
private noncomputable def L : ℝ := 1/(2*Real.pi)

private theorem bpos (n : ℕ) : 0 ≤ b n := by
  cases n with
  | zero => rfl
  | succ n => rw [b];positivity

private theorem hg_succ (n : ℕ) : hg (n+1) = -b (n+1) := by
  induction n with
  | zero => norm_num [hg,b,c]
  | succ n ih =>
    rw [hg,ih,show b (n+1+1)=(c (n+1+1))^2/(2*((n+1:ℕ):ℝ)+1) from rfl,
      show b (n+1)=(c (n+1))^2/(2*(n:ℝ)+1) from rfl,c_succ (n+1)]
    push_cast
    field_simp
    ring

private theorem b_tel (n : ℕ) : b (n+1) =
    (2*n+1)*(c n)^2-(2*n+3)*(c (n+1))^2 := by
  rw [b,c_succ n]
  field_simp
  ring

private lemma wallis_eq (n : ℕ) : (2*n+1)*(c n)^2 = (Wallis.W n)⁻¹ := by
  have h (k : ℕ) : Wallis.W k * ((2*(k:ℝ)+1)*(c k)^2) = 1 := by
    induction k with
    | zero => norm_num [c,Wallis.W]
    | succ k ih =>
      convert ih using 1
      rw [Wallis.W_succ,c_succ]
      push_cast
      field_simp
      ring
  field_simp [(Wallis.W_pos n).ne']
  linear_combination h n

private lemma bsum : HasSum b beta := by
  have hsum (n : ℕ) : ∑ k ∈ Finset.range (n+1), b k = 1-(Wallis.W n)⁻¹ := by
    rw [← wallis_eq]
    induction n with
    | zero => norm_num [b,c]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,b_tel]
      push_cast
      ring
  apply (hasSum_iff_tendsto_nat_of_nonneg bpos _).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [hsum]
  have h := Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  convert tendsto_const_nhds.sub h using 1; simp [beta,div_eq_mul_inv]

private lemma inv_succ : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def scaledB (n : ℕ) : ℝ := ((n:ℝ)+1)^2*b (n+1)

private lemma scaled_limit : Tendsto scaledB atTop (𝓝 L) := by
  have form (n : ℕ) : scaledB n =
      (Wallis.W (n+1))⁻¹ / ((2-((n:ℝ)+1)⁻¹)*(2+((n:ℝ)+1)⁻¹)) := by
    rw [scaledB,show b (n+1)=(c (n+1))^2/(2*(n:ℝ)+1) from rfl,← wallis_eq]
    push_cast
    have h0 : (0:ℝ) < 2-((n:ℝ)+1)⁻¹ := by
      have h : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      linarith
    have hn : (1+(n:ℝ)*2)≠0 := by positivity
    field_simp
    ring_nf
    field_simp
    ring
  rw [funext form]
  have hw := (Wallis.tendsto_W_nhds_pi_div_two.comp (tendsto_add_atTop_nat 1)).inv₀ (by positivity)
  have hden := ((tendsto_const_nhds (x:=(2:ℝ))).sub inv_succ).mul
    ((tendsto_const_nhds (x:=(2:ℝ))).add inv_succ)
  have h := hw.div hden (by norm_num)
  change Tendsto _ _ (𝓝 ((π/2)⁻¹/((2-0)*(2+0)))) at h
  convert h using 1
  · ext n; rfl
  · unfold L;ring

/-! The formal reciprocal has nonnegative summable coefficients of total mass π/2. -/

private noncomputable def B : PowerSeries ℝ := mk b
private noncomputable def U : PowerSeries ℝ := hypergeometric⁻¹

private lemma base_id : hypergeometric=1-B := by
  ext n
  rw [hypergeometric,coeff_mk,map_sub,B,coeff_mk,coeff_one]
  cases n with
  | zero => norm_num [hg,b]
  | succ n => simpa using hg_succ n

private lemma base_nonzero : hypergeometric.constantCoeff≠0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,hypergeometric,coeff_mk,hg]
  norm_num

private lemma unit_eq : hypergeometric*U=1 := PowerSeries.mul_inv_cancel _ base_nonzero

private lemma renewal : U=1+B*U := by
  have h := unit_eq
  rw [base_id] at h
  linear_combination h

private lemma cnorm (n : ℕ) : value n = 16^n*U.coeff n := by
  have hh : (rescale 16 hypergeometric).constantCoeff ≠ 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply]
    exact base_nonzero
  have he : rescale 16 U = (rescale 16 hypergeometric)⁻¹ := by
    apply (eq_inv_iff_mul_eq_one hh).mpr
    rw [← map_mul,mul_comm,unit_eq,map_one]
  rw [value,← he,coeff_rescale]

private lemma mul_coeff (F G : PowerSeries ℝ) (n : ℕ) :
    (F*G).coeff n = ∑ k ∈ Finset.range (n+1), F.coeff k * G.coeff (n-k) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j) n

private lemma shift_conv (G : PowerSeries ℝ) (n : ℕ) :
    (B*G).coeff (n+1)=∑ k ∈ Finset.range (n+1), b (k+1)*G.coeff (n-k) := by
  rw [mul_coeff,Finset.sum_range_succ']
  simp [B,coeff_mk,b]

private lemma U0 : U.coeff 0=1 := by
  rw [U,coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,←coeff_zero_eq_constantCoeff_apply,
    hypergeometric,coeff_mk,hg,inv_one]

private lemma Upos (n : ℕ) : 0 ≤ U.coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [U0];norm_num
    | succ n =>
      have h := congrArg (coeff (n+1)) renewal
      rw [map_add,coeff_one,if_neg (by omega),zero_add,shift_conv] at h
      rw [h]
      exact Finset.sum_nonneg fun k hk => mul_nonneg (bpos _) (ih _ (by omega))

private noncomputable def G : PowerSeries ℝ := mk (fun _ => 1)
private noncomputable def P : PowerSeries ℝ := U*G

private lemma partial_eq (n : ℕ) : P.coeff n=∑ k ∈ Finset.range (n+1), U.coeff k := by
  simp [P,mul_coeff,G,coeff_mk]

private lemma P_bound (n : ℕ) : P.coeff n ≤ π/2 := by
  have hP : P=G+B*P := by
    unfold P
    linear_combination G*renewal
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [partial_eq,U0];linarith [Real.pi_gt_three]
    | succ n =>
      have h := congrArg (coeff (n+1)) hP
      simp only [map_add,G,coeff_mk,shift_conv] at h
      rw [h]
      have hle : ∑ k ∈ Finset.range (n+1), b (k+1)*P.coeff (n-k) ≤
          ∑ k ∈ Finset.range (n+1), b (k+1)*(π/2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih _ (by omega)) (bpos _)
      have hb := bsum.summable.sum_le_tsum (Finset.range (n+2)) (fun k _ => bpos k)
      rw [Finset.sum_range_succ', show b 0=0 from rfl,add_zero,bsum.tsum_eq] at hb
      rw [← Finset.sum_mul] at hle
      have hmass : 1+beta*(π/2)=π/2 := by unfold beta;field_simp;ring
      linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ π/2 by positivity)]

private lemma Usummable : Summable (fun n => U.coeff n) := by
  apply summable_of_sum_range_le Upos (c:=π/2)
  rintro (_|n)
  · simp;positivity
  · rw [← partial_eq];exact P_bound n

private lemma absU : Summable (fun n => ‖U.coeff n‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg (Upos _)] using Usummable

private lemma absB : Summable (fun n => ‖B.coeff n‖) := by
  simpa [B,coeff_mk,Real.norm_eq_abs, abs_of_nonneg (bpos _)] using bsum.summable

private lemma absProd {F H : PowerSeries ℝ} (hf : Summable (fun n => ‖F.coeff n‖))
    (hh : Summable (fun n => ‖H.coeff n‖)) : Summable (fun n => ‖(F*H).coeff n‖) := by
  simpa only [coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hf hh

private lemma totalProd {F H : PowerSeries ℝ} (hf : Summable (fun n => ‖F.coeff n‖))
    (hh : Summable (fun n => ‖H.coeff n‖)) :
    ∑' n, (F*H).coeff n = (∑' n, F.coeff n)*(∑' n, H.coeff n) := by
  simpa only [coeff_mul] using (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hh).symm

private lemma totalU : ∑' n, U.coeff n = π/2 := by
  have h := congrArg (fun F : PowerSeries ℝ => ∑' n, F.coeff n) renewal
  have h1 : HasSum (fun n => (1:PowerSeries ℝ).coeff n) 1 := by
    simpa only [coeff_one] using (hasSum_ite_eq (0:ℕ) (1:ℝ))
  simp only [map_add] at h
  rw [h1.summable.tsum_add (absProd absB absU).of_norm,h1.tsum_eq,totalProd absB absU] at h
  simp only [B,coeff_mk] at h
  rw [bsum.tsum_eq] at h
  unfold beta at h
  field_simp at h
  linarith

/-! A summable kernel preserves coefficient limits. Cesàro controls the square of the first derivative. -/

private lemma conv_limit (F T : PowerSeries ℝ) (l : ℝ)
    (hf : Summable (fun i => ‖F.coeff i‖)) (ht : Tendsto (fun i => T.coeff i) atTop (𝓝 l)) :
    Tendsto (fun n => (F*T).coeff n) atTop (𝓝 ((∑' i,F.coeff i)*l)) := by
  obtain ⟨M,hM⟩ := ht.norm.bddAbove_range
  let H (n k : ℕ) : ℝ := if k ≤ n then F.coeff k*T.coeff (n-k) else 0
  have he (n : ℕ) : ∑' k,H n k = (F*T).coeff n := by
    rw [tsum_eq_sum (s:=Finset.range (n+1)),mul_coeff]
    · apply Finset.sum_congr rfl
      intro i hi
      exact if_pos (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi)
    · intro i hi
      exact if_neg (by simpa [Finset.mem_range,Nat.lt_succ_iff] using hi)
  have hd := tendsto_tsum_of_dominated_convergence (𝓕:=atTop) (f:=H) (g:=fun k => F.coeff k*l) (hf.mul_right M)
    (fun i => ?_) (Filter.Eventually.of_forall (fun n k => ?_))
  · simpa only [he,tsum_mul_right] using hd
  · refine (tendsto_const_nhds.mul (ht.comp (tendsto_sub_atTop_nat i))).congr' ?_
    filter_upwards [Ici_mem_atTop i] with n hn
    exact (if_pos hn).symm
  · dsimp [H]
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self _)) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) ((norm_nonneg (T.coeff 0)).trans (hM (Set.mem_range_self 0)))

private noncomputable def A : PowerSeries ℝ := derivative ℝ B

private lemma Acoeff (n : ℕ) : A.coeff n = scaledB n*((n:ℝ)+1)⁻¹ := by
  rw [A,coeff_derivative,B,coeff_mk,scaledB]
  field_simp

private lemma Apos (n : ℕ) : 0 ≤ A.coeff n := by
  rw [A,coeff_derivative,B,coeff_mk]
  exact mul_nonneg (bpos _) (by positivity)

private lemma Alim : Tendsto (fun n => A.coeff n) atTop (𝓝 0) := by
  simpa only [Acoeff,mul_zero] using scaled_limit.mul inv_succ

private lemma B2lim : Tendsto (fun n => ((derivative ℝ) A).coeff n) atTop (𝓝 L) := by
  have h := (scaled_limit.comp (tendsto_add_atTop_nat 1)).mul
    ((tendsto_const_nhds (x:= (1:ℝ))).sub (inv_succ.comp (tendsto_add_atTop_nat 1)))
  have hh (n : ℕ) : ((derivative ℝ) A).coeff n =
      scaledB (n+1)*(1-((((n+1:ℕ):ℝ)+1)⁻¹)) := by
    rw [coeff_derivative,Acoeff]
    push_cast
    field_simp
    ring
  simpa only [hh,Function.comp_apply,sub_zero,mul_one] using h

private lemma A2lim : Tendsto (fun n => (A*A).coeff n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := scaled_limit.bddAbove_range
  have hb (k : ℕ) : ((k:ℝ)+1)*A.coeff k ≤ C := by
    rw [Acoeff, show ((k:ℝ)+1)*(scaledB k*((k:ℝ)+1)⁻¹) = scaledB k by field_simp]
    exact hC (Set.mem_range_self _)
  have bound (n : ℕ) : (A*A).coeff n ≤
      (2*C)*((((n+1:ℕ):ℝ))⁻¹ * ∑ k ∈ Finset.range (n+1),A.coeff k) := by
    have point (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        ((n:ℝ)+1)*(A.coeff k*A.coeff (n-k)) ≤ C*(A.coeff (n-k)+A.coeff k) := by
      have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have h1 := mul_le_mul_of_nonneg_right (hb k) (Apos (n-k))
      have h2 := mul_le_mul_of_nonneg_right (hb (n-k)) (Apos k)
      rw [Nat.cast_sub hkn] at h2
      nlinarith only [h1,h2,mul_nonneg (Apos k) (Apos (n-k))]
    have hh := Finset.sum_le_sum point
    rw [← Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,←mul_coeff] at hh
    have hr := Finset.sum_range_reflect (fun k => A.coeff k) (n+1)
    rw [Nat.add_sub_cancel] at hr
    rw [hr] at hh
    push_cast
    field_simp
    linarith
  apply squeeze_zero (fun n => ?_) bound
  · simpa only [mul_zero,Function.comp_apply] using (Alim.cesaro.comp (tendsto_add_atTop_nat 1)).const_mul (2*C)
  · rw [mul_coeff]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (Apos _) (Apos _)

/-! Differentiating the reciprocal twice gives the asserted limit. -/

private lemma dU : derivative ℝ U = (U*U)*A := by
  have he : derivative ℝ hypergeometric = -A := by rw [base_id,map_sub,derivative_one,zero_sub];rfl
  rw [U,derivative_inv',he]
  ring

private lemma ddU : derivative ℝ (derivative ℝ U) =
    (U*U)*(derivative ℝ A)+((U*U)*U)*(A*A)+((U*U)*U)*(A*A) := by
  rw [dU,Derivation.leibniz,Derivation.leibniz,dU]
  simp only [smul_eq_mul]
  ring

private lemma ddlim : Tendsto (fun n => ((derivative ℝ) (derivative ℝ U)).coeff n)
    atTop (𝓝 (π/8)) := by
  have h2 := absProd absU absU
  have h3 := absProd h2 absU
  have hmain := conv_limit (U*U) ((derivative ℝ) A) L h2 B2lim
  rw [totalProd absU absU,totalU] at hmain
  have hsmall := conv_limit ((U*U)*U) (A*A) 0 h3 A2lim
  rw [mul_zero] at hsmall
  have h := (hmain.add hsmall).add hsmall
  simp only [add_zero] at h
  have hl : (π/2)*(π/2)*L=π/8 := by unfold L;field_simp;ring
  rw [hl] at h
  simpa only [ddU,map_add] using h

private lemma final_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * value n / 16^n) atTop (𝓝 (π/8)) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  have h := ddlim.mul ((tendsto_const_nhds (x:=(1:ℝ))).add inv_succ)
  simp only [add_zero,mul_one] at h
  refine h.congr (fun n => ?_)
  simp only [coeff_derivative,cnorm,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

end OMA.S_oeis_a188266

open OMA.S_oeis_a188266 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188266.main :=
  final_limit
