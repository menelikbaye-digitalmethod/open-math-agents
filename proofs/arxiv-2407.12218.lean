import OMAStatements.S_arxiv_2407_12218

open Filter Finset
open scoped Topology BigOperators
open OMA.S_arxiv_2407_12218

private lemma catRec (m : ℕ) :
    ((m : ℝ) + 2) * catalan (m+1) = (4 * m + 2) * catalan m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have h' : ((m:ℝ)+1) * (((m:ℝ)+1+1) * catalan (m+1)) =
    2 * (2*(m:ℝ)+1) * (((m:ℝ)+1)*catalan m) := by exact_mod_cast h
  apply (mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity))
  linarith only [h']

private lemma catPos (m : ℕ) : 0 < (catalan m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := catRec m
    have hr : 0 < (4 * (m:ℝ) + 2) * catalan m := by positivity
    exact pos_of_mul_pos_right (h.symm ▸ hr) (by positivity)

private lemma catMono : Monotone (fun m : ℕ => (catalan m : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro m
  have h := catRec m
  have h' := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (catPos m).le
  apply le_of_mul_le_mul_left (a := (m:ℝ)+2) _ (by positivity)
  nlinarith only [h,h']

private lemma catStep (m : ℕ) :
    (catalan m : ℝ) / catalan (m+1) = ((m:ℝ)+2)/(4*m+2) := by
  field_simp [ne_of_gt (catPos (m+1)), show 4*(m:ℝ)+2 ≠ 0 by positivity]
  linarith only [catRec m]

private lemma invNat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma natRatio (k : ℕ) :
    Tendsto (fun n : ℕ => ((n-k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.mul invNat :
    Tendsto (fun n : ℕ => (k:ℝ)*(n:ℝ)⁻¹) atTop (𝓝 ((k:ℝ)*0)))
  apply (show Tendsto (fun n : ℕ => 1 - (k:ℝ)*(n:ℝ)⁻¹) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with n hk hp
  rw [Nat.cast_sub hk]
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
  
private lemma catLimit (k : ℕ) :
    Tendsto (fun n : ℕ => (catalan (n-k+1) : ℝ) / catalan (n+1))
      atTop (𝓝 ((1/4:ℝ)^k)) := by
  induction k with
  | zero => simpa [ne_of_gt (catPos _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  | succ k ih =>
    let v := fun n : ℕ => ((n-k : ℕ):ℝ) / n
    have hv : Tendsto v atTop (𝓝 1) := natRatio k
    have ha := hv.add ((tendsto_const_nhds (x := (2:ℝ))).mul invNat)
    have hb := ((tendsto_const_nhds (x := (4:ℝ))).mul hv).add
      ((tendsto_const_nhds (x := (2:ℝ))).mul invNat)
    have hs := (ha.div hb (by norm_num)).mul ih
    apply (show Tendsto (fun n : ℕ => (v n+2*(n:ℝ)⁻¹)/(4*v n+2*(n:ℝ)⁻¹) *
          ((catalan (n-k+1):ℝ) / catalan (n+1))) atTop (𝓝 ((1/4:ℝ)^(k+1))) by
      simpa [pow_succ, mul_comm] using hs).congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have he : n-(k+1)+1=n-k := by omega
    rw [he]
    have hm : (v n+2*(n:ℝ)⁻¹)/(4*v n+2*(n:ℝ)⁻¹) =
      (catalan (n-k):ℝ)/catalan (n-k+1) := by
      rw [catStep]
      dsimp [v]
      field_simp [hn0]
      <;> ring
    rw [hm]
    field_simp [(catPos _).ne']

private lemma chooseLimit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n:ℝ)^k)
      atTop (𝓝 (1 / (k.factorial:ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := (ih.mul (natRatio k)).div_const ((k:ℝ)+1)
    apply (show Tendsto (fun n : ℕ =>
        (((n.choose k:ℝ)/(n:ℝ)^k) * (((n-k:ℕ):ℝ)/n)) / ((k:ℝ)+1))
        atTop (𝓝 (1/((k+1).factorial:ℝ))) by
      simpa [Nat.factorial_succ, mul_comm, div_eq_mul_inv, mul_assoc] using hs).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hc : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n-k:ℕ):ℝ) :=
      by exact_mod_cast Nat.choose_succ_right_eq n k
    rw [pow_succ]
    field_simp [hn0, show (k:ℝ)+1 ≠ 0 by positivity]
    <;> linear_combination -hc

private lemma deltaLimit (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(2*Real.cos (t / Real.sqrt (jumpVariance n) / 2)-2))
      atTop (𝓝 (-2*t^2)) := by
  have hratio : Tendsto (fun n : ℕ => (n:ℝ)/jumpVariance n) atTop (𝓝 8) := by
    have hs := ((tendsto_const_nhds (x := (8:ℝ))).add
      ((tendsto_const_nhds (x := (4:ℝ))).mul invNat)).div
      ((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (2:ℝ))).mul invNat)) (by norm_num)
    apply (show Tendsto (fun n:ℕ => (8+4*(n:ℝ)⁻¹)/(1+2*(n:ℝ)⁻¹))
      atTop (𝓝 8) by simpa [Pi.div_def, Pi.add_def, Pi.mul_def] using hs).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    unfold jumpVariance
    field_simp [hn0]
    <;> ring
  have hv : Tendsto (fun n : ℕ => (jumpVariance n)⁻¹) atTop (𝓝 0) := by
    apply (show Tendsto (fun n:ℕ => ((n:ℝ)/jumpVariance n)*(n:ℝ)⁻¹)
      atTop (𝓝 0) by simpa using hratio.mul invNat).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
  let a := fun n : ℕ => t / Real.sqrt (jumpVariance n) / 4
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := t)).mul (Real.continuous_sqrt.continuousAt.tendsto.comp hv)).div_const 4
    simpa [a, Real.sqrt_inv, div_eq_mul_inv] using h
  have hsinc : Tendsto (fun n => Real.sinc (a n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp ha
  have hp := ((tendsto_const_nhds (x := -(t^2)/4)).mul hratio).mul (hsinc.pow 2)
  apply (show Tendsto (fun n : ℕ => (-(t^2)/4)*((n:ℝ)/jumpVariance n)* Real.sinc (a n)^2)
    atTop (𝓝 (-2*t^2)) by convert hp using 1 <;> ring).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < jumpVariance n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold jumpVariance
    positivity
  have hsin : Real.sin (a n) = a n * Real.sinc (a n) := by
    by_cases hz : a n = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz]
      field_simp
  have hc : 2*Real.cos (2*a n)-2 = -4*(a n * Real.sinc (a n))^2 := by
    rw [← hsin, Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (a n)]
  rw [show t/Real.sqrt (jumpVariance n)/2 = 2*a n by dsimp [a]; ring, hc]
  dsimp [a]
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hpos.le]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_12218.main := by
  intro t
  let d := fun n : ℕ => 2*Real.cos (t/Real.sqrt (jumpVariance n)/2)-2
  let f := fun n k : ℕ => (n.choose k:ℝ) * catalan (n-k+1) / catalan (n+1) * (d n)^k
  let b : ℝ := |-2*t^2|+1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : Tendsto (fun n:ℕ => (n:ℝ)*d n) atTop (𝓝 (-2*t^2)) := deltaLimit t
  have hlim (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 ((-(t^2)/2)^k/(k.factorial:ℝ))) := by
    have h := ((chooseLimit k).mul (catLimit k)).mul (hd.pow k)
    apply (show Tendsto (fun n : ℕ => ((n.choose k:ℝ)/(n:ℝ)^k) *
        ((catalan (n-k+1):ℝ)/catalan (n+1))*((n:ℝ)*d n)^k)
        atTop (𝓝 ((-(t^2)/2)^k/(k.factorial:ℝ))) by
      convert h using 1
      rw [mul_assoc, ← mul_pow]
      congr 1 <;> ring).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [f]
    rw [mul_pow]
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
    <;> ring
  have hbound : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ b^k/(k.factorial:ℝ) := by
    filter_upwards [(hd.abs.eventually_le_const (show |-2*t^2| < b by dsimp [b]; linarith))] with n hn k
    have hc : (catalan (n-k+1):ℝ)/catalan (n+1) ≤ 1 :=
      (div_le_one (catPos _)).mpr (catMono (by omega))
    have hc0 : 0 ≤ (catalan (n-k+1):ℝ)/catalan (n+1) := by positivity
    calc
      ‖f n k‖ = (n.choose k:ℝ) * ((catalan (n-k+1):ℝ)/catalan (n+1)) * |d n|^k := by
        simp [f, Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_div, abs_pow]
      _ ≤ ((n:ℝ)^k/(k.factorial:ℝ))*1*|d n|^k := by gcongr; apply Nat.choose_le_pow_div
      _ = |(n:ℝ)*d n|^k/(k.factorial:ℝ) := by
        simp only [abs_mul, Nat.abs_cast, mul_pow]; ring
      _ ≤ _ := by gcongr
  have hsum := tendsto_tsum_of_dominated_convergence (NormedSpace.expSeries_div_summable b) hlim hbound
  have he : (∑' k:ℕ, (-(t^2)/2)^k/(k.factorial:ℝ)) = Real.exp (-(t^2)/2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he] at hsum
  apply hsum.congr'
  filter_upwards with n
  change (∑' k, f n k) = _
  unfold jumpChar
  apply tsum_eq_sum
  intro k hk
  have hnk : n < k := by simpa using hk
  simp [f, Nat.choose_eq_zero_of_lt hnk]
