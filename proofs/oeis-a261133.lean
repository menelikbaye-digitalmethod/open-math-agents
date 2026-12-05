import OMAStatements.S_oeis_a261133

namespace EuclideanPeak
open OMA.S_oeis_a261133 Finset Filter

private noncomputable def α : ℝ := (Real.sqrt 5-1)/2
private lemma golden : 1/2<α ∧ α<1 ∧ α^2+α=1 := by
  have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have Hp := Real.sqrt_nonneg 5
  dsimp [α]; constructor <;> [nlinarith; constructor <;> nlinarith]

private lemma maximizer (n : ℕ) (hn : 1≤n) :
    1≤a n ∧ a n≤n ∧ T n (a n)=rowMax n := by
  have hS : (Icc 1 n).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨z,hz,h⟩ := exists_mem_eq_sup _ hS (T n)
  have hw : (winners n).Nonempty := ⟨z,mem_filter.mpr ⟨hz,h.symm⟩⟩
  obtain ⟨b,hb,e⟩ := exists_mem_eq_sup _ hw id
  change a n=b at e
  obtain ⟨hb,hT⟩ := mem_filter.mp hb
  simpa [e] using And.intro (mem_Icc.mp hb).1 (And.intro (mem_Icc.mp hb).2 hT)

private lemma T_zero (n : ℕ) : T n 0=0 := by rw [T]; simp

private lemma T_step (n k : ℕ) (hk : 0<k) : T n k=n%k+T k (n%k) := by
  rw [T, dif_neg hk.ne']

/-- Quantitative stability: every near-maximal remainder sum localizes its input. -/
theorem stability (n k : ℕ) (hk : k≤n) : |(k:ℝ)-α*n|+T n k≤n := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    obtain ⟨hp,h1,he⟩ := golden
    by_cases h0 : k=0
    · subst k; rw [T_zero]; simp only [Nat.cast_zero,zero_sub,abs_neg,add_zero]
      rw [abs_of_nonneg (mul_nonneg (show 0≤α by linarith) (Nat.cast_nonneg n))]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (show (0:ℝ)≤n by positivity)]
    have hr := Nat.mod_lt n (Nat.pos_of_ne_zero h0)
    have H := ih (n%k) hr k hr.le
    have d : k+n%k≤n := by
      have hh := Nat.mod_le (n-k) k
      rw [←Nat.mod_eq_sub_mod hk] at hh
      omega
    let D : ℝ := n-k-(n%k : ℕ)
    have hd : 0≤D := by
      dsimp [D]; have dd : (k:ℝ)+(n%k:ℕ)≤n := by exact_mod_cast d
      linarith
    have I : (k:ℝ)-α*n = -α*(((n%k:ℕ):ℝ)-α*k+D) := by
      dsimp [D]; linear_combination -(k:ℝ)*he
    rw [I,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0≤α),T_step _ _ (Nat.pos_of_ne_zero h0),Nat.cast_add]
    have hA := abs_add_le (((n%k:ℕ):ℝ)-α*k) D
    rw [abs_of_nonneg hd] at hA
    have hB := mul_le_mul_of_nonneg_right h1.le (abs_nonneg (((n%k:ℕ):ℝ)-α*k+D))
    dsimp [D] at *
    linarith

private noncomputable def trial (n : ℕ) : ℕ → ℕ
  | 0 => n
  | 1 => ⌊α*(n:ℝ)⌋₊
  | j+2 => trial n j-trial n (j+1)

private noncomputable def ratio (f : ℕ → ℕ) (n : ℕ) : ℝ := (f n:ℝ)/n

private lemma rowpos : ∀ᶠ n : ℕ in atTop, (0:ℝ)<n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact_mod_cast (show 0<n by omega)

private lemma trial_ratio (j : ℕ) :
    Tendsto (ratio (fun n ↦ trial n j)) atTop (nhds (α^j)) := by
  obtain ⟨hp,h1,he⟩ := golden
  have hp' : 0<α := by linarith
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [rowpos] with n hn
    simp [ratio,trial,hn.ne']
  | one =>
    rw [pow_one]
    have B : Tendsto (fun n : ℕ ↦ α-1/(n:ℝ)) atTop (nhds α) := by
      simpa using (tendsto_const_nhds (x:=α)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' B (tendsto_const_nhds (x:=α))
    · filter_upwards [rowpos] with n hn
      change α-1/(n:ℝ)≤(⌊α*(n:ℝ)⌋₊:ℝ)/n
      have h := Nat.lt_floor_add_one (α*(n:ℝ))
      rw [le_div_iff₀ hn]; field_simp [hn.ne']; nlinarith
    · filter_upwards [rowpos] with n hn
      change (⌊α*(n:ℝ)⌋₊:ℝ)/n≤α
      rw [div_le_iff₀ hn]
      exact Nat.floor_le (by positivity)
  | more j L R =>
    have less : α^(j+1)<α^j := by rw [pow_succ]; nlinarith [mul_pos (pow_pos hp' j) (sub_pos.mpr h1)]
    have H := L.sub R
    rw [show α^j-α^(j+1)=α^(j+2) by rw [pow_add,pow_succ]; linear_combination -(α^j)*he] at H
    apply H.congr'
    filter_upwards [rowpos,R.eventually_lt L less] with n hn hl
    change (trial n (j+1):ℝ)/n < (trial n j:ℝ)/n at hl
    have h : trial n (j+1)≤trial n j := by
      exact_mod_cast ((div_lt_div_iff_of_pos_right hn).mp hl).le
    change (trial n j:ℝ)/n-(trial n (j+1):ℝ)/n=((trial n j-trial n (j+1):ℕ):ℝ)/n
    rw [Nat.cast_sub h,sub_div]

private lemma trial_window (j : ℕ) : ∀ᶠ n : ℕ in atTop,
    trial n (j+1)<trial n j ∧ trial n j<2*trial n (j+1) := by
  obtain ⟨hp,h1,_⟩ := golden
  have hp' : 0<α := by linarith
  have L := trial_ratio j
  have R := trial_ratio (j+1)
  have lo : α^(j+1)<α^j := by rw [pow_succ]; nlinarith [mul_pos (pow_pos hp' j) (sub_pos.mpr h1)]
  have hi : α^j<2*α^(j+1) := by rw [pow_succ]; nlinarith [mul_pos (pow_pos hp' j) (show 0<2*α-1 by linarith)]
  filter_upwards [rowpos,R.eventually_lt L lo,L.eventually_lt (R.const_mul 2) hi] with n hn hl hh
  change (trial n (j+1):ℝ)/n < (trial n j:ℝ)/n at hl
  change (trial n j:ℝ)/n < 2*((trial n (j+1):ℝ)/n) at hh
  rw [←mul_div_assoc] at hh
  exact ⟨by exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp hl,
    by exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp hh⟩

private def deficit (n k : ℕ) : ℝ := (n:ℝ)-T n k

private lemma preserve (j : ℕ) : ∀ᶠ n : ℕ in atTop,
    deficit n (trial n 1)=deficit (trial n j) (trial n (j+1)) := by
  induction j with
  | zero => exact .of_forall fun n ↦ rfl
  | succ j ih =>
    filter_upwards [ih,trial_window j] with n hn hw
    rw [hn]
    let x := trial n j
    let y := trial n (j+1)
    change deficit x y=deficit y (x-y)
    change y<x ∧ x<2*y at hw
    have hm : x%y=x-y := by
      rw [Nat.mod_eq_sub_mod hw.1.le,Nat.mod_eq_of_lt (by omega)]
    have hy : 0<y := by omega
    simp only [deficit,T_step x y hy,hm,Nat.cast_add,Nat.cast_sub hw.1.le]
    ring

private lemma candidate (n : ℕ) (hn : 2≤n) : trial n 1 ∈ Icc 1 n := by
  obtain ⟨hp,h1,_⟩ := golden
  change ⌊α*(n:ℝ)⌋₊ ∈ Icc 1 n
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  apply mem_Icc.mpr
  constructor
  · apply Nat.le_floor
    push_cast
    nlinarith [mul_nonneg (show 0≤α-1/2 by linarith) (show (0:ℝ)≤n by positivity)]
  · have H := Nat.floor_le (show 0≤α*(n:ℝ) by exact mul_nonneg (by linarith) (Nat.cast_nonneg n))
    have HH : (⌊α*(n:ℝ)⌋₊:ℝ)≤n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (show (0:ℝ)≤n by positivity)]
    exact_mod_cast HH

theorem result : OMA.S_oeis_a261133.Statement := by
  change Tendsto (ratio a) atTop (nhds α)
  obtain ⟨hp,h1,_⟩ := golden
  have hp' : 0≤α := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one hp' h1
  obtain ⟨J,hJ⟩ := (decay.eventually_lt_const hε).exists
  have eventual : ∀ᶠ n : ℕ in atTop, dist (ratio a n) α<ε := by
    filter_upwards [eventually_ge_atTop 2,rowpos,preserve J,(trial_ratio J).eventually_lt_const hJ] with n hN hn hd hr
    obtain ⟨_,hu,hM⟩ := maximizer n (by omega)
    have H := stability n (a n) hu
    have hm : T n (trial n 1)≤T n (a n) := by rw [hM]; exact le_sup (candidate n hN)
    have hm' : (T n (trial n 1):ℝ)≤T n (a n) := by exact_mod_cast hm
    dsimp [deficit] at hd
    have D : |(a n:ℝ)-α*n|≤trial n J := by linarith [show (0:ℝ)≤T (trial n J) (trial n (J+1)) by positivity]
    change (trial n J:ℝ)/n<ε at hr
    rw [Real.dist_eq,ratio,show (a n:ℝ)/(n:ℝ)-α=((a n:ℝ)-α*n)/n by field_simp,abs_div,abs_of_pos hn]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right D hn.le) hr
  exact eventually_atTop.mp eventual

end EuclideanPeak
theorem OMA.solution : type_of% @OMA.S_oeis_a261133.main := EuclideanPeak.result
