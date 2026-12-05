import OMAStatements.S_oeis_a372484

namespace OMA.A372484Proof

open OMA.S_oeis_a372484 Filter
open scoped Topology

-- adapted from `length_ptab` in oeis-a372484.R1.lean
private lemma length_ptab (n : ℕ) : (ptab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ptab,ih]

-- adapted from `p_eq_next` in oeis-a372484.R1.lean
private lemma p_eq_next (n : ℕ) : p n = OMA.S_oeis_a372484.next (ptab n) := by
  unfold p
  rw [ptab,List.getD_append_right _ _ _ _ (by rw [length_ptab]),length_ptab,Nat.sub_self]
  rfl

-- adapted from `ptab_get` in oeis-a372484.R1.lean
private lemma ptab_get (m k : ℕ) (h : k < m) : (ptab m).getD k 0=p k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : k=m
    · subst k; rfl
    rw [ptab,List.getD_append _ _ _ _ (by rw [length_ptab]; omega)]
    exact ih (by omega)

-- adapted from `p_recurrence` in oeis-a372484.R1.lean
private lemma p_recurrence (n : ℕ) (hn : 2≤n) :
    ((2:ℚ)^n-1)*p n=∑ k ∈ Finset.range n,(n.choose k:ℚ)*p k := by
  rw [p_eq_next]
  simp only [OMA.S_oeis_a372484.next,length_ptab,if_neg (by omega : n≠0),if_neg (by omega : n≠1)]
  have eq : (∑ k ∈ Finset.range n,(n.choose k:ℚ)*(ptab n).getD k 0/2^n) =
      (∑ k ∈ Finset.range n,(n.choose k:ℚ)*p k)/2^n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k hk => by rw [ptab_get _ _ (Finset.mem_range.mp hk)])
  rw [eq]
  have gt : 1 < (2:ℚ)^n := one_lt_pow₀ (by norm_num) (by omega)
  rw [show 1-1/(2:ℚ)^n=((2:ℚ)^n-1)/2^n by field_simp]
  field_simp [sub_ne_zero.mpr gt.ne']

/-- The rational success probabilities alternate between the two residue classes modulo 2. -/
-- adapted from `p_neighbors_distinct` in oeis-a372484.R1.lean
private lemma p_neighbors_distinct (n : ℕ) : p n ≠ p (n+1) := by
  let K : AddSubgroup ℚ := {
    carrier := {x : ℚ | ∃ a b : ℤ, Odd b ∧ x*(b:ℚ)=2*(a:ℚ)}
    zero_mem' := ⟨0,1,by decide,by norm_num⟩
    neg_mem' := by
      rintro x ⟨a,b,h,e⟩
      exact ⟨-a,b,h,by push_cast; linear_combination -e⟩
    add_mem' := by
      rintro x y ⟨a,b,h,e⟩ ⟨c,d,j,f⟩
      refine ⟨a*d+c*b,b*d,h.mul j,?_⟩
      push_cast
      linear_combination (d:ℚ)*e+(b:ℚ)*f }
  have resid (m : ℕ) : p m-(m:ℚ) ∈ K := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m<2
      · interval_cases m
        · simpa only [show p 0=0 by decide,Nat.cast_zero,sub_zero] using K.zero_mem
        · simpa only [show p 1=1 by decide,Nat.cast_one,sub_self] using K.zero_mem
      obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
      let m := j+2
      change p m-(m:ℚ) ∈ K
      have sh : (∑ k ∈ Finset.range m,(m.choose k:ℚ)*(p k-(k:ℚ))) ∈ K := by
        apply K.sum_mem
        intro k hk
        simpa only [nsmul_eq_mul] using K.nsmul_mem (ih k (Finset.mem_range.mp hk)) (m.choose k)
      have full : (∑ k ∈ Finset.range m,(m.choose k:ℚ)*(k:ℚ)) + m = (m:ℚ)*2^(m-1) := by
        have s := Nat.sum_range_mul_choose m
        rw [Finset.sum_range_succ,Nat.choose_self,mul_one] at s
        conv_lhs => enter [1,2,k]; rw [mul_comm]
        exact (show (∑ k ∈ Finset.range m,(k:ℚ)*(m.choose k:ℚ)) + m = (m:ℚ)*2^(m-1) by exact_mod_cast s)
      have corr : -(m:ℚ)*2^(m-1) ∈ K := by
        refine ⟨-(m:ℤ)*2^j,1,by decide,?_⟩
        dsimp [m]; push_cast; rw [pow_succ]; ring
      have z := K.add_mem sh corr
      have id : (∑ k ∈ Finset.range m,(m.choose k:ℚ)*(p k-(k:ℚ)))+(-(m:ℚ)*2^(m-1)) =
        ((2:ℚ)^m-1)*(p m-(m:ℚ)) := by
        simp_rw [mul_sub,Finset.sum_sub_distrib]
        have H := p_recurrence m (by dsimp [m]; omega)
        have hpow : (2:ℚ)^m=2^(m-1)*2 := by
          dsimp [m]; rw [pow_succ (2:ℚ) (j+1)]
        rw [←H]
        linear_combination -full+(m:ℚ)*hpow
      rw [id] at z
      obtain ⟨a,b,od,he⟩ := z
      refine ⟨a,((2:ℤ)^m-1)*b,?_,?_⟩
      · apply Odd.mul _ od
        refine ⟨2^(m-1)-1,?_⟩
        dsimp [m]
        rw [pow_succ (2:ℤ) (j+1)]
        ring
      · push_cast
        linear_combination he
  intro eq
  have d := K.sub_mem (resid n) (resid (n+1))
  rw [←eq,Nat.cast_add,Nat.cast_one,show p n-(n:ℚ)-(p n-((n:ℚ)+1))=1 by ring] at d
  obtain ⟨a,b,⟨k,hk⟩,eq'⟩ := d
  rw [one_mul] at eq'
  have eveneq : b=2*a := by exact_mod_cast eq'
  omega

/-- Consecutive occurrences in a predicate have consecutive counting indices. -/
-- adapted from `count_progression` in oeis-a372484.R1.lean
private lemma count_progression (P : ℕ → Prop) [DecidablePred P] (b : ℕ → ℕ)
    (inc : StrictMono b) (hit : ∀ k, P (b k))
    (gap : ∀ k j, b k < j → j < b (k+1) → ¬P j) :
    ∀ k, Nat.nth P (k+Nat.count P (b 0))=b k := by
  have cnt (k : ℕ) : Nat.count P (b k)=k+Nat.count P (b 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have u := inc (Nat.lt_succ_self k)
      have seg (j : ℕ) (lo : b k+1 ≤ j) (hi : j ≤ b (k+1)) :
          Nat.count P j=Nat.count P (b k)+1 := by
        induction j,lo using Nat.le_induction with
        | base => exact Nat.count_succ_eq_succ_count (hit k)
        | succ j hj hij =>
          rw [Nat.count_succ_eq_count (gap k j (by omega) (by omega)),hij (by omega)]
      rw [seg (b (k+1)) u (by omega),ih]
      omega
  intro k
  rw [←cnt,Nat.nth_count (hit k)]

-- adapted from `weighted_binomial` in oeis-a372484.R1.lean
private lemma weighted_binomial (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n+1),(n.choose k:ℝ)*k*x^(k-1)=(n:ℝ)*(x+1)^(n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have eq : ((n:ℝ)+1)*(n.choose k:ℝ)=((n+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [one_pow,mul_one]
    linear_combination -x^k*eq

-- adapted from `success_law` in oeis-a372484.R1.lean
private lemma success_law (n : ℕ) :
    (p n:ℝ) = ∑' j : ℕ, (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1) := by
  let f := fun (k j : ℕ) => (k:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(k-1)
  let B := fun k => ∑' j, f k j
  have sm (k : ℕ) : Summable (f k) := by
    have geom := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left ((k:ℝ)/2)
    apply Summable.of_nonneg_of_le _ _ geom
    · intro j
      dsimp [f]
      have y : (1/2:ℝ)^j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a : 0≤1-(1/2:ℝ)^j := by linarith
      positivity
    · intro j
      dsimp [f]
      have b : 0≤1-(1/2:ℝ)^j := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ b (sub_le_self _ (by positivity)))
  have step (k j : ℕ) (hk : 1≤k) :
      (∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*f i j)=(2:ℝ)^k*f k (j+1) := by
    let y := (1/2:ℝ)^j
    have ew := weighted_binomial k (1-y)
    have L : (∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*f i j) =
        (y/2)*(∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*i*(1-y)^(i-1)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro i _
      dsimp [f,y]; ring
    rw [L,ew]
    change _ = 2^k*((k:ℝ)/2*(1/2:ℝ)^(j+1)*(1-(1/2:ℝ)^(j+1))^(k-1))
    rw [pow_succ (1/2:ℝ) j]
    change _ = 2^k*((k:ℝ)/2*(y*(1/2))*(1-y*(1/2))^(k-1))
    rw [show 1-y+1=2*(1-y*(1/2)) by ring,mul_pow]
    have hpow : (2:ℝ)^k=2^(k-1)*2 := by
      conv_lhs => rw [←Nat.sub_add_cancel hk,pow_succ]
    rw [hpow]; ring
  have Brec (k : ℕ) (hk : 2≤k) : ((2:ℝ)^k-1)*B k=∑ i ∈ Finset.range k,(k.choose i:ℝ)*B i := by
    have zm : f k 0=0 := by simp [f,zero_pow (by omega : k-1≠0)]
    have tail := (sm k).tsum_eq_zero_add
    rw [zm,zero_add] at tail
    have S : (∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*B i)=(2:ℝ)^k*B k := by
      calc _ = ∑' j, ∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*f i j := by
              dsimp [B]
              simp_rw [←tsum_mul_left]
              exact (Summable.tsum_finsetSum (fun i _ => (sm i).mul_left (k.choose i:ℝ))).symm
           _ = ∑' j, (2:ℝ)^k*f k (j+1) := tsum_congr (fun j => step k j (by omega))
           _ = _ := by rw [tsum_mul_left,←tail]
    rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at S
    linear_combination -S
  change (p n:ℝ)=B n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<2
    · interval_cases n
      · simp [B,f,show p 0=0 by decide]
      · have one : (p 1:ℝ)=1 := by exact_mod_cast (show p 1=1 by decide)
        rw [one]
        dsimp only [B,f]
        simp only [Nat.cast_one,Nat.sub_self,pow_zero,mul_one,tsum_mul_left]
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    have H : ((2:ℝ)^n-1)*(p n:ℝ)=∑ k ∈ Finset.range n,(n.choose k:ℝ)*(p k:ℝ) := by
      exact_mod_cast p_recurrence n (by omega)
    have eq := Finset.sum_congr (s₁:=Finset.range n) rfl (fun k hk => congrArg ((n.choose k:ℝ)*·) (ih k (Finset.mem_range.mp hk)))
    rw [eq,←Brec n (by omega)] at H
    exact mul_left_cancel₀ (sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : 1<(2:ℝ)) (by omega)).ne') H



open Set

/-- Dyadic reindexing places the rescaled kernels on a common index set. -/
private noncomputable def dyad (j : ℤ) : ℝ := (2 : ℝ) ^ j

private lemma dyad_pos (j : ℤ) : 0 < dyad j := by
  unfold dyad
  positivity

private lemma summable_dyad_min : Summable (fun j : ℤ => min (dyad j) (dyad j)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply Summable.of_nonneg_of_le (fun n => le_min (dyad_pos _).le (inv_nonneg.mpr (dyad_pos _).le))
    · exact fun n => min_le_right _ _
    · simpa [dyad, inv_pow] using
        (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))
  · apply Summable.of_nonneg_of_le (fun n => le_min (dyad_pos _).le (inv_nonneg.mpr (dyad_pos _).le))
    · exact fun n => min_le_left _ _
    · simpa [dyad, zpow_neg, inv_pow] using
        (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))

private noncomputable def logSlope : ℝ → ℝ := dslope (fun z : ℝ => Real.log (1 - z)) 0

private lemma logSlope_zero : logSlope 0 = -1 := by
  have h : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).log
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simpa [logSlope] using h.deriv

private lemma logSlope_formula {z : ℝ} (hz : z ≠ 0) : logSlope z = Real.log (1 - z) / z := by
  simp [logSlope, dslope_of_ne _ hz, slope_fun_def_field]

private lemma logSlope_cont : ContinuousOn logSlope (Iio 1) := by
  refine (continuousOn_dslope (isOpen_Iio.mem_nhds zero_lt_one)).2 ⟨?_, ?_⟩
  · intro x hx
    exact (continuousAt_const.sub continuousAt_id).log (by dsimp; exact sub_ne_zero.mpr (ne_of_gt hx))
      |>.continuousWithinAt
  · exact continuousAt_dslope_same.mp (by
      have h : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1) 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).log
          (by norm_num : (1 : ℝ) - 0 ≠ 0)
      exact continuousAt_dslope_same.mpr h.differentiableAt)

private lemma logSlope_le {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1/2) : logSlope z ≤ -1 := by
  rcases hz.eq_or_lt with h0 | hp
  · simp [← h0, logSlope_zero]
  · rw [logSlope_formula hp.ne', div_le_iff₀ hp]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1-z by linarith)]

private noncomputable def weight (z : ℝ) : ℝ := min 1 (max 0 (2 - 2*z))

private noncomputable def term (d : ℕ) (t x : ℝ) (j : ℤ) : ℝ :=
  let y := dyad j
  let z := min (t*y) (1/2)
  weight (t*y) * (((-1 : ℝ)^d * y^d / 2) * (x*y - d*(1-z)) *
    Real.exp ((x-t)*y*logSlope z))

private noncomputable def profile (d : ℕ) (x : ℝ) : ℝ := ∑' j : ℤ, term d 0 x j

private lemma term_zero (d : ℕ) (x : ℝ) (j : ℤ) :
    term d 0 x j = (-1 : ℝ)^d * (dyad j)^d / 2 *
      (x*dyad j - d) * Real.exp (- (x*dyad j)) := by
  simp [term, weight, logSlope_zero]

private lemma term_cont (d : ℕ) (j : ℤ) : Continuous (fun q : ℝ × ℝ => term d q.1 q.2 j) := by
  let z : ℝ × ℝ → ℝ := fun q => min (q.1 * dyad j) (1/2)
  have hz : Continuous z := (continuous_fst.mul continuous_const).min continuous_const
  have hl : Continuous (fun q => logSlope (z q)) :=
    logSlope_cont.comp_continuous hz (fun q => show z q < 1 from
      lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hw : Continuous (fun q : ℝ × ℝ => weight (q.1 * dyad j)) :=
    continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_fst.mul continuous_const))))
  change Continuous (fun q : ℝ × ℝ => weight (q.1 * dyad j) *
    (((-1 : ℝ)^d * (dyad j)^d / 2) * (q.2*dyad j - d*(1-z q)) *
      Real.exp ((q.2-q.1)*dyad j*logSlope (z q))))
  exact hw.mul ((continuous_const.mul ((continuous_snd.mul continuous_const).sub
    (continuous_const.mul (continuous_const.sub hz)))).mul
    (Real.continuous_exp.comp (((continuous_snd.sub continuous_fst).mul continuous_const).mul hl)))

private lemma exp_weight_le (d : ℕ) (hd : d = 1 ∨ d = 2) {y : ℝ} (hy : 0 < y) :
    y^d*(y+1)*Real.exp (-(y/2)) ≤ 1000 * min y y⁻¹ := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000)]
  by_cases hy₁ : y ≤ 1
  · have hp : y^d ≤ y := by rcases hd with rfl | rfl <;> norm_num <;> nlinarith
    have he₁ : Real.exp (-(y/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsmall : y^d * (y+1) * Real.exp (-(y/2)) ≤ y*2*1 := by gcongr <;> linarith
    have hi : 1 ≤ y⁻¹ := (one_le_inv₀ hy).2 hy₁
    exact le_min (by linarith) (by linarith)
  · have hy' : 1 ≤ y := le_of_not_ge hy₁
    have h := Real.pow_div_factorial_le_exp (x := y/2) (by positivity) 4
    have h' : y^4 / 384 ≤ Real.exp (y/2) := by
      convert h using 1 <;> norm_num <;> ring
    have hp : y^d * (y+1) * y ≤ 2*y^4 := by
      rcases hd with rfl | rfl <;> norm_num <;> nlinarith
        [mul_nonneg (show 0 ≤ y-1 by linarith) (sq_nonneg y),
         mul_nonneg (show 0 ≤ y-1 by linarith) (pow_nonneg hy.le 3)]
    have hr : y^d * (y+1) * Real.exp (-(y/2)) ≤ 1000 * y⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hy]
      linarith [pow_nonneg hy.le 4]
    exact le_min (hr.trans (mul_le_mul_of_nonneg_left ((inv_le_one₀ hy).2 hy' |>.trans hy') (by norm_num))) hr

private lemma term_le (d : ℕ) (hd : d = 1 ∨ d = 2) {t x : ℝ}
    (ht : t ∈ Icc 0 (1/2)) (hx : x ∈ Icc 1 2) (j : ℤ) :
    ‖term d t x j‖ ≤ 1000 * min (dyad j) (dyad j)⁻¹ := by
  let y := dyad j
  let z := min (t*y) (1/2)
  have hy : 0 < y := dyad_pos j
  have hz : 0 ≤ z := le_min (mul_nonneg ht.1 hy.le) (by norm_num)
  have hz' : z ≤ 1/2 := min_le_right _ _
  have he : (x-t)*y*logSlope z ≤ -(y/2) := by
    calc
      _ ≤ (x-t)*y*(-1) := mul_le_mul_of_nonneg_left (logSlope_le hz hz')
        (mul_nonneg (sub_nonneg.mpr (ht.2.trans (by linarith [hx.1]))) hy.le)
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (show 1/2 ≤ x-t by linarith [ht.2,hx.1]) hy.le
        linarith
  have hw₀ : 0 ≤ weight (t*y) := le_min zero_le_one (le_max_left _ _)
  have hw₁ : weight (t*y) ≤ 1 := min_le_left _ _
  have hpoly : |x*y - (d:ℝ)*(1-z)| ≤ 2*y+2 := by
    have hl : 0 ≤ x*y := mul_nonneg (by linarith [hx.1]) hy.le
    have hr : 0 ≤ (d:ℝ)*(1-z) := mul_nonneg (by positivity) (by linarith)
    have hr' : (d:ℝ)*(1-z) ≤ 2 := by
      calc
        _ ≤ (d:ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by rcases hd with rfl | rfl <;> norm_num
    exact abs_le.mpr ⟨by linarith, by linarith [mul_le_mul_of_nonneg_right hx.2 hy.le]⟩
  have hb : ‖term d t x j‖ ≤ y^d * (y+1) * Real.exp (-(y/2)) := by
    change ‖weight (t*y) * (((-1 : ℝ)^d * y^d / 2) * (x*y - d*(1-z)) *
      Real.exp ((x-t)*y*logSlope z))‖ ≤ _
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hw₀, abs_of_pos hy, abs_of_pos (Real.exp_pos _), show |(2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 1 * ((y^d / 2) * (2*y+2) * Real.exp (-(y/2))) := by
        gcongr
      _ = _ := by ring
  exact hb.trans (exp_weight_le d hd hy)

private lemma scaled_uniform (d : ℕ) (hd : d = 1 ∨ d = 2) :
    TendstoUniformlyOn (fun t x : ℝ => ∑' j : ℤ, term d t x j) (profile d)
      (𝓝[Icc 0 (1/2)] 0) (Icc 1 2) := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => ∑' j : ℤ, term d q.1 q.2 j)
      (Icc 0 (1/2) ×ˢ Icc 1 2) :=
    continuousOn_tsum (fun j => (term_cont d j).continuousOn) (summable_dyad_min.mul_left 1000)
      (fun j q hq => term_le d hd hq.1 hq.2 j)
  exact ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc)
    |>.tendstoUniformlyOn ⟨le_rfl, by norm_num⟩

private lemma profile_cont (d : ℕ) (hd : d = 1 ∨ d = 2) :
    ContinuousOn (profile d) (Icc 1 2) := by
  apply continuousOn_tsum (fun j => ((term_cont d j).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (summable_dyad_min.mul_left 1000)
  exact fun j x hx => term_le d hd ⟨le_rfl, by norm_num⟩ hx j

private noncomputable def h (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) / 2 * q * (1-q)^(n-1)

private noncomputable def Δ (d : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if d = 1 then f (n+1) - f n else f (n+2) - f (n+1) - (f (n+1) - f n)

private lemma h_summable (n : ℕ) : Summable (fun k : ℕ => h n ((1/2:ℝ)^k)) := by
  apply Summable.of_nonneg_of_le _ _
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left ((n:ℝ)/2))
  · intro k
    have hk : 0 ≤ 1-(1/2:ℝ)^k := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    unfold h
    positivity
  · intro k
    have hk : 0 ≤ 1-(1/2:ℝ)^k := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hk (by linarith [show 0 ≤ (1/2:ℝ)^k by positivity]))

private lemma delta_tsum (d n : ℕ) :
    Δ d (fun n => (p n : ℝ)) n = ∑' k : ℕ, Δ d (fun n => h n ((1/2:ℝ)^k)) n := by
  unfold Δ
  split_ifs
  · dsimp only
    rw [(h_summable _).tsum_sub (h_summable _), success_law, success_law]
    rfl
  · rw [((h_summable _).sub (h_summable _)).tsum_sub ((h_summable _).sub (h_summable _)),
      (h_summable _).tsum_sub (h_summable _), (h_summable _).tsum_sub (h_summable _)]
    simp only [success_law, h]

private lemma delta_h (d n : ℕ) (hd : d = 1 ∨ d = 2) (hn : 2 ≤ n) (q : ℝ) :
    Δ d (fun n => h n q) n =
      (-1 : ℝ)^d * q^d / 2 * ((n:ℝ)*q - d*(1-q)) * (1-q)^(n-1) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
  rcases hd with rfl | rfl <;>
    norm_num [Δ, h, show m+2+1-1 = m+1+1 by omega, show m+2+2-1 = m+1+1+1 by omega,
      show m+2-1 = m+1 by omega, pow_succ (1-q) (m+1), pow_succ (1-q) (m+1+1)] <;> ring

private lemma dyad_shift (m : ℕ) (k : ℤ) :
    (1/2 : ℝ)^m * dyad (k + m) = dyad k := by
  simp only [dyad, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, one_div, inv_pow]
  rw [mul_left_comm, inv_mul_cancel₀ (by positivity : (2:ℝ)^m ≠ 0), mul_one]

private lemma term_dyadic (d m n k : ℕ) (hd : d = 1 ∨ d = 2) (hn : 2 ≤ n) :
    term d ((1/2:ℝ)^m) ((n:ℝ)*(1/2:ℝ)^m) (-(k:ℤ) + m) =
      ((2:ℝ)^m)^d * Δ d (fun n => h n ((1/2:ℝ)^k)) n := by
  let t : ℝ := (1/2:ℝ)^m
  let y := dyad (-(k:ℤ) + m)
  have ht : 0 < t := by dsimp [t]; positivity
  have hy : 0 < y := dyad_pos _
  have eq : t*y = (1/2:ℝ)^k := by
    exact (dyad_shift m (-(k:ℤ))).trans (by simp [dyad,zpow_neg,inv_pow])
  have ht' : (2:ℝ)^m = t⁻¹ := by simp [t, inv_pow]
  change term d t ((n:ℝ)*t) (-(k:ℤ)+m) = _
  rw [delta_h d n hd hn, ht', ←eq]
  by_cases hk : k = 0
  · subst k
    have e : t*y = 1 := by simpa using eq
    unfold term
    change weight (t*y) * _ = _
    rw [e]
    norm_num [weight, zero_pow (by omega : n-1 ≠ 0)]
  · have hq : t*y ≤ 1/2 := by
      rw [eq]
      simpa only [pow_one] using
        (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (show 1 ≤ k by omega))
    have wx : weight (t*y) = 1 := by
      unfold weight
      exact min_eq_left ((show (1:ℝ) ≤ 2-2*(t*y) by linarith).trans (le_max_right _ _))
    have hx : ((n:ℝ)*t-t)*y*logSlope (t*y) = (n-1:ℕ) * Real.log (1-t*y) := by
      rw [logSlope_formula (mul_ne_zero ht.ne' hy.ne'), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      field_simp
    have exp_eq : Real.exp (((n:ℝ)*t-t)*y*logSlope (t*y)) = (1-t*y)^(n-1) := by
      rw [hx, Real.exp_nat_mul, Real.exp_log (by linarith)]
    change weight (t*y) * (((-1 : ℝ)^d * y^d / 2) *
      ((n:ℝ)*t*y - d*(1-min (t*y) (1/2))) *
      Real.exp (((n:ℝ)*t-t)*y*logSlope (min (t*y) (1/2)))) = _
    rw [wx, one_mul, min_eq_left hq, exp_eq]
    rw [mul_pow, inv_pow]
    field_simp

private lemma half_pow_mem (m : ℕ) (hm : 1 ≤ m) : (1/2:ℝ)^m ∈ Icc 0 (1/2) := by
  refine ⟨by positivity, ?_⟩
  simpa only [pow_one] using
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hm)

private lemma scaled_series (d m n : ℕ) (hd : d = 1 ∨ d = 2) (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hx : (n:ℝ)*(1/2:ℝ)^m ∈ Icc 1 2) :
    ((2:ℝ)^m)^d * Δ d (fun n => (p n:ℝ)) n =
      ∑' j : ℤ, term d ((1/2:ℝ)^m) ((n:ℝ)*(1/2:ℝ)^m) j := by
  let F := fun j : ℤ => term d ((1/2:ℝ)^m) ((n:ℝ)*(1/2:ℝ)^m) j
  have sm : Summable F := Summable.of_norm_bounded (summable_dyad_min.mul_left 1000)
    (fun j => term_le d hd (half_pow_mem m hm) hx j)
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (m:ℤ))
  have sm' : Summable (fun j : ℤ => F (e j)) := e.summable_iff.mpr sm
  obtain ⟨hs₁,hs₂⟩ := summable_int_iff_summable_nat_and_neg.mp sm'
  have hs₂' : Summable (fun k : ℕ => F (e (-((k:ℤ)+1)))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs₂
  have zero : (∑' k : ℕ, F (e (-((k:ℤ)+1)))) = 0 := by
    trans ∑' _ : ℕ, (0:ℝ)
    · apply tsum_congr
      intro k
      change term d ((1/2:ℝ)^m) ((n:ℝ)*(1/2:ℝ)^m) (-(-((k:ℤ)+1))+ (m:ℤ)) = 0
      rw [neg_neg]
      have e' : (1/2:ℝ)^m * dyad ((k:ℤ)+1+ (m:ℤ)) = dyad ((k:ℤ)+1) := by
        simpa [sub_eq_add_neg] using dyad_shift m ((k:ℤ)+1)
      have h' : 1 ≤ dyad ((k:ℤ)+1) := by
        simpa [dyad] using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show (0:ℤ) ≤ k+1 by omega)
      have hw : weight (dyad ((k:ℤ)+1)) = 0 := by
        simp [weight, max_eq_left (show 2-2*dyad ((k:ℤ)+1) ≤ 0 by linarith)]
      simp only [term, e', hw, zero_mul]
    · simp
  calc
    _ = ∑' k : ℕ, ((2:ℝ)^m)^d * Δ d (fun n => h n ((1/2:ℝ)^k)) n := by
      rw [delta_tsum, tsum_mul_left]
    _ = ∑' k : ℕ, F (e (k:ℤ)) := tsum_congr (fun k => (term_dyadic d m n k hd hn).symm)
    _ = ∑' j : ℤ, F (e j) := by
      have s := tsum_of_nat_of_neg_add_one (f := fun j : ℤ => F (e j)) hs₁ hs₂'
      rw [zero, add_zero] at s
      exact s.symm
    _ = _ := e.tsum_eq F

private lemma profile_deriv {x : ℝ} (hx : x ∈ Ioo 1 2) :
    HasDerivAt (profile 1) (profile 2 x) x := by
  unfold profile
  refine hasDerivAt_tsum_of_isPreconnected (g := fun j x => term 1 0 x j)
    (g' := fun j x => term 2 0 x j) (summable_dyad_min.mul_left 1000) isOpen_Ioo
    (convex_Ioo _ _).isPreconnected ?_ ?_ hx ?_ hx
  · intro j x _
    let y := dyad j
    have h₁ : HasDerivAt (fun x : ℝ => x*y) y x := by
      simpa using (hasDerivAt_id x).mul_const y
    have hh := ((h₁.sub_const 1).const_mul ((-1:ℝ)*y/2)).mul h₁.neg.exp
    change HasDerivAt (fun z : ℝ => (-1*y/2)*(z*y-1) * Real.exp (-(z*y)))
      ((-1*y/2)*y*Real.exp (-(x*y)) + (-1*y/2)*(x*y-1)*(Real.exp (-(x*y))*(-y))) x at hh
    have e₁ : (fun z : ℝ => term 1 0 z j) =
        (fun z : ℝ => (-1*y/2)*(z*y-1) * Real.exp (-(z*y))) := by
      funext z
      simp [term_zero,y]
    have e₂ : term 2 0 x j =
        (-1*y/2)*y*Real.exp (-(x*y)) + (-1*y/2)*(x*y-1)*(Real.exp (-(x*y))*(-y)) := by
      rw [term_zero]
      change (-1:ℝ)^2*y^2/2*(x*y-(2:ℕ))*Real.exp (-(x*y)) = _
      norm_num
      ring
    rwa [e₁,e₂]
  · exact fun j x hx => term_le 2 (Or.inr rfl) ⟨le_rfl, by norm_num⟩ ⟨hx.1.le,hx.2.le⟩ j
  · exact Summable.of_norm_bounded (summable_dyad_min.mul_left 1000)
      (fun j => term_le 1 (Or.inl rfl) ⟨le_rfl, by norm_num⟩ ⟨hx.1.le,hx.2.le⟩ j)

private noncomputable def errorMargin : ℝ := 1 / 2000000

private lemma errorMargin_pos : 0 < errorMargin := by norm_num [errorMargin]

open scoped BigOperators

/-- Taylor polynomials and geometric tail bounds certify the profile signs on intervals. -/
private def ratTaylor (n : ℕ) (z : ℚ) : ℚ :=
  ∑ k ∈ Finset.range n, z^k / k.factorial

private noncomputable def taylor (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, z^k / k.factorial

private lemma cast_ratTaylor (n : ℕ) (z : ℚ) :
    (ratTaylor n z : ℝ) = taylor n z := by simp [ratTaylor, taylor]

private def rounded (q : ℚ) : ℚ := (⌊q * 10^20⌋ : ℤ) / 10^20

private lemma rounded_error (q : ℚ) : |(rounded q : ℝ) - q| ≤ 1 / 10^20 := by
  have hlo := Int.floor_le (q * 10^20)
  have hhi := Int.lt_floor_add_one (q * 10^20)
  change (⌊q * 10^20⌋ : ℚ) ≤ q * 10^20 at hlo
  change q * 10^20 < (⌊q * 10^20⌋ : ℚ) + 1 at hhi
  have lo : ((⌊q * 10^20⌋ : ℤ) : ℝ) ≤ (q:ℝ) * 10^20 := by exact_mod_cast hlo
  have hi : (q:ℝ) * 10^20 < ((⌊q * 10^20⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
  apply abs_le.mpr
  push_cast [rounded]
  norm_num at lo hi ⊢
  constructor <;> linarith

private lemma rounded_mem (q : ℚ) (hq : q ∈ Icc 0 1) : rounded q ∈ Icc 0 1 := by
  have h₀ : 0 ≤ ⌊q * 10^20⌋ := Int.floor_nonneg.mpr (mul_nonneg hq.1 (by positivity))
  have h₁ := Int.floor_le (q * 10^20)
  change (⌊q * 10^20⌋ : ℚ) ≤ q * 10^20 at h₁
  exact ⟨div_nonneg (by exact_mod_cast h₀) (by positivity), (div_le_one (by positivity)).2
    (h₁.trans (by
      calc
        q * 10^20 ≤ 1 * 10^20 := by gcongr; exact hq.2
        _ = _ := one_mul _))⟩

private def expBase (q : ℚ) : ℚ := rounded (min 1 (max 0 (ratTaylor 20 (-q/64))))

private lemma expBase_mem (q : ℚ) : expBase q ∈ Icc 0 1 :=
  rounded_mem _ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma expBase_error (q : ℚ) (hq : q ∈ Icc 0 64) :
    |(expBase q : ℝ) - Real.exp (-(q:ℝ)/64)| ≤ 1/10^18 := by
  let x := -(q:ℝ)/64
  have hq₀ : (0:ℝ) ≤ q := by exact_mod_cast hq.1
  have hq₁ : (q:ℝ) ≤ 64 := by exact_mod_cast hq.2
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have ht : |Real.exp x - taylor 20 x| ≤ 21 / (((20:ℕ).factorial : ℝ) * 20) := by
    refine (Real.exp_bound hx (n := 20) (by decide)).trans ?_
    change |x|^20 * (21 / (((20:ℕ).factorial : ℝ) * 20)) ≤ _
    simpa using mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 21 / (((20:ℕ).factorial : ℝ) * 20))
      (pow_le_one₀ (abs_nonneg x) hx : |x|^20 ≤ 1)
  have he : Real.exp x ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by dsimp [x]; linarith)⟩
  have hc : |min 1 (max 0 (taylor 20 x)) - Real.exp x| ≤ 21 / (((20:ℕ).factorial : ℝ) * 20) := by
    rw [abs_sub_comm] at ht
    rcases abs_le.mp ht with ⟨l,u⟩
    have heps : 0 ≤ (21 / (((20:ℕ).factorial : ℝ) * 20) : ℝ) := by positivity
    have hm : Real.exp x - 21 / (((20:ℕ).factorial : ℝ) * 20) ≤ min 1 (max 0 (taylor 20 x)) :=
      le_min (by linarith [he.2]) ((show _ ≤ taylor 20 x by linarith).trans (le_max_right _ _))
    have hM : min 1 (max 0 (taylor 20 x)) ≤ Real.exp x + 21 / (((20:ℕ).factorial : ℝ) * 20) :=
      (min_le_right _ _).trans (max_le (by linarith [he.1]) (by linarith))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hr := rounded_error (min 1 (max 0 (ratTaylor 20 (-q/64))))
  have ce : ((min 1 (max 0 (ratTaylor 20 (-q/64))) : ℚ) : ℝ) =
      min 1 (max 0 (taylor 20 x)) := by
    push_cast [cast_ratTaylor]
    rfl
  rw [ce] at hr
  unfold expBase
  refine (abs_sub_le _ (min 1 (max 0 (taylor 20 x))) _).trans ((add_le_add hr hc).trans ?_)
  have hconst : 1 / (10:ℝ)^20 + 21 / (((20:ℕ).factorial : ℝ) * 20) ≤ 1 / 10^18 := by norm_num
  exact hconst

private def expSquare (q : ℚ) : ℕ → ℚ
  | 0 => expBase q
  | n+1 => rounded (expSquare q n ^ 2)

private lemma expSquare_mem (q : ℚ) (n : ℕ) : expSquare q n ∈ Icc 0 1 := by
  induction n with
  | zero => exact expBase_mem q
  | succ n ih =>
    exact rounded_mem _ ⟨sq_nonneg _, pow_le_one₀ ih.1 ih.2⟩

private lemma expSquare_error (q : ℚ) (hq : q ∈ Icc 0 64) (n : ℕ) :
    |(expSquare q n : ℝ) - Real.exp (-(q:ℝ)/64 * 2^n)| ≤ (3:ℝ)^n / 10^18 := by
  induction n with
  | zero => simpa [expSquare] using expBase_error q hq
  | succ n ih =>
    let a := (expSquare q n : ℝ)
    let b := Real.exp (-(q:ℝ)/64 * 2^n)
    have ha : a ∈ Icc 0 1 := by
      constructor
      · dsimp [a]; exact_mod_cast (expSquare_mem q n).1
      · dsimp [a]; exact_mod_cast (expSquare_mem q n).2
    have hq₀ : (0:ℝ) ≤ q := by exact_mod_cast hq.1
    have hb : b ∈ Icc 0 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))⟩
    have hs : |a^2 - b^2| ≤ 2 * ((3:ℝ)^n / 10^18) := by
      rw [show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul,
        abs_of_nonneg (add_nonneg ha.1 hb.1), mul_comm]
      gcongr
      linarith [ha.2,hb.2]
    have he : Real.exp (-(q:ℝ)/64 * 2^(n+1)) = b^2 := by
      dsimp [b]
      rw [← Real.exp_nat_mul]
      congr 1
      rw [pow_succ]
      push_cast
      ring
    have hr := rounded_error (expSquare q n ^ 2)
    rw [Rat.cast_pow] at hr
    change |(expSquare q (n+1) : ℝ) - a^2| ≤ 1/10^20 at hr
    rw [he]
    refine (abs_sub_le _ (a^2) _).trans ((add_le_add hr hs).trans ?_)
    rw [pow_succ]
    have h3 : 1 ≤ (3:ℝ)^n := one_le_pow₀ (by norm_num)
    norm_num at hr ⊢
    rw [pow_succ]
    linarith

private def expApprox (q : ℚ) : ℚ := expSquare q 6

private lemma expApprox_error (q : ℚ) (hq : q ∈ Icc 0 64) :
    |(expApprox q : ℝ) - Real.exp (-(q:ℝ))| ≤ 1/10^15 := by
  have ht := expSquare_error q hq 6
  have he : -(q:ℝ)/64 * 2^6 = -(q:ℝ) := by ring
  rw [he] at ht
  exact ht.trans (by norm_num)

private def yRat (j : ℕ) : ℚ := (2:ℚ)^((j:ℤ)-31)

private lemma yRat_cast (j : ℕ) : (yRat j : ℝ) = dyad ((j:ℤ)-31) := by
  simp [yRat, dyad]

private def aa (c : ℚ) (d k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 37,
    ((-1:ℚ)^d * yRat j^d / 2) * (c*yRat j - d) *
      expApprox (c*yRat j) * ((-yRat j)^k / k.factorial)

private def bb (c : ℚ) (d k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 37,
    ((-1:ℚ)^d * yRat j^d / 2) * yRat j *
      expApprox (c*yRat j) * ((-yRat j)^k / k.factorial)

private def variation (c r : ℚ) (d : ℕ) : ℚ :=
  (∑ k ∈ Finset.range 12, |aa c d (k+1) + bb c d k| * r^(k+1)) +
    |bb c d 12| * r^13

private def cert (l u : ℚ) (d : ℕ) (sgn : ℚ) : Prop :=
  let c := (l+u)/2
  let r := (u-l)/2
  1/1000000 < sgn * aa c d 0 - variation c r d

private instance (l u : ℚ) (d : ℕ) (sgn : ℚ) : Decidable (cert l u d sgn) :=
  inferInstanceAs (Decidable (1/1000000 < sgn * aa ((l+u)/2) d 0 - variation ((l+u)/2) ((u-l)/2) d))

private lemma coeff_abs (d : ℕ) (hd : d = 1 ∨ d = 2)
    {x y : ℝ} (hx : x ∈ Icc 1 2) (hy : 0 ≤ y) :
    |((-1:ℝ)^d*y^d/2)*(x*y-d)| ≤ y^d*(y+1) := by
  have hd' : (d:ℝ) ≤ 2 := by rcases hd with rfl | rfl <;> norm_num
  have hc : |x*y-d| ≤ 2*y+2 := by
    apply abs_le.mpr
    have hh := mul_le_mul_of_nonneg_right hx.2 hy
    have hn : 0 ≤ x*y := mul_nonneg (by linarith [hx.1]) hy
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hy,
    show |(2:ℝ)| = 2 by norm_num]
  calc _ ≤ y^d/2*(2*y+2) := by gcongr
       _ = _ := by ring

private lemma term_tail_bound (d : ℕ) (hd : d = 1 ∨ d = 2) {x : ℝ} (hx : x ∈ Icc 1 2)
    (j : ℤ) :
    |term d 0 x j| ≤ (dyad j)^d * (dyad j + 1) * Real.exp (-(dyad j)) := by
  rw [term_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul (coeff_abs d hd hx (dyad_pos j).le)
    (Real.exp_le_exp.mpr (by nlinarith [hx.1, (dyad_pos j).le])) (Real.exp_pos _).le
    (mul_nonneg (pow_nonneg (dyad_pos j).le _) (by linarith [dyad_pos j]))

private lemma term_tail_low (d : ℕ) (hd : d = 1 ∨ d = 2) {x : ℝ} (hx : x ∈ Icc 1 2)
    {j : ℤ} (hj : j ≤ 0) : |term d 0 x j| ≤ 2 * dyad j := by
  let y := dyad j
  have hy : 0 < y := dyad_pos j
  have hy' : y ≤ 1 := by
    simpa [y,dyad] using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  have hp : y^d ≤ y := by rcases hd with rfl | rfl <;> norm_num <;> nlinarith
  calc
    _ ≤ y^d*(y+1)*Real.exp (-y) := term_tail_bound d hd hx j
    _ ≤ y*2*1 := by
      have hExp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)
      have hPlus : y+1 ≤ 2 := by linarith
      gcongr
    _ = _ := by ring

private lemma term_tail_high (d : ℕ) (hd : d = 1 ∨ d = 2) {x : ℝ} (hx : x ∈ Icc 1 2)
    {j : ℤ} (hj : 6 ≤ j) : |term d 0 x j| ≤ 1000 * (1/2:ℝ)^32 * (dyad j)⁻¹ := by
  let y := dyad j
  have hy : 0 < y := dyad_pos j
  have hy' : 64 ≤ y := by
    change (64:ℝ) ≤ (2:ℝ)^j
    calc
      (64:ℝ) = (2:ℝ)^(6:ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hj
  have he : Real.exp (-(y/2)) ≤ (1/2:ℝ)^32 := by
    calc
      _ ≤ Real.exp (-32) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1))^32 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := by
        gcongr
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)])
  have hb := (exp_weight_le d hd hy).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  calc
    _ ≤ y^d*(y+1)*Real.exp (-y) := term_tail_bound d hd hx j
    _ = y^d*(y+1)*(Real.exp (-(y/2))*Real.exp (-(y/2))) := by
      rw [← Real.exp_add, show -(y/2)+ -(y/2) = -y by ring]
    _ = y^d*(y+1)*Real.exp (-(y/2))*Real.exp (-(y/2)) := by simp only [mul_assoc]
    _ ≤ (1000*y⁻¹)*(1/2:ℝ)^32 := mul_le_mul hb he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private lemma profile_truncation (d : ℕ) (hd : d = 1 ∨ d = 2) {x : ℝ} (hx : x ∈ Icc 1 2) :
    |profile d x - ∑ j ∈ Finset.range 37, term d 0 x ((j:ℤ)-31)| ≤ 1/10^8 := by
  let f := term d 0 x
  let e : ℤ ≃ ℤ := Equiv.addRight (-31)
  have sm : Summable f := Summable.of_norm_bounded (summable_dyad_min.mul_left 1000)
      (fun j => term_le d hd ⟨le_rfl, by norm_num⟩ hx j)
  have sm' : Summable (fun j : ℤ => f (e j)) := e.summable_iff.mpr sm
  have ⟨sp,sn⟩ := summable_int_iff_summable_nat_and_neg.mp sm'
  have sn' : Summable (fun k : ℕ => f (e (-((k:ℤ)+1)))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr sn
  let a : ℕ → ℝ := fun j => f ((j:ℤ)+6)
  let b : ℕ → ℝ := fun j => f (-(j:ℤ)-32)
  have ea : (fun j : ℕ => f (e ((j+37:ℕ):ℤ))) = a := by
    funext j
    change f (((j+37:ℕ):ℤ)+(-31)) = f ((j:ℤ)+6)
    congr 1
    omega
  have eb : (fun k : ℕ => f (e (-((k:ℤ)+1)))) = b := by
    funext j
    change f (-((j:ℤ)+1)+(-31)) = f (-(j:ℤ)-32)
    congr 1
    omega
  have eq : profile d x =
      (∑ j ∈ Finset.range 37, term d 0 x ((j:ℤ)-31)) + (∑' j, a j) + ∑' j, b j := by
    change (∑' j, f j) = _
    have hsp := sp.sum_add_tsum_nat_add 37
    change (∑ j ∈ Finset.range 37, term d 0 x ((j:ℤ)-31)) +
      (∑' j : ℕ, f (e ((j+37:ℕ):ℤ))) = ∑' j : ℕ, f (e (j:ℤ)) at hsp
    rw [ea] at hsp
    calc
      _ = ∑' j : ℤ, f (e j) := (e.tsum_eq f).symm
      _ = (∑' j : ℕ, f (e (j:ℤ))) + ∑' j : ℕ, f (e (-((j:ℤ)+1))) :=
        tsum_of_nat_of_neg_add_one (f := fun j : ℤ => f (e j)) sp sn'
      _ = _ := by rw [← hsp,eb]
  have poweq (j : ℕ) : (dyad ((j:ℤ)+6))⁻¹ = (1/2:ℝ)^j / 64 := by
    unfold dyad
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, mul_inv_rev,
      show (2:ℝ)^(6:ℤ) = 64 by norm_num,
      show (1/2:ℝ)^j = ((2:ℝ)^j)⁻¹ by simp [inv_pow]]
    ring
  have poweq' (j : ℕ) : dyad (-(j:ℤ)-32) = (1/2:ℝ)^j / 2^32 := by
    unfold dyad
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_neg, zpow_natCast,
      show (2:ℝ)^(32:ℤ) = 2^32 by norm_num,
      show (1/2:ℝ)^j = ((2:ℝ)^j)⁻¹ by simp [inv_pow]]
  have geom : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have geom_sum : (∑' n : ℕ, (1/2:ℝ)^n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have ha (j : ℕ) : ‖a j‖ ≤ (1000 * (1/2:ℝ)^32 / 64) * (1/2)^j := by
    have h := term_tail_high d hd hx (j := (j:ℤ)+6) (by omega)
    rw [poweq] at h
    rw [Real.norm_eq_abs]
    change |term d 0 x ((j:ℤ)+6)| ≤ _
    convert h using 1 <;> ring
  have hb (j : ℕ) : ‖b j‖ ≤ (2 / (2:ℝ)^32) * (1/2)^j := by
    have h := term_tail_low d hd hx (j := -(j:ℤ)-32) (by omega)
    rw [poweq'] at h
    rw [Real.norm_eq_abs]
    change |term d 0 x (-(j:ℤ)-32)| ≤ _
    convert h using 1 <;> ring
  have bound (g : ℕ → ℝ) (C : ℝ) (hg : ∀ j, ‖g j‖ ≤ C * (1/2:ℝ)^j) :
      |∑' j, g j| ≤ 2*C := by
    have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (g j)) hg (geom.mul_left C)
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    calc
      _ ≤ ∑' j, C * (1/2:ℝ)^j := hs.tsum_le_tsum hg (geom.mul_left C)
      _ = _ := by rw [tsum_mul_left,geom_sum,mul_comm]
  rw [eq, show ∀ A B C : ℝ, A+B+C-A = B+C by intros; ring]
  refine (abs_add_le _ _).trans ((add_le_add (bound a _ ha) (bound b _ hb)).trans ?_)
  norm_num

private lemma exp_taylor_13 {z : ℝ} (hz : |z| ≤ 2) :
    |Real.exp z - taylor 13 z| ≤ |z|^13 / (13:ℕ).factorial * 2 := by
  have hc : ‖(z:ℂ)‖ / ((13:ℕ).succ:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real]
    norm_num
    linarith
  have h := Complex.exp_bound' hc
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, taylor] using h

private lemma taylor_abs {z : ℝ} (hz : |z| ≤ 2) : |taylor 13 z| ≤ 9 := by
  have h := (norm_sum_le (Finset.range 13) (fun k => z^k / (k.factorial:ℝ)))
  simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at h
  have he : Real.exp (2:ℝ) ≤ 9 := by
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num, Real.exp_nat_mul]
    have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    norm_num at hpow ⊢
    exact hpow
  exact h.trans ((Real.sum_le_exp_of_nonneg (abs_nonneg z) 13).trans ((Real.exp_le_exp.mpr hz).trans he))

private lemma finite_term_error (d : ℕ) (hd : d = 1 ∨ d = 2)
    {c : ℚ} (hc : (c:ℝ) ∈ Icc 1 2) {x : ℝ} (hx : x ∈ Icc 1 2)
    (hr : |x-(c:ℝ)| ≤ 1/16) {j : ℕ} (hj : j < 37) :
    |term d 0 x ((j:ℤ)-31) -
        (((-1:ℝ)^d * (yRat j:ℝ)^d / 2) * (x*(yRat j:ℝ)-d) *
          (expApprox (c*yRat j):ℝ) * taylor 13 (-(yRat j:ℝ)*(x-(c:ℝ))))| ≤ 5/10^9 := by
  let y : ℝ := yRat j
  let z : ℝ := -y*(x-(c:ℝ))
  let A : ℝ := ((-1:ℝ)^d*y^d/2)*(x*y-d)
  have hy_eq : y = dyad ((j:ℤ)-31) := yRat_cast _
  have hy : 0 < y := hy_eq ▸ dyad_pos _
  have hy' : y ≤ 32 := by
    rw [hy_eq,dyad]
    have hj' : (j:ℤ)-31 ≤ 5 := by omega
    exact (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj').trans_eq (by norm_num)
  have hz : |z| ≤ y/16 := by
    dsimp [z]
    rw [abs_mul,abs_neg,abs_of_pos hy]
    linarith [mul_le_mul_of_nonneg_left hr hy.le]
  have hz' : |z| ≤ 2 := by linarith
  have ha : |A| ≤ y^d*(y+1) := coeff_abs d hd hx hy.le
  have ha₁ : |A| ≤ 34000 := by
    refine ha.trans (le_trans (b := 32^d*(32+1)) ?_ ?_)
    · gcongr
    · rcases hd with rfl | rfl <;> norm_num
  have ha' : |A| *Real.exp (-(y/2)) ≤ 1000 := by
    refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ((exp_weight_le d hd hy).trans ?_)
    have hm : min y y⁻¹ ≤ 1 := by
      by_cases h : y ≤ 1
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans ((inv_le_one₀ hy).2 (by linarith))
    linarith
  have he : Real.exp (-((c:ℝ)*y)) ≤ Real.exp (-(y/2)) * Real.exp (-(y/2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hc.1])
  have hzpow : (|z|^13 / (13:ℕ).factorial) *Real.exp (-(y/2)) ≤ (1/8:ℝ)^13 := by
    have h := Real.pow_div_factorial_le_exp (x := y/2) (by positivity) 13
    have h' : (y/2)^13 / (13:ℕ).factorial * Real.exp (-(y/2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h
    calc
      _ ≤ ((y/16)^13 / (13:ℕ).factorial) *Real.exp (-(y/2)) := by gcongr
      _ = (1/8:ℝ)^13 * ((y/2)^13 / (13:ℕ).factorial * Real.exp (-(y/2))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h'
  have h₁ : |A*Real.exp (-((c:ℝ)*y))*Real.exp z -
                    A*Real.exp (-((c:ℝ)*y))*taylor 13 z| ≤ 4/10^9 := by
    rw [← mul_sub,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |A| *(Real.exp (-(y/2))*Real.exp (-(y/2))) *
        (|z|^13 / (13:ℕ).factorial * 2) := by gcongr; exact exp_taylor_13 hz'
      _ = 2*(|A| *Real.exp (-(y/2))) *
        ((|z|^13 / (13:ℕ).factorial) *Real.exp (-(y/2))) := by ring
      _ ≤ 2*1000*(1/8:ℝ)^13 := by gcongr
      _ ≤ _ := by norm_num
  have cq : c*yRat j ∈ Icc 0 64 := by
    constructor
    · have hh : 0 ≤ (c:ℝ)*(yRat j:ℝ) := mul_nonneg (by linarith [hc.1]) hy.le
      exact_mod_cast hh
    · have hh : (c:ℝ)*(yRat j:ℝ) ≤ 64 :=
        (mul_le_mul hc.2 hy' hy.le (by norm_num)).trans_eq (by norm_num)
      exact_mod_cast hh
  have h₂ : |A*Real.exp (-((c:ℝ)*y))*taylor 13 z -
                    A*(expApprox (c*yRat j):ℝ)*taylor 13 z| ≤ 1/10^9 := by
    have ee := expApprox_error _ cq
    rw [abs_sub_comm, Rat.cast_mul] at ee
    rw [← sub_mul, ← mul_sub,abs_mul,abs_mul]
    have hmul := mul_le_mul ha₁ ee (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 34000)
    have hmul' := mul_le_mul hmul (taylor_abs hz') (abs_nonneg _)
      (by positivity : (0:ℝ) ≤ 34000 * (1/10^15))
    exact hmul'.trans (by norm_num)
  rw [term_zero, ←hy_eq]
  change |A*Real.exp (-(x*y)) - A*(expApprox (c*yRat j):ℝ)*taylor 13 z| ≤ _
  rw [show -(x*y) = -((c:ℝ)*y)+z by dsimp [z]; ring, Real.exp_add, ← mul_assoc]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

private noncomputable def poly (c : ℚ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 37,
    (((-1:ℝ)^d*(yRat j:ℝ)^d/2)*(x*(yRat j:ℝ)-d)) *
    (expApprox (c*yRat j):ℝ) * taylor 13 (-(yRat j:ℝ)*(x-(c:ℝ)))

private lemma poly_error (d : ℕ) (hd : d = 1 ∨ d = 2)
    {c : ℚ} (hc : (c:ℝ) ∈ Icc 1 2) {x : ℝ} (hx : x ∈ Icc 1 2)
    (hr : |x-(c:ℝ)| ≤ 1/16) :
    |profile d x - poly c d x| ≤ 1/4000000 := by
  have hfin : |(∑ j ∈ Finset.range 37, term d 0 x ((j:ℤ)-31)) - poly c d x| ≤ 37 * (5/10^9) := by
    unfold poly
    rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum (s := Finset.range 37)
      (fun j hj => finite_term_error d hd hc hx hr (Finset.mem_range.mp hj))
    simpa only [Real.norm_eq_abs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_ofNat] using h
  exact (abs_sub_le _ _ _).trans ((add_le_add (profile_truncation d hd hx) hfin).trans (by norm_num))

private lemma poly_coeff (c : ℚ) (d : ℕ) (x : ℝ) :
    poly c d x = (aa c d 0 : ℝ) +
      (∑ k ∈ Finset.range 12, ((aa c d (k+1) + bb c d k : ℚ):ℝ) * (x-c)^(k+1)) +
      (bb c d 12 : ℝ) * (x-c)^13 := by
  let u := x-(c:ℝ)
  have e (k : ℕ) (j : ℕ) :
      (((-1:ℝ)^d*(yRat j:ℝ)^d/2)*(x*(yRat j:ℝ)-d)) *
        (expApprox (c*yRat j):ℝ) *
        ((-(yRat j:ℝ)*u)^k / k.factorial) =
      (((-1:ℝ)^d*(yRat j:ℝ)^d/2)*((c:ℝ)*(yRat j:ℝ)-d) *
        (expApprox (c*yRat j):ℝ) * ((-(yRat j:ℝ))^k / k.factorial))*u^k +
      (((-1:ℝ)^d*(yRat j:ℝ)^d/2)*(yRat j:ℝ) *
        (expApprox (c*yRat j):ℝ) * ((-(yRat j:ℝ))^k / k.factorial))*u^(k+1) := by
    rw [mul_pow, pow_succ u]
    dsimp [u]
    ring
  have eq : poly c d x =
      ∑ k ∈ Finset.range 13, ((aa c d k : ℝ) * u^k + (bb c d k : ℝ) * u^(k+1)) := by
    unfold poly taylor
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    change (∑ j ∈ Finset.range 37, _ * ((-(yRat j:ℝ)*u)^k / k.factorial)) = _
    simp_rw [e,Finset.sum_add_distrib,← Finset.sum_mul]
    simp [aa,bb]
  have splitA := Finset.sum_range_succ' (fun k => (aa c d k:ℝ)*u^k) 12
  have splitB := Finset.sum_range_succ (fun k => (bb c d k:ℝ)*u^(k+1)) 12
  rw [eq, Finset.sum_add_distrib, splitA, splitB]
  have ss : (∑ k ∈ Finset.range 12, ((aa c d (k+1):ℝ) + (bb c d k:ℝ))*u^(k+1)) =
      (∑ k ∈ Finset.range 12, (aa c d (k+1):ℝ)*u^(k+1)) +
      (∑ k ∈ Finset.range 12, (bb c d k:ℝ)*u^(k+1)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  change _ = (aa c d 0:ℝ) +
    (∑ k ∈ Finset.range 12, ((aa c d (k+1) + bb c d k : ℚ):ℝ)*u^(k+1)) +
    (bb c d 12:ℝ)*u^13
  push_cast
  rw [ss]
  simp only [pow_zero, mul_one]
  abel

private lemma poly_variation (c r : ℚ) (d : ℕ) {x : ℝ} (hu : |x-(c:ℝ)| ≤ r) :
    |poly c d x - (aa c d 0 : ℝ)| ≤ variation c r d := by
  rw [poly_coeff, show ∀ A B C : ℝ, A+B+C-A = B+C by intros; ring]
  apply (abs_add_le _ _).trans
  unfold variation
  push_cast
  apply add_le_add
  · rw [← Real.norm_eq_abs]
    refine (norm_sum_le (E := ℝ) _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    gcongr
  · rw [abs_mul, abs_pow]
    gcongr

private lemma profile_cert (l u : ℚ) (d : ℕ) (hd : d = 1 ∨ d = 2) (sgn : ℚ)
    (hs : sgn = 1 ∨ sgn = -1) (hl : 1 ≤ l) (hu : u ≤ 2) (hw : u-l ≤ 1/8)
    (certified : cert l u d sgn) {x : ℝ} (hx : x ∈ Icc (l:ℝ) (u:ℝ)) :
    1/2000000 < (sgn:ℝ)*profile d x := by
  let c : ℚ := (l+u)/2
  let r : ℚ := (u-l)/2
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hu' : (u:ℝ) ≤ 2 := by exact_mod_cast hu
  have hw' : (u:ℝ)-(l:ℝ) ≤ 1/8 := by
    have hh := Rat.cast_le (K := ℝ).mpr hw
    push_cast at hh
    exact hh
  have hbelow := hx.1
  have habove := hx.2
  have hc : (c:ℝ) ∈ Icc 1 2 := by
    push_cast [c]
    exact ⟨by linarith, by linarith⟩
  have hr : |x-(c:ℝ)| ≤ r := by
    push_cast [c, r]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hr' : (r:ℝ) ≤ 1/16 := by push_cast [r]; linarith
  have he := abs_le.mp (poly_error d hd hc ⟨hl'.trans hx.1,hx.2.trans hu'⟩ (hr.trans hr'))
  have hv := abs_le.mp (poly_variation c r d hr)
  change (1:ℚ)/1000000 < sgn * aa c d 0 - variation c r d at certified
  have hcert : (1:ℝ)/1000000 < (sgn:ℝ) * (aa c d 0:ℝ) - (variation c r d:ℝ) := by
    have hh := Rat.cast_lt (K := ℝ).mpr certified
    push_cast at hh
    exact hh
  rcases hs with rfl | rfl <;> push_cast at hcert ⊢ <;> linarith
private lemma cert_1 : cert (1) (9/8) 1 (-1) := by decide +kernel

private lemma cert_2 : cert (9/8) (5/4) 1 (-1) := by decide +kernel

private lemma cert_3 : cert (5/4) (21/16) 2 (1) := by decide +kernel

private lemma cert_4 : cert (21/16) (183/128) 1 (1) := by decide +kernel

private lemma cert_5 : cert (183/128) (99/64) 1 (1) := by decide +kernel

private lemma cert_6 : cert (99/64) (213/128) 1 (1) := by decide +kernel

private lemma cert_7 : cert (213/128) (57/32) 1 (1) := by decide +kernel

private lemma cert_8 : cert (57/32) (59/32) 2 (-1) := by decide +kernel

private lemma cert_9 : cert (59/32) (123/64) 1 (-1) := by decide +kernel

private lemma cert_10 : cert (123/64) (2) 1 (-1) := by decide +kernel

private theorem profile_signs :
    (∀ x ∈ Icc (1:ℝ) (5/4), profile 1 x < -errorMargin) ∧
    (∀ x ∈ Icc (5/4:ℝ) (21/16), errorMargin < profile 2 x) ∧
    (∀ x ∈ Icc (21/16:ℝ) (57/32), errorMargin < profile 1 x) ∧
    (∀ x ∈ Icc (57/32:ℝ) (59/32), profile 2 x < -errorMargin) ∧
    (∀ x ∈ Icc (59/32:ℝ) 2, profile 1 x < -errorMargin) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    have hlo := hx.1
    have hhi := hx.2
    by_cases hh1 : x ≤ (9/8:ℝ)
    · have h := profile_cert (1) (9/8) 1 (Or.inl rfl) (-1)
        (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) cert_1
        (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
      norm_num [errorMargin] at h ⊢
      linarith
    · have hcut1 := lt_of_not_ge hh1
      have h := profile_cert (9/8) (5/4) 1 (Or.inl rfl) (-1)
        (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) cert_2
        (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
      norm_num [errorMargin] at h ⊢
      linarith
  · intro x hx
    have hlo := hx.1
    have hhi := hx.2
    have h := profile_cert (5/4) (21/16) 2 (Or.inr rfl) (1)
      (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) cert_3
      (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
    norm_num [errorMargin] at h ⊢
    linarith
  · intro x hx
    have hlo := hx.1
    have hhi := hx.2
    by_cases hh4 : x ≤ (183/128:ℝ)
    · have h := profile_cert (21/16) (183/128) 1 (Or.inl rfl) (1)
        (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) cert_4
        (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
      norm_num [errorMargin] at h ⊢
      linarith
    · have hcut4 := lt_of_not_ge hh4
      by_cases hh5 : x ≤ (99/64:ℝ)
      · have h := profile_cert (183/128) (99/64) 1 (Or.inl rfl) (1)
          (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) cert_5
          (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
        norm_num [errorMargin] at h ⊢
        linarith
      · have hcut5 := lt_of_not_ge hh5
        by_cases hh6 : x ≤ (213/128:ℝ)
        · have h := profile_cert (99/64) (213/128) 1 (Or.inl rfl) (1)
            (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) cert_6
            (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
          norm_num [errorMargin] at h ⊢
          linarith
        · have hcut6 := lt_of_not_ge hh6
          have h := profile_cert (213/128) (57/32) 1 (Or.inl rfl) (1)
            (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) cert_7
            (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
          norm_num [errorMargin] at h ⊢
          linarith
  · intro x hx
    have hlo := hx.1
    have hhi := hx.2
    have h := profile_cert (57/32) (59/32) 2 (Or.inr rfl) (-1)
      (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) cert_8
      (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
    norm_num [errorMargin] at h ⊢
    linarith
  · intro x hx
    have hlo := hx.1
    have hhi := hx.2
    by_cases hh9 : x ≤ (123/64:ℝ)
    · have h := profile_cert (59/32) (123/64) 1 (Or.inl rfl) (-1)
        (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) cert_9
        (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
      norm_num [errorMargin] at h ⊢
      linarith
    · have hcut9 := lt_of_not_ge hh9
      have h := profile_cert (123/64) (2) 1 (Or.inl rfl) (-1)
        (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) cert_10
        (show x ∈ Icc _ _ by constructor <;> push_cast <;> linarith)
      norm_num [errorMargin] at h ⊢
      linarith

private noncomputable def realP (n : ℕ) : ℝ := p n

private noncomputable def diff (n : ℕ) : ℝ := realP (n+1) - realP n

private lemma diff_ne_zero (n : ℕ) : diff n ≠ 0 := by
  intro h
  apply p_neighbors_distinct n
  have e := (sub_eq_zero.mp h).symm
  unfold realP at e
  exact_mod_cast e

private lemma local_iff (n : ℕ) : IsLoc n ↔ 1 ≤ n ∧ 0 < diff (n-1) ∧ diff n < 0 := by
  by_cases hn : 1 ≤ n
  · simp only [IsLoc, hn, true_and, diff, Nat.sub_add_cancel hn, sub_pos, sub_neg, realP,
      Rat.cast_lt]
  · simp [IsLoc, hn]

private lemma half_pow_tendsto : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma diff_limit (d : ℕ) (hd : d = 1 ∨ d = 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → (n:ℝ)*(1/2:ℝ)^m ∈ Icc 1 2 →
      |((2:ℝ)^m)^d * Δ d realP n - profile d ((n:ℝ)*(1/2:ℝ)^m)| < ε := by
  have h := (Metric.tendstoUniformlyOn_iff.mp (scaled_uniform d hd)) ε he
  have tt : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝[Icc 0 (1/2)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨half_pow_tendsto, (eventually_ge_atTop 1).mono half_pow_mem⟩
  filter_upwards [tt.eventually h, eventually_ge_atTop (1:ℕ)] with m hm h'm n hn hx
  change |((2:ℝ)^m)^d * Δ d (fun n => (p n:ℝ)) n - profile d ((n:ℝ)*(1/2:ℝ)^m)| < ε
  rw [scaled_series d m n hd h'm hn hx]
  simpa [Real.dist_eq, abs_sub_comm] using hm ((n:ℝ)*(1/2:ℝ)^m) hx

private lemma normalize_block (m n : ℕ) (hm : 5 ≤ m) :
    (n:ℝ)*(1/2:ℝ)^m = (n:ℝ) / (32 * (2:ℕ)^(m-5) : ℕ) := by
  have eq : (2:ℕ)^m = 32 * 2^(m-5) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    norm_num
    ring
  rw [show (1/2:ℝ)^m = ((2:ℝ)^m)⁻¹ by simp [inv_pow], ← div_eq_mul_inv]
  exact congrArg (fun a : ℝ => (n:ℝ) / a) (by exact_mod_cast eq)

private lemma eventual_block_signs :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, N = 2^(m-5) →
      (∀ n ∈ Icc (32*N) (40*N), diff n < 0) ∧
      (∀ n ∈ Icc (40*N) (42*N), 0 < diff (n+1) - diff n) ∧
      (∀ n ∈ Icc (42*N) (57*N), 0 < diff n) ∧
      (∀ n ∈ Icc (57*N) (59*N), diff (n+1) - diff n < 0) ∧
      (∀ n ∈ Icc (59*N) (64*N), diff n < 0) := by
  filter_upwards [diff_limit 1 (Or.inl rfl) errorMargin_pos,
    diff_limit 2 (Or.inr rfl) errorMargin_pos, eventually_ge_atTop (5:ℕ)] with m e₁ e₂ hm N hN
  have hN₀ : 0 < N := by rw [hN]; positivity
  have hx {l u n : ℕ} (hn : n ∈ Icc (l*N) (u*N)) :
      (n:ℝ)*(1/2:ℝ)^m ∈ Icc ((l:ℝ)/32) ((u:ℝ)/32) := by
    rw [normalize_block m n hm, ← hN]
    push_cast
    have hN' : (0:ℝ) < N := by exact_mod_cast hN₀
    have h₁ : (l:ℝ)*N ≤ n := by exact_mod_cast hn.1
    have h₂ : (n:ℝ) ≤ (u:ℝ)*N := by exact_mod_cast hn.2
    have hden : 0 < (32:ℝ)*(N:ℝ) := by positivity
    refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
    · rwa [show (l:ℝ)/32*(32*N) = l*N by ring]
    · rwa [show (u:ℝ)/32*(32*N) = u*N by ring]
  have est₁ {n : ℕ} (hn : 2 ≤ n) (hx : (n:ℝ)*(1/2:ℝ)^m ∈ Icc 1 2) :=
    abs_lt.mp (e₁ n hn hx)
  have est₂ {n : ℕ} (hn : 2 ≤ n) (hx : (n:ℝ)*(1/2:ℝ)^m ∈ Icc 1 2) :=
    abs_lt.mp (e₂ n hn hx)
  have hp : 0 < (2:ℝ)^m := by positivity
  have hp' : 0 < ((2:ℝ)^m)^2 := by positivity
  rcases profile_signs with ⟨s₁,s₂,s₃,s₄,s₅⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n hn
    have h := hx hn
    have hl := s₁ _ (by norm_num at h ⊢; exact h)
    have hg := (est₁ (n:=n) (by have := hn.1; omega) ⟨by linarith [h.1], by linarith [h.2]⟩).2
    simp only [pow_one, show Δ 1 realP n = diff n by rfl] at hg
    apply (smul_neg_iff_of_pos_left hp).mp
    rw [smul_eq_mul]
    linarith
  · intro n hn
    have h := hx hn
    have hl := s₂ _ (by norm_num at h ⊢; exact h)
    have hg := (est₂ (n:=n) (by have := hn.1; omega) ⟨by linarith [h.1], by linarith [h.2]⟩).1
    rw [show Δ 2 realP n = diff (n+1)-diff n by rfl] at hg
    apply (mul_pos_iff_of_pos_left hp').mp
    linarith
  · intro n hn
    have h := hx hn
    have hl := s₃ _ (by norm_num at h ⊢; exact h)
    have hg := (est₁ (n:=n) (by have := hn.1; omega) ⟨by linarith [h.1], by linarith [h.2]⟩).1
    simp only [pow_one, show Δ 1 realP n = diff n by rfl] at hg
    apply (mul_pos_iff_of_pos_left hp).mp
    linarith
  · intro n hn
    have h := hx hn
    have hl := s₄ _ (by norm_num at h ⊢; exact h)
    have hg := (est₂ (n:=n) (by have := hn.1; omega) ⟨by linarith [h.1], by linarith [h.2]⟩).2
    rw [show Δ 2 realP n = diff (n+1)-diff n by rfl] at hg
    apply (smul_neg_iff_of_pos_left hp').mp
    rw [smul_eq_mul]
    linarith
  · intro n hn
    have h := hx hn
    have hl := s₅ _ (by norm_num at h ⊢; exact h)
    have hg := (est₁ (n:=n) (by have := hn.1; omega) ⟨by linarith [h.1], by linarith [h.2]⟩).2
    simp only [pow_one, show Δ 1 realP n = diff n by rfl] at hg
    apply (smul_neg_iff_of_pos_left hp).mp
    rw [smul_eq_mul]
    linarith

/-- A positive-to-negative sign change of the first difference occurs once in the block. -/
private lemma block_maximum (N : ℕ) (hN : 0 < N)
    (s₁ : ∀ n ∈ Icc (32*N) (40*N), diff n < 0)
    (s₂ : ∀ n ∈ Icc (40*N) (42*N), 0 < diff (n+1) - diff n)
    (s₃ : ∀ n ∈ Icc (42*N) (57*N), 0 < diff n)
    (s₄ : ∀ n ∈ Icc (57*N) (59*N), diff (n+1) - diff n < 0)
    (s₅ : ∀ n ∈ Icc (59*N) (64*N), diff n < 0) :
    ∃ b, 57*N < b ∧ b ≤ 59*N ∧ IsLoc b ∧
      ∀ n ∈ Ioc (32*N) (64*N), IsLoc n → n = b := by
  classical
  have ex : ∃ n : ℕ, 57*N ≤ n ∧ diff n < 0 :=
    ⟨59*N, by omega, s₅ _ ⟨le_rfl, by omega⟩⟩
  let b := Nat.find ex
  have spec : 57*N ≤ b ∧ diff b < 0 := Nat.find_spec ex
  have lo : 57*N < b := by
    rcases spec.1.eq_or_lt with h | h
    · have hh := s₃ b ⟨by omega, h.ge⟩
      linarith [spec.2]
    · exact h
  have hi : b ≤ 59*N := Nat.find_min' ex ⟨by omega, s₅ _ ⟨le_rfl, by omega⟩⟩
  have bp : 0 < diff (b-1) := by
    by_contra! h
    exact Nat.find_min ex (show b-1 < b by omega)
      ⟨by omega, lt_of_le_of_ne h (diff_ne_zero _)⟩
  have hit : IsLoc b := (local_iff b).2 ⟨by omega, bp, spec.2⟩
  have anti : StrictAntiOn diff (Icc (57*N) (59*N)) := by
    apply strictAntiOn_of_add_one_lt ordConnected_Icc
    intro n _ hn _
    exact sub_neg.mp (s₄ n hn)
  refine ⟨b,lo,hi,hit,?_⟩
  intro n hn hl
  obtain ⟨_,hp,hn'⟩ := (local_iff n).1 hl
  by_cases h₁ : n ≤ 40*N
  · linarith [s₁ (n-1) ⟨by have := hn.1; omega, by omega⟩]
  by_cases h₂ : n ≤ 42*N
  · have h := s₂ (n-1) ⟨by omega, by omega⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    linarith
  by_cases h₃ : n ≤ 57*N
  · linarith [s₃ n ⟨by omega,h₃⟩]
  by_cases h₄ : n ≤ 59*N
  · have lower : b ≤ n := Nat.find_min' ex ⟨by omega, hn'⟩
    by_contra ne
    have bad := anti.antitoneOn (show b ∈ Icc (57*N) (59*N) from ⟨spec.1,hi⟩)
      (show n-1 ∈ Icc (57*N) (59*N) from ⟨by omega,by omega⟩) (show b ≤ n-1 by omega)
    linarith [spec.2]
  · linarith [s₅ (n-1) ⟨by omega, by have := hn.2; omega⟩]

private lemma profile_root :
    ∃ c ∈ Icc (57/32:ℝ) (59/32), profile 1 c = 0 ∧
      ∀ x y : ℝ, x ∈ Icc (57/32:ℝ) (59/32) → y ∈ Icc (57/32:ℝ) (59/32) → x ≤ y →
        errorMargin * (y-x) ≤ profile 1 x - profile 1 y := by
  have hsub : Icc (57/32:ℝ) (59/32) ⊆ Icc 1 2 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc := (profile_cont 1 (Or.inl rfl)).mono hsub
  rcases profile_signs with ⟨_,_,hp,hd,hn⟩
  have hpos := hp (57/32) ⟨by norm_num, le_rfl⟩
  have hneg := hn (59/32) ⟨le_rfl, by norm_num⟩
  obtain ⟨c,hc',hzero⟩ := intermediate_value_Icc' (by norm_num : (57/32:ℝ) ≤ 59/32) hc
    (show (0:ℝ) ∈ Icc (profile 1 (59/32)) (profile 1 (57/32)) from
      ⟨by linarith [errorMargin_pos], by linarith [errorMargin_pos]⟩)
  refine ⟨c,hc',hzero,?_⟩
  intro x y hx hy hle
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  have hcc : ContinuousOn (profile 1) (Icc x y) := hc.mono (Icc_subset_Icc hx.1 hy.2)
  obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope (profile 1) (profile 2) hlt hcc
    (fun z hz => profile_deriv ⟨by linarith [hx.1,hz.1],by linarith [hy.2,hz.2]⟩)
  have hz' := hd z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  rw [heq, div_lt_iff₀ (sub_pos.mpr hlt)] at hz'
  nlinarith

private lemma eventual_maxima :
    ∀ᶠ m : ℕ in atTop, ∃ b, 57*2^(m-5) < b ∧ b ≤ 59*2^(m-5) ∧ IsLoc b ∧
      ∀ n ∈ Ioc (32*2^(m-5)) (64*2^(m-5)), IsLoc n → n = b := by
  filter_upwards [eventual_block_signs] with m hm
  obtain ⟨a,b,c,d,e⟩ := hm _ rfl
  exact block_maximum _ (by positivity) a b c d e

private lemma normalized_maxima_tendsto (M : ℕ) (hM : 5 ≤ M) (b : ℕ → ℕ)
    (lo : ∀ k, 57*2^((k+M)-5) < b k) (hi : ∀ k, b k ≤ 59*2^((k+M)-5))
    (hit : ∀ k, IsLoc (b k)) :
    ∃ c > (0:ℝ), Tendsto (fun k : ℕ => (b k:ℝ)*(1/2:ℝ)^(k+M)) atTop (𝓝 c) := by
  obtain ⟨c,hc,hzero,hslope⟩ := profile_root
  refine ⟨c,by linarith [hc.1],?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < errorMargin * (ε/2) := mul_pos errorMargin_pos (by positivity)
  have hd := (tendsto_add_atTop_nat M).eventually (diff_limit 1 (Or.inl rfl) he)
  have ht := (half_pow_tendsto.comp (tendsto_add_atTop_nat M)).eventually_lt_const
    (show 0 < ε/2 by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hd.and ht)
  refine ⟨K, fun k hk => ?_⟩
  have ⟨herr, hsmall⟩ := hK k hk
  let t : ℝ := (1/2:ℝ)^(k+M)
  let x : ℝ := (b k:ℝ)*t
  let y : ℝ := ((b k-1:ℕ):ℝ)*t
  have hn : 2 ≤ b k-1 := by
    have := lo k
    have : 0 < (2:ℕ)^((k+M)-5) := by positivity
    omega
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have hyx : y = x-t := by
    dsimp [y,x]
    rw [Nat.cast_sub (by omega : 1 ≤ b k)]
    push_cast
    ring
  have hxy : y ≤ x := by linarith
  have hylo : 57/32 ≤ y := by
    dsimp [y,t]
    rw [normalize_block _ _ (by omega)]
    push_cast
    apply (le_div_iff₀ (by positivity)).mpr
    have hl : 57 * 2^((k+M)-5) ≤ b k-1 := by have := lo k; omega
    have hl' : 57 * (2:ℝ)^((k+M)-5) ≤ ((b k-1:ℕ):ℝ) := by exact_mod_cast hl
    rwa [show (57:ℝ)/32*(32*2^((k+M)-5)) = 57*2^((k+M)-5) by ring]
  have hxhi : x ≤ 59/32 := by
    dsimp [x,t]
    rw [normalize_block _ _ (by omega)]
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : (b k:ℝ) ≤ 59 * (2:ℝ)^((k+M)-5) := by exact_mod_cast hi k
    rwa [show (59:ℝ)/32*(32*2^((k+M)-5)) = 59*2^((k+M)-5) by ring]
  have hy : y ∈ Icc (57/32:ℝ) (59/32) := ⟨hylo,hxy.trans hxhi⟩
  have hx : x ∈ Icc (57/32:ℝ) (59/32) := ⟨hylo.trans hxy,hxhi⟩
  obtain ⟨_,slo,shi⟩ := (local_iff _).mp (hit k)
  have ey := (abs_lt.mp (herr (b k-1) hn
    ⟨by linarith [hy.1],by linarith [hy.2]⟩)).2
  have ex := (abs_lt.mp (herr (b k) (by omega)
    ⟨by linarith [hx.1],by linarith [hx.2]⟩)).1
  simp only [pow_one, show ∀ n, Δ 1 realP n = diff n by intro; rfl] at ey ex
  change (2:ℝ)^(k+M) * diff (b k-1) - profile 1 y < _ at ey
  change -_ < (2:ℝ)^(k+M) * diff (b k) - profile 1 x at ex
  have hy' : -(errorMargin*(ε/2)) < profile 1 y := by
    linarith [mul_pos (show 0 < (2:ℝ)^(k+M) by positivity) slo]
  have hx' : profile 1 x < errorMargin*(ε/2) := by
    linarith [mul_neg_of_pos_of_neg (show 0 < (2:ℝ)^(k+M) by positivity) shi]
  have lhs : c-ε < x := by
    by_cases hxle : x ≤ c
    · have h := hslope x c hx hc hxle
      rw [hzero,sub_zero] at h
      have hh : c-x < ε/2 := (mul_lt_mul_iff_right₀ errorMargin_pos).mp (h.trans_lt hx')
      linarith
    · linarith
  have rhs : x < c+ε := by
    by_cases hcle : c ≤ y
    · have h := hslope c y hc hy hcle
      rw [hzero,zero_sub] at h
      have hh : y-c < ε/2 := (mul_lt_mul_iff_right₀ errorMargin_pos).mp (h.trans_lt (by linarith))
      change t < ε/2 at hsmall
      linarith
    · change t < ε/2 at hsmall
      linarith
  change dist x c < ε
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

private lemma ratio_of_normalized (M : ℕ) (b : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun k : ℕ => (b k:ℝ)*(1/2:ℝ)^(k+M)) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => (b (k+1):ℝ) / b k) atTop (𝓝 2) := by
  have h := ((ht.comp (tendsto_add_atTop_nat 1)).div ht hc.ne').mul
      (tendsto_const_nhds (x := (2:ℝ)))
  rw [div_self hc.ne',one_mul] at h
  refine h.congr fun k => ?_
  change ((b (k+1):ℝ)*(1/2:ℝ)^(k+1+M)) / ((b k:ℝ)*(1/2:ℝ)^(k+M))*2 = _
  rw [show k+1+M = k+M+1 by omega, pow_succ]
  by_cases h : b k = 0
  · simp [h]
  · have h' : (b k:ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

private theorem convergence : type_of% @OMA.S_oeis_a372484.main := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventual_maxima.and (eventually_ge_atTop (5:ℕ)))
  have ex (k : ℕ) := (hM (k+M) (by omega)).1
  choose b lo hi hit unique using ex
  have inc : StrictMono b := strictMono_nat_of_lt_succ fun k => by
    have he : (k+1+M)-5 = (k+M)-5+1 := by have := (hM M le_rfl).2; omega
    have hlo := lo (k+1)
    rw [he,pow_succ] at hlo
    have hhi := hi k
    omega
  have gap (k j : ℕ) (hj : b k < j) (hj' : j < b (k+1)) : ¬ IsLoc j := by
    intro h
    by_cases hj'' : j ≤ 64 * 2^((k+M)-5)
    · have he := unique k j ⟨by have := lo k; omega,hj''⟩ h
      omega
    · have he : (k+1+M)-5 = (k+M)-5+1 := by have := (hM M le_rfl).2; omega
      have he' := unique (k+1) j
        ⟨by rw [he,pow_succ]; omega,by have := hi (k+1); omega⟩ h
      omega
  obtain ⟨c,hc,ht⟩ := normalized_maxima_tendsto M (hM M le_rfl).2 b lo hi hit
  -- adapted from `main` in oeis-a372484.R1.lean
  let d := Nat.count IsLoc (b 0)
  have en := count_progression IsLoc b inc hit gap
  have eq (k : ℕ) : a (k+(d+1))=b k := by
    unfold a
    rw [show k+(d+1)-1=k+d by omega]
    exact en k
  apply (tendsto_add_atTop_iff_nat (d+1)).mp
  apply (ratio_of_normalized M b hc ht).congr
  intro k
  rw [show k+(d+1)+1=(k+1)+(d+1) by omega,eq,eq]

end OMA.A372484Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372484.main := OMA.A372484Proof.convergence
