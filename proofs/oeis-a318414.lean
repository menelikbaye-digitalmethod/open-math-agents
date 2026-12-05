import OMAStatements.S_oeis_a318414
namespace Bounds
open Filter Topology Real Finset
open OMA.S_oeis_a318414

noncomputable def Hsum (M : ℕ) : ℝ := ∑ i ∈ Icc 1 M, (1 : ℝ) / (i : ℝ)

noncomputable def Lsum (M : ℕ) : ℝ := ∑ i ∈ Icc 1 M, log (i : ℝ) / (i : ℝ)

lemma H_eq (n : ℕ) : Hsum n = (harmonic n : ℝ) := by
  simp [Hsum,harmonic_eq_sum_Icc,one_div]

lemma J_error (n : ℕ) : |Lsum n - (Hsum n)^2/2| ≤ 2*Hsum n := by
  induction n with
  | zero => simp [Lsum,Hsum]
  | succ n ih =>
    let k : ℝ := n+1
    have hk : 1 ≤ k := by simp [k]
    have hp : 0<k := by linarith
    have hI : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext i; simp; omega
    have hh : Hsum (n+1) = Hsum n+1/k := by simp [Hsum,hI,k,add_comm]
    have hj : Lsum (n+1) = Lsum n + log k/k := by simp [Lsum,hI,k,add_comm]
    have hlo : log k ≤ Hsum n := by simpa [H_eq,k] using log_add_one_le_harmonic n
    have hhi : Hsum n ≤ 1+log k := by
      rw [H_eq]
      refine (harmonic_le_one_add_log n).trans ?_
      by_cases hn : n=0
      · simp [hn,k]
      · gcongr; dsimp [k]; linarith
    have hfrac : 1/k ≤ 1 := (div_le_one hp).2 hk
    have hpos : 0 ≤ 1/k := by positivity
    rw [hh,hj,abs_le]
    rw [abs_le] at ih
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hlo hpos,mul_le_mul_of_nonneg_right hhi hpos,
      mul_le_mul_of_nonneg_right hfrac hpos,show log k/k = log k*(1/k) by ring]

noncomputable def prefixSum (w : ℕ → ℝ) (x : ℝ) := ∑ i ∈ Icc 1 ⌊x⌋₊, (i:ℝ)*w i

noncomputable def convOne (w : ℕ → ℝ) (m : ℕ) := ∑ d ∈ m.divisors, w (m/d)

-- Summing over divisors first expresses the cumulative weight as an iterated sum.
lemma liftSum (w : ℕ → ℝ) (x : ℝ) : prefixSum (convOne w) x =
    ∑ i ∈ Icc 1 ⌊x⌋₊, (i:ℝ)*prefixSum w (x/i) := by
  unfold prefixSum convOne
  simp_rw [Nat.floor_div_natCast, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1/p.2⟩) (fun p _ => ⟨p.1*p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at h ⊢
    have hd := Nat.pos_of_dvd_of_pos h.2.1 h.1.1
    have he := Nat.le_of_dvd h.1.1 h.2.1
    exact ⟨⟨hd,he.trans h.1.2⟩, (Nat.le_div_iff_mul_le hd).2 (by simpa using he), Nat.div_le_div_right h.1.2⟩
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at h ⊢
    have hp := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨hp, by simpa [mul_comm] using (Nat.le_div_iff_mul_le h.1.1).1 h.2.2⟩, dvd_mul_right .., hp.ne'⟩
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma,Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Icc] at h
    simp [Nat.mul_div_cancel_left _ h.1.1]
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma,Nat.mem_divisors] at h
    change (m:ℝ)*w (m/d) = d*((m/d:ℕ)*w (m/d))
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' h.2.1]

noncomputable def B (x : ℝ) := prefixSum (fun i => (tau3 i:ℝ)) x

noncomputable def B2 (x : ℝ) := prefixSum (convOne (fun _ => 1)) x

lemma B_rec (x : ℝ) : B x = ∑ i ∈ Icc 1 ⌊x⌋₊, (i:ℝ)*B2 (x/i) := by
  rw [B,show (fun i => (tau3 i:ℝ)) = convOne (convOne (fun _ => 1)) by
    funext i; simp [tau3,convOne], liftSum]; rfl

lemma firstMoment (x : ℝ) (hx : 1 ≤ x) :
    |prefixSum (fun _ => 1) x - x^2/2| ≤ x := by
  let n := ⌊x⌋₊
  have hn : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn' : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have he : 2*prefixSum (fun _ => 1) x = (n:ℝ)*((n:ℝ)+1) := by
    unfold prefixSum
    simp only [mul_one]
    change 2*(∑ i ∈ Icc 1 n, (i:ℝ)) = _
    suffices ∀ k : ℕ, 2*(∑ i ∈ Icc 1 k, (i:ℝ)) = (k:ℝ)*(k+1) from this n
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by ext i; simp; omega, sum_insert (by simp)]
      push_cast
      linarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-n), mul_self_le_mul_self (show 0 ≤ (n:ℝ) by positivity) hn,
    mul_self_le_mul_self (by linarith : 0≤x) hn'.le]

lemma harmonicBounds {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ Hsum ⌊x⌋₊ ∧ Hsum ⌊x⌋₊ ≤ log x+1 ∧
    log x^2/2-2*(log x+1) ≤ Lsum ⌊x⌋₊ ∧ Lsum ⌊x⌋₊ ≤ log x^2/2+4*(log x+1) := by
  have hl : log x ≤ Hsum ⌊x⌋₊ := by rw [H_eq]; exact log_le_harmonic_floor _ (by linarith)
  have hu : Hsum ⌊x⌋₊ ≤ log x+1 := by rw [H_eq,add_comm]; exact harmonic_floor_le_one_add_log _ hx
  have hp := log_nonneg hx
  have hh := abs_le.mp (J_error ⌊x⌋₊)
  exact ⟨hl,hu,by nlinarith [pow_le_pow_left₀ hp hl 2],by nlinarith [pow_le_pow_left₀ (hp.trans hl) hu 2]⟩

lemma xdiv {x : ℝ} {i : ℕ} (hx : 1 ≤ x) (hi : i ∈ Icc 1 ⌊x⌋₊) : 0 < (i:ℝ) ∧ 1 ≤ x/i := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have h : 0 < (i:ℝ) := by positivity
  exact ⟨h,(le_div_iff₀ h).2 (by simpa using (Nat.le_floor_iff (by linarith : 0≤x)).1 h2)⟩

lemma secondMoment {x : ℝ} (hx : 1 ≤ x) :
    |B2 x - x^2/2*log x| ≤ 2*x^2 := by
  have hH := harmonicBounds hx
  have he : |B2 x - x^2/2*Hsum ⌊x⌋₊| ≤ x^2 := by
    rw [B2,liftSum,Hsum,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _i ∈ Icc 1 ⌊x⌋₊, x := by
                apply sum_le_sum
                intro i hi
                obtain ⟨hip,hi1⟩ := xdiv hx hi
                have h := firstMoment (x/i) hi1
                calc _ = (i:ℝ)*|prefixSum (fun _ => 1) (x/i) - (x/i)^2/2| := by
                            conv_rhs => rw [← abs_of_pos hip, ← abs_mul]
                            simp only [abs_of_pos hip]
                            congr 1; field_simp
                     _ ≤ (i:ℝ)*(x/i) := mul_le_mul_of_nonneg_left h hip.le
                     _ = _ := by field_simp
         _ ≤ _ := by simp; nlinarith [mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0≤x)) (by linarith : 0≤x)]
  rw [abs_le] at he ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hH.1 (sq_nonneg x),
    mul_le_mul_of_nonneg_left hH.2.1 (sq_nonneg x)]

-- After two divisor sums the leading term is one quarter of the squared logarithm times x squared.
lemma thirdMoment {x : ℝ} (hx : 1 ≤ x) :
    |B x - x^2*log x^2/4| ≤ 10*x^2*(1+log x) := by
  let L := log x
  let H := Hsum ⌊x⌋₊
  let J := Lsum ⌊x⌋₊
  have he : |B x - x^2/2*(L*H-J)| ≤ 2*x^2*H := by
    dsimp [H,J,L,Hsum,Lsum]
    rw [B_rec,mul_sum,← sum_sub_distrib,mul_sum,← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i hi
    obtain ⟨hip,hi1⟩ := xdiv hx hi
    have h := secondMoment hi1
    calc _ = (i:ℝ)*|B2 (x/i)-(x/i)^2/2*log (x/i)| := by
                conv_rhs => rw [← abs_of_pos hip, ← abs_mul]
                simp only [abs_of_pos hip]
                congr 1
                rw [log_div (by linarith) (by positivity)]
                field_simp
         _ ≤ (i:ℝ)*(2*(x/i)^2) := mul_le_mul_of_nonneg_left h hip.le
         _ = _ := by field_simp
  obtain ⟨h1,h2,h3,h4⟩ := harmonicBounds hx
  have hL := log_nonneg hx
  change L ≤ H at h1
  change H ≤ L+1 at h2
  change L^2/2-2*(L+1) ≤ J at h3
  change J ≤ L^2/2+4*(L+1) at h4
  change |B x - x^2*L^2/4| ≤ 10*x^2*(1+L)
  have h5 := mul_le_mul_of_nonneg_left h1 hL
  have h6 := mul_le_mul_of_nonneg_left h2 hL
  rw [abs_le] at he ⊢
  constructor <;> nlinarith only [he.1,he.2,mul_le_mul_of_nonneg_left h2 (sq_nonneg x),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg x),mul_le_mul_of_nonneg_left h4 (sq_nonneg x),
    mul_le_mul_of_nonneg_left h5 (sq_nonneg x),mul_le_mul_of_nonneg_left h6 (sq_nonneg x),
    mul_nonneg (sq_nonneg x) hL, sq_nonneg x]

lemma summable_inv_cube : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
  simp only [one_div]
  exact summable_nat_pow_inv.mpr (by norm_num)

lemma hasSum_inv_cube_zeta3 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) zeta3 := by
  have h1 : (1 : ℝ) < ((3 : ℂ)).re := by norm_num
  have hzeta : riemannZeta (3 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (3 : ℂ) :=
    zeta_eq_tsum_one_div_nat_cpow h1
  have hterm : (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (3 : ℂ)) =
      (fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)) := by
    funext n
    have hpow : (n : ℂ) ^ (3 : ℂ) = ((n : ℝ) ^ 3 : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      rfl
    rw [hpow]
    push_cast
    rfl
  have hsumC : HasSum (fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)) (riemannZeta 3) := by
    have h0 : HasSum (fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ))
        ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum summable_inv_cube.hasSum
    have hts : riemannZeta (3 : ℂ) = ∑' n : ℕ, (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
      rw [hzeta, hterm]
    rw [hts, h0.tsum_eq]
    exact h0
  have hre : HasSum (fun n : ℕ => (Complex.reCLM (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)))
      (Complex.reCLM (riemannZeta 3)) := Complex.reCLM.hasSum hsumC
  have heq : (fun n : ℕ => (Complex.reCLM (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ))) =
      (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
    funext n
    exact Complex.ofReal_re _
  rw [heq] at hre
  exact hre
open MeasureTheory

noncomputable def K (x : ℝ) := exp (-x)/(1+exp (-x))

lemma kernel_pos (x : ℝ) : 0 < K x := by unfold K; positivity

lemma kernel_le (x : ℝ) : K x ≤ exp (-x) :=
  div_le_self (exp_pos _).le (by linarith [exp_pos (-x)])

lemma kernel_int (b : ℝ) : ∫ x in Set.Ioi b, K x = log (1+exp (-b)) := by
  let f : ℝ → ℝ := fun u => -log (1+exp (-u))
  have hd (x : ℝ) : HasDerivAt f (K x) x := by
    have h := (((hasDerivAt_id x).neg.exp.const_add 1).log (by positivity)).neg
    apply h.congr_deriv
    dsimp [K]; ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add 1).log (by norm_num)
    simpa [f,Function.comp_def] using h.neg
  simpa [f] using integral_Ioi_of_hasDerivAt_of_nonneg' (a:=b) (fun x _ => hd x)
    (fun x _ => (kernel_pos x).le) hlim

lemma gammaInt (p : ℕ) {b : ℝ} (hb : 0<b) :
    IntegrableOn (fun x : ℝ => x^p * exp (-(b*x))) (Set.Ioi 0) := by
  simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(p:ℝ)) (p:=1)
    (by linarith [Nat.cast_nonneg (α:=ℝ) p]) (by norm_num) hb

lemma gammaTwo {b : ℝ} (hb : 0<b) :
    ∫ x in Set.Ioi (0:ℝ), x^2 * exp (-(b*x)) = 2/b^3 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a:=3) (by norm_num) hb
  norm_num [show (3:ℝ)=((3:ℕ):ℝ) by norm_num, Gamma_nat_eq_factorial] at h
  simpa [div_eq_inv_mul] using h

noncomputable def term (n : ℕ) (x : ℝ) := x^2*exp (-(((n:ℝ)+1)*x))

lemma term_sum (b : ℝ) (hb : 0<b) (x : ℝ) (hx : 0<x) :
    ∑' n : ℕ, x^2*exp (-(b*((n:ℝ)+1)*x)) =
    x^2*(exp (-(b*x))/(1-exp (-(b*x)))) := by
  let q := exp (-(b*x))
  have hq : q < 1 := exp_lt_one_iff.2 (by nlinarith)
  have he (i : ℕ) : exp (-(b*((i:ℝ)+1)*x)) = q*q^i := by
    dsimp [q]; rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  simp_rw [he]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le hq]
  ring

lemma kernel_moment :
    ∫ x in Set.Ioi (0:ℝ), x^2*K x = (3/2:ℝ)*zeta3 := by
  let f := fun (n : ℕ) (x : ℝ) => term n x - 2*(x^2*exp (-(2*((n:ℝ)+1)*x)))
  have hp (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have hi (n : ℕ) : IntegrableOn (f n) (Set.Ioi 0) :=
    (gammaInt 2 (hp n)).sub ((gammaInt 2 (mul_pos two_pos (hp n))).const_mul 2)
  have hz : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^3) zeta3 := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_inv_cube_zeta3
    simpa using this
  have hsum (n : ℕ) : ∫ x in Set.Ioi (0:ℝ), f n x = (3/2) * (1/((n:ℝ)+1)^3) := by
    unfold f term
    rw [integral_sub (gammaInt 2 (hp n)) ((gammaInt 2 (mul_pos two_pos (hp n))).const_mul 2),
      integral_const_mul, gammaTwo (hp n), gammaTwo (mul_pos two_pos (hp n))]
    field_simp
    ring
  have hnorm : Summable (fun n : ℕ => ∫ x in Set.Ioi (0:ℝ), ‖f n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) (hz.summable.mul_left 6)
    calc _ ≤ ∫ x in Set.Ioi (0:ℝ), 3*term n x := by
               apply integral_mono_ae (hi n).norm ((gammaInt 2 (hp n)).const_mul 3)
               filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
               have hx' : 0<x := hx
               have h := exp_le_exp.mpr (show -(2*((n:ℝ)+1)*x) ≤ -(((n:ℝ)+1)*x) by nlinarith [hp n])
               dsimp [f,term]; rw [abs_le]
               constructor <;> nlinarith [exp_pos (-(2*((n:ℝ)+1)*x)),mul_le_mul_of_nonneg_left h (sq_nonneg x), show 0≤x^2*exp (-(((n:ℝ)+1)*x)) by positivity]
         _ = _ := by rw [integral_const_mul]; unfold term; rw [gammaTwo (hp n)]; ring
  rw [← (hz.mul_left (3/2)).tsum_eq, ← tsum_congr hsum, integral_tsum_of_summable_integral_norm hi hnorm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := hx
  have H (b : ℝ) (hb : 0<b) : Summable (fun n : ℕ => x^2*exp (-(b*((n:ℝ)+1)*x))) := by
    have z := summable_geometric_of_lt_one (exp_pos (-(b*x))).le (exp_lt_one_iff.2 (by nlinarith : -(b*x)<0))
    apply ((z.mul_left (exp (-(b*x)))).mul_left (x^2)).congr
    intro i; rw [← exp_nat_mul, ← exp_add]; congr 2; ring
  dsimp [f,term]
  have hA : Summable (fun n : ℕ => x^2*exp (-(((n:ℝ)+1)*x))) := by simpa using H 1 one_pos
  rw [hA.tsum_sub ((H 2 two_pos).mul_left 2)]
  conv_rhs => rhs; rw [tsum_mul_left,term_sum 2 two_pos x hx]
  have h1 := term_sum 1 one_pos x hx
  simp only [one_mul] at h1
  rw [h1, show exp (-(2*x)) = exp (-x)^2 by rw [← exp_nat_mul]; congr 1; push_cast; ring]
  have hq := exp_lt_one_iff.2 (neg_lt_zero.mpr (show 0<x from hx))
  have hq' : exp (-x)^2 < 1 := pow_lt_one₀ (exp_pos _).le hq (by decide)
  unfold K
  field_simp [sub_ne_zero.mpr hq.ne',sub_ne_zero.mpr hq'.ne']; ring

lemma one_le_zeta3 : (1 : ℝ) ≤ zeta3 := by
  have h := summable_inv_cube.le_tsum (i := 1) (fun n _ => by positivity)
  rw [hasSum_inv_cube_zeta3.tsum_eq] at h
  simpa using h

lemma zeta3_pos : 0 < zeta3 := lt_of_lt_of_le zero_lt_one one_le_zeta3

lemma tau3_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ tau3 m := by
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
  have h2 : 1 ∈ (m / 1).divisors := by
    rw [Nat.div_one]
    exact h1
  have hcard : 1 ≤ (m / 1).divisors.card := one_le_card.mpr ⟨1, h2⟩
  have hle : (m / 1).divisors.card ≤ ∑ d ∈ m.divisors, (m / d).divisors.card :=
    single_le_sum (f := fun d => (m / d).divisors.card) (fun _ _ => Nat.zero_le _) h1
  exact le_trans hcard hle

noncomputable def Q_poly (K : ℕ) : Polynomial ℕ :=
  ∏ m ∈ Icc 1 K, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)

lemma coeff_mul_one_add_X_pow (P : Polynomial ℕ) (m r : ℕ) :
    (P * (1 + (Polynomial.X : Polynomial ℕ) ^ m)).coeff r =
      P.coeff r + if m ≤ r then P.coeff (r - m) else 0 := by
  rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']

lemma qsucc (m : ℕ) : Q_poly (m+1) = Q_poly m *
    (1 + (Polynomial.X : Polynomial ℕ)^(m+1))^((m+1)*tau3 (m+1)) := by
  unfold Q_poly
  rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by ext k; simp; omega,
    prod_insert (by simp), mul_comm]

lemma keepCoeff (P : Polynomial ℕ) (m e k : ℕ) :
    P.coeff k ≤ (P * (1+Polynomial.X^m)^e).coeff k := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_one_add_X_pow]
    omega

lemma qmono (k : ℕ) : Monotone (fun m => (Q_poly m).coeff k) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [qsucc]
  exact keepCoeff ..

lemma pad {M k n : ℕ} (h : M+k < n) : (Q_poly M).coeff k ≤ a n := by
  obtain ⟨d, hd⟩ : ∃ d, n = k+(d+1) := ⟨n-k-1, by omega⟩
  have hp : 0 < (d+1)*tau3 (d+1) := Nat.mul_pos (by omega) (tau3_pos _ (by omega))
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  calc _ ≤ (Q_poly d).coeff k := qmono k (by omega)
       _ ≤ ((Q_poly d * (1+Polynomial.X^(d+1))^e) * (1+Polynomial.X^(d+1))).coeff n := by
         rw [coeff_mul_one_add_X_pow, if_pos (by omega), show n-(d+1) = k by omega]
         exact (keepCoeff _ _ _ _).trans (Nat.le_add_left ..)
       _ = (Q_poly (d+1)).coeff n := by rw [qsucc, he, pow_succ _ e, mul_assoc]
       _ ≤ _ := qmono n (by omega)

lemma a_pos (n : ℕ) : 1 ≤ a n := by
  cases n with
  | zero => simp [a]
  | succ n => simpa [Q_poly] using pad (M:=0) (k:=0) (n:=n+1) (by omega)

lemma qdeg (n : ℕ) : (Q_poly n).natDegree ≤ n^5 := by
  induction n with
  | zero => simp [Q_poly]
  | succ n ih =>
    have ht : tau3 (n+1) ≤ (n+1)^2 := by
      unfold tau3
      calc _ ≤ ∑ _k ∈ (n+1).divisors, (n+1) := sum_le_sum fun k _ =>
                  (Nat.card_divisors_le_self _).trans (Nat.div_le_self _ _)
           _ = (n+1).divisors.card * (n+1) := by simp
           _ ≤ _ := by rw [sq]; gcongr; exact Nat.card_divisors_le_self _
    rw [qsucc]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hb : (1+(Polynomial.X : Polynomial ℕ)^(n+1)).natDegree ≤ n+1 :=
      Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)
    have hh := Polynomial.natDegree_pow_le (p := 1+(Polynomial.X : Polynomial ℕ)^(n+1)) (n:=(n+1)*tau3 (n+1))
    calc _ ≤ n^5 + ((n+1)*(n+1)^2)*(n+1) := by gcongr; exact hh.trans (by gcongr)
         _ ≤ _ := by ring_nf; omega

lemma eval_prod_poly (s : Finset ℕ) (D : ℕ)
    (hD : (∏ m ∈ s, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)).natDegree < D + 1)
    (t : ℝ) :
    ∑ j ∈ range (D + 1),
        (((∏ m ∈ s, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)).coeff j : ℕ) : ℝ) *
          exp (-(j : ℝ) * t) =
      ∏ m ∈ s, (1 + exp (-(m : ℝ) * t)) ^ (m * tau3 m) := by
  set P : Polynomial ℕ := ∏ m ∈ s, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)
  have hmap_deg : (P.map (Nat.castRingHom ℝ)).natDegree < D + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le hD
  have heval1 : Polynomial.eval (exp (-t)) (P.map (Nat.castRingHom ℝ)) =
      ∑ j ∈ range (D + 1), ((P.coeff j : ℕ) : ℝ) * exp (-(j : ℝ) * t) := by
    rw [Polynomial.eval_eq_sum_range' hmap_deg]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_natCast, ← exp_nat_mul]
    ring_nf
  have heval2 : Polynomial.eval (exp (-t)) (P.map (Nat.castRingHom ℝ)) =
      ∏ m ∈ s, (1 + exp (-(m : ℝ) * t)) ^ (m * tau3 m) := by
    dsimp [P]
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine prod_congr rfl fun m _ => ?_
    rw [Polynomial.map_pow, Polynomial.eval_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, ← exp_nat_mul]
    ring_nf
  rw [← heval1, heval2]

noncomputable def Fpart (m : ℕ) (t : ℝ) := ∑ i ∈ Icc 1 m,
    (i:ℝ)*(tau3 i:ℝ)*log (1+exp (-t*i))

lemma Bpos (x : ℝ) : 0 ≤ B x := by unfold B prefixSum; exact sum_nonneg fun _ _ => by positivity

lemma Bmono : Monotone B := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h)) (fun _ _ _ => by positivity)

lemma Bmeas : Measurable B :=
  (measurable_of_countable (f:=fun n : ℕ => ∑ i ∈ Icc 1 n, (i:ℝ)*(tau3 i:ℝ))).comp Nat.measurable_floor

-- The tail integral of K recovers each logarithm in the finite generating function.
lemma intRep (M : ℕ) {t : ℝ} (ht : 0<t) :
    Fpart M t = ∫ x in Set.Ioi (0:ℝ), B (min (M:ℝ) (x/t))*K x := by
  classical
  let f (i : ℕ) := (Set.Ici (t*i)).indicator (fun x => ((i:ℝ)*tau3 i)*K x)
  have he (x : ℝ) : B (min (M:ℝ) (x/t))*K x = ∑ i ∈ Icc 1 M, f i x := by
    unfold B prefixSum; rw [Nat.floor_mono.map_min,Nat.floor_natCast,sum_mul]
    rw [show Icc 1 (min M ⌊x/t⌋₊) = (Icc 1 M).filter (· ≤ ⌊x/t⌋₊) by ext i; simp; omega, sum_filter]
    apply sum_congr rfl
    intro i hi
    have hip := (mem_Icc.mp hi).1
    have h' : i ≤ ⌊x/t⌋₊ ↔ t*i ≤ x := by
      by_cases hx : 0 ≤ x
      · rw [Nat.le_floor_iff (div_nonneg hx ht.le), le_div_iff₀ ht, mul_comm]
      · rw [Nat.floor_eq_zero.mpr (by apply lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le) zero_lt_one)]
        constructor <;> intro h <;> exfalso
        · omega
        · linarith [show 0 ≤ t*i by positivity]
    simp only [h',f,Set.indicator,Set.mem_Ici]
  simp_rw [he]
  have hki : IntegrableOn K (Set.Ioi 0) := by
    have he : IntegrableOn (fun x : ℝ => exp (-x)) (Set.Ioi 0) volume := by simpa using gammaInt 0 (b:=1) one_pos
    exact he.mono' ((show Measurable K by unfold K; fun_prop).aestronglyMeasurable) (ae_of_all _ fun x => by simpa [norm_eq_abs,abs_of_pos (kernel_pos x)] using kernel_le x)
  rw [integral_finsetSum _ (fun i _ => ((hki.const_mul _).indicator measurableSet_Ici))]
  apply sum_congr rfl
  intro i hi
  have hti : 0 < t*i := mul_pos ht (by exact_mod_cast (mem_Icc.mp hi).1)
  change (i:ℝ)*tau3 i*log (1+exp (-t*i)) = ∫ x in Set.Ioi 0, (Set.Ici (t*i)).indicator (fun x => ((i:ℝ)*tau3 i)*K x) x
  rw [integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ioi.mpr hti), integral_const_mul,
    integral_Ici_eq_integral_Ioi, kernel_int]
  congr 2; ring

lemma B_limit : Tendsto (fun y : ℝ => B y/(y^2*log y^2)) atTop (𝓝 (1/4)) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_log_atTop
  have he := (h.add (h.pow 2)).const_mul 10
  norm_num at he
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually (Iio_mem_nhds hε),eventually_gt_atTop (1:ℝ)] with y hy h1
  have hy0 : 0<y := by linarith
  have hl := log_pos h1
  have hh := thirdMoment h1.le
  rw [dist_eq]
  calc _ = |B y-y^2*log y^2/4|/(y^2*log y^2) := by
         rw [← abs_of_pos (by positivity : 0<y^2*log y^2), ← abs_div]
         simp only [abs_of_pos (by positivity : 0<y^2*log y^2)]; congr 1; field_simp
       _ ≤ _ := div_le_div_of_nonneg_right hh (by positivity)
       _ < ε := by
         calc _ = 10*((log y)⁻¹+(log y^2)⁻¹) := by field_simp ; ring
              _ < _ := hy

lemma B_bound {x t : ℝ} (hx : 0<x) (ht : 0<t) (hL : 1 ≤ log (1/t)) :
    B (x/t)*t^2/log (1/t)^2 ≤ 12*x^2*(2+x)^2 := by
  by_cases h : 1 ≤ x/t
  · have hb := (abs_le.mp (thirdMoment h)).2
    let L := log (1/t)
    let Y := log (x/t)
    have he : Y = log x + L := by dsimp [Y,L]; rw [one_div,log_inv,log_div hx.ne' ht.ne']; ring
    have hL' : 1 ≤ L := hL
    have hY : 0 ≤ Y := log_nonneg h
    have hbig : 1+Y ≤ (2+x)*L := by nlinarith [log_le_sub_one_of_pos hx, mul_le_mul_of_nonneg_left hL' hx.le]
    have hpoly : Y^2/4 + 10*(1+Y) ≤ 12*((2+x)*L)^2 := by
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1+Y) hbig 2, sq_nonneg Y]
    change B (x/t) - (x/t)^2*Y^2/4 ≤ 10*(x/t)^2*(1+Y) at hb
    change B (x/t)*t^2/L^2 ≤ _
    rw [div_le_iff₀ (by positivity)]
    have H : B (x/t) ≤ (x/t)^2*(12*((2+x)*L)^2) := by
      nlinarith [mul_le_mul_of_nonneg_left hpoly (sq_nonneg (x/t))]
    field_simp at H
    nlinarith
  · have hz := Nat.floor_eq_zero.mpr (lt_of_not_ge h)
    simp [B,prefixSum,hz]
    positivity

lemma normalizedF {u : ℕ → ℝ} {M : ℕ → ℕ} (hu : Tendsto u atTop (𝓝[>] 0))
    (hM : Tendsto (fun n => (M n:ℝ)*u n) atTop atTop) :
    Tendsto (fun n => Fpart (M n) (u n)*u n^2/log (1/u n)^2) atTop (𝓝 (3/8*zeta3)) := by
  have hp := (tendsto_nhdsWithin_iff.mp hu).2
  have hinv : Tendsto (fun n => 1/u n) atTop atTop := by simpa [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hu
  have hL : Tendsto (fun n => log (1/u n)) atTop atTop := tendsto_log_atTop.comp hinv
  let g := fun n x => (B (min (M n:ℝ) (x/u n))*u n^2/log (1/u n)^2)*K x
  have hlim (x : ℝ) (hx : 0<x) : Tendsto (fun n => g n x) atTop (𝓝 (x^2*K x/4)) := by
    have htop : Tendsto (fun n => x/u n) atTop atTop := by simpa [div_eq_mul_inv,one_div] using hinv.const_mul_atTop hx
    have hratio : Tendsto (fun n => log (x/u n)/log (1/u n)) atTop (𝓝 1) := by
      have h0 := (tendsto_const_nhds (x:=log x)).div_atTop hL
      apply ((show (0:ℝ)+1=1 by ring) ▸ h0.add_const 1).congr'
      filter_upwards [hp,hL.eventually (eventually_gt_atTop 0)] with n hpos hlog
      change 0 < u n at hpos
      simp only [one_div,log_inv] at hlog ⊢
      rw [log_div hx.ne' hpos.ne']
      field_simp [show log (u n) ≠ 0 by linarith] ; ring
    have hh := (((B_limit.comp htop).mul (hratio.pow 2)).const_mul (x^2*K x))
    rw [show x^2*K x*(1/4*(1:ℝ)^2) = x^2*K x/4 by ring] at hh
    apply hh.congr'
    filter_upwards [hp,hM.eventually (eventually_ge_atTop x),htop.eventually (eventually_gt_atTop 1),
      hL.eventually (eventually_gt_atTop 0)] with n hn hcut hy hlog
    change 0 < u n at hn
    dsimp [g]
    rw [min_eq_right ((div_le_iff₀ hn).2 hcut)]
    field_simp [hx.ne', (log_pos hy).ne', hn.ne', ne_of_gt hlog]

  have hmeas (n : ℕ) : Measurable (g n) := by
    have h : Measurable (fun x : ℝ => B (min (M n:ℝ) (x/u n))) := Bmeas.comp (by fun_prop)
    exact ((h.mul_const _).div_const _).mul (by unfold K; fun_prop)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Set.Ioi 0))
    (F:=g) (f:=fun x => x^2*K x/4) (fun x : ℝ => 12*x^2*(2+x)^2*exp (-x))
    (.of_forall fun n => (hmeas n).aestronglyMeasurable) (by
      filter_upwards [hp,hL.eventually (eventually_ge_atTop 1)] with n hn hlog
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_eq_abs, abs_of_nonneg (by dsimp [g]; have := Bpos (min (M n:ℝ) (x/u n)); have := kernel_pos x; positivity)]
      exact mul_le_mul ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Bmono (min_le_right _ _)) (sq_nonneg _)) (sq_nonneg _)).trans (B_bound hx hn hlog))
        (kernel_le x) (kernel_pos x).le (by positivity)) (by
      have H (p : ℕ) : IntegrableOn (fun x : ℝ => x^p*exp (-x)) (Set.Ioi 0) := by simpa using gammaInt p one_pos
      have HI := (((H 2).const_mul 48).add ((H 3).const_mul 48)).add ((H 4).const_mul 12)
      apply HI.congr
      exact ae_of_all _ fun x => by dsimp; ring) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hlim x hx)
  rw [integral_div,kernel_moment] at hd
  convert hd.congr' ?_ using 1
  · ring
  · filter_upwards [hp] with n hn
    rw [intRep (M n) hn, ← integral_mul_const, ← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [g]; ring

noncomputable def target (n : ℕ) : ℝ :=
  (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) *
    (log (n : ℝ)) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)

noncomputable def t_opt (n : ℕ) : ℝ :=
  (zeta3 / 12) ^ ((1 : ℝ) / 3) * (log (n : ℝ)) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)

lemma target_pos (n : ℕ) (hn : 2 ≤ n) : 0 < target n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  unfold target
  positivity

lemma t_opt_pos (n : ℕ) (hn : 2 ≤ n) : 0 < t_opt n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  unfold t_opt
  positivity

lemma rpow_12_third :
    (12 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ (2 : ℝ) * (3 : ℝ) by norm_num,
    mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num)]
  norm_num

lemma n_mul_t_opt (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * t_opt n = (2 / 3 : ℝ) * target n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hz := zeta3_pos
  unfold t_opt target
  rw [div_rpow hz.le (by norm_num : (0 : ℝ) ≤ 12), rpow_12_third]
  have hn_pow : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [div_eq_iff (rpow_pos_of_pos hn0 _).ne', ← rpow_add hn0]
    norm_num
  have h2_pow : (2 : ℝ) ^ ((5 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, rpow_add (by norm_num : (0 : ℝ) < 2),
      rpow_one]
  have h3_pow : (3 : ℝ) = (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  calc (n : ℝ) * (zeta3 ^ ((1 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) *
          (log (n : ℝ)) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3))
      = zeta3 ^ ((1 : ℝ) / 3) * (log (n : ℝ)) ^ ((2 : ℝ) / 3) *
          ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) := by ring
    _ = zeta3 ^ ((1 : ℝ) / 3) * (log (n : ℝ)) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
          ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hn_pow]
    _ = 2 / 3 * ((3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) *
          (log (n : ℝ)) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)) := by
        rw [h2_pow]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
        have h3p : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
        field_simp [h2p.ne', h3p.ne']
        rw [mul_assoc (log (n : ℝ) ^ ((2 : ℝ) / 3)), ← h3_pow, mul_comm]

lemma t_opt_cube (n : ℕ) (hn : 2 ≤ n) :
    (t_opt n) ^ 3 = (zeta3 / 12) * (log (n : ℝ)) ^ 2 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  unfold t_opt
  rw [div_pow, mul_pow, ← rpow_natCast ((zeta3 / 12) ^ _), ← rpow_mul (by positivity),
    ← rpow_natCast ((log _) ^ _), ← rpow_mul hlog0.le,
    ← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hn0.le]
  norm_num

lemma mu_term_t_opt (n : ℕ) (hn : 2 ≤ n) :
    (3 / 4 : ℝ) * zeta3 * ((1 / 3 : ℝ) * log (n : ℝ)) ^ 2 / (t_opt n) ^ 3 = (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  rw [t_opt_cube n hn]
  field_simp [hn0.ne', hlog0.ne', hz.ne']
  ring

lemma F_term_t_opt (n : ℕ) (hn : 2 ≤ n) :
    (3 / 8 : ℝ) * zeta3 * ((1 / 3 : ℝ) * log (n : ℝ)) ^ 2 / (t_opt n) ^ 2 =
      (1 / 3 : ℝ) * target n := by
  have ht0 := t_opt_pos n hn
  have hmu := mu_term_t_opt n hn
  have hnt := n_mul_t_opt n hn
  have h1 : (3 / 8 : ℝ) * zeta3 * ((1 / 3 : ℝ) * log (n : ℝ)) ^ 2 / (t_opt n) ^ 2 =
      (1 / 2 : ℝ) * ((3 / 4 : ℝ) * zeta3 * ((1 / 3 : ℝ) * log (n : ℝ)) ^ 2 / (t_opt n) ^ 3) * t_opt n := by
    field_simp [ht0.ne']; ring
  rw [h1, hmu]
  linarith

lemma tendsto_log_div_rpow (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => log (n : ℝ) / (n : ℝ) ^ r) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_t_opt_zero : Tendsto t_opt atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ => log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
      tendsto_log_div_rpow (1 / 2) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => (log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3))
        atTop (nhds ((0 : ℝ) ^ ((2 : ℝ) / 3))) :=
      (continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)).continuousAt.tendsto.comp h1
    rw [zero_rpow (by norm_num)] at h2
    have h3 := h2.const_mul ((zeta3 / 12) ^ ((1 : ℝ) / 3))
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    unfold t_opt
    rw [div_rpow hlog0 (by positivity), ← rpow_mul hn0.le]
    norm_num
    ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact t_opt_pos n hn

lemma tendsto_log_inv_c_t_opt (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => log (1 / (c * t_opt n)) / log (n : ℝ))
      atTop (nhds (1 / 3 : ℝ)) := by
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => log (log (n : ℝ)) / log (n : ℝ))
      atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h' : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
      simpa [rpow_one] using h
    exact h'.comp hlogn
  have hconst : Tendsto (fun n : ℕ => log (c * (zeta3 / 12) ^ ((1 : ℝ) / 3)) / log (n : ℝ))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogn
  have hlim : Tendsto (fun n : ℕ => (1 / 3 : ℝ) - (2 / 3 : ℝ) * (log (log (n : ℝ)) / log (n : ℝ)) -
      log (c * (zeta3 / 12) ^ ((1 : ℝ) / 3)) / log (n : ℝ)) atTop (nhds (1 / 3 : ℝ)) := by
    have := ((tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (hloglog.const_mul (2 / 3 : ℝ))).sub hconst
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  have hC0 : 0 < c * (zeta3 / 12) ^ ((1 : ℝ) / 3) := by positivity
  have hrew : 1 / (c * t_opt n) =
      (n : ℝ) ^ ((1 : ℝ) / 3) / (c * (zeta3 / 12) ^ ((1 : ℝ) / 3) * (log (n : ℝ)) ^ ((2 : ℝ) / 3)) := by
    unfold t_opt
    field_simp [hc.ne', (rpow_pos_of_pos hn0 _).ne', (rpow_pos_of_pos hlog0 _).ne']
  rw [hrew, log_div (by positivity) (by positivity),
    log_mul hC0.ne' (by positivity),
    log_rpow hn0, log_rpow hlog0]
  field_simp [hlog0.ne']
  ring

lemma target_ge_rpow (n : ℕ) (hn : 3 ≤ n) :
    (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) *
      (n : ℝ) ^ ((2 : ℝ) / 3) ≤ target n := by
  have hlog1 : (1 : ℝ) ≤ log (n : ℝ) := by
    have : exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [exp_one_lt_d9]
    simpa using log_le_log (exp_pos 1) this
  have hlogpow : (1 : ℝ) ≤ (log (n : ℝ)) ^ ((2 : ℝ) / 3) :=
    one_le_rpow hlog1 (by norm_num)
  unfold target
  have hpos : 0 ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ ((5 : ℝ) / 3) := by have := zeta3_pos; positivity
  have := mul_le_mul_of_nonneg_left hlogpow hpos
  linarith [show (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ ((5 : ℝ) / 3) * (log (n : ℝ)) ^ ((2 : ℝ) / 3) =
      (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (log (n : ℝ)) ^ ((2 : ℝ) / 3) *
      (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) by ring,
    show (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ ((5 : ℝ) / 3) * 1 =
      (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) *
      (n : ℝ) ^ ((2 : ℝ) / 3) by ring]

noncomputable def mass (m k : ℕ) (t : ℝ) := ((Q_poly m).coeff k : ℝ)*exp (-(k:ℝ)*t)

lemma mass_eval (m : ℕ) (t : ℝ) :
    ∑ k ∈ range (m^5+1), mass m k t = exp (Fpart m t) := by
  rw [show (∑ k ∈ range (m^5+1), mass m k t) =
    ∏ i ∈ Icc 1 m, (1+exp (-(i:ℝ)*t))^(i*tau3 i) from
    eval_prod_poly _ _ (Nat.lt_succ_of_le (qdeg m)) t, Fpart, exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [show (i:ℝ)*(tau3 i:ℝ)*log (1+exp (-t*i)) =
    ((i*tau3 i : ℕ):ℝ)*log (1+exp (-(i:ℝ)*t)) by push_cast; ring_nf,
    exp_nat_mul, exp_log (by positivity)]

lemma peak_ex (m : ℕ) (t : ℝ) : ∃ k ∈ range (m^5+1),
    ∀ j ∈ range (m^5+1), mass m j t ≤ mass m k t :=
  exists_max_image _ _ (by simp)

noncomputable def peak (m : ℕ) (t : ℝ) := (peak_ex m t).choose

noncomputable def height (m : ℕ) (t : ℝ) := log (mass m (peak m t) t)

lemma peak_bounds (m : ℕ) (t : ℝ) :
    0 < mass m (peak m t) t ∧
    Fpart m t - log ((m:ℝ)^5+1) ≤ height m t ∧ height m t ≤ Fpart m t := by
  obtain ⟨hk,hm⟩ := (peak_ex m t).choose_spec
  change peak m t ∈ _ at hk
  change ∀ j ∈ _, _ ≤ mass m (peak m t) t at hm
  have hL := single_le_sum (f:=fun k => mass m k t) (fun k _ => by unfold mass; positivity) hk
  have hU := sum_le_sum hm
  rw [mass_eval] at hL hU
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hU
  have hp : 0 < mass m (peak m t) t := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (m:ℝ)^5+1) hn
    linarith [exp_pos (Fpart m t)]
  refine ⟨hp, ?_, ?_⟩
  · have h := log_le_log (exp_pos _) hU
    rw [log_exp, log_mul (by positivity) hp.ne'] at h
    unfold height
    linarith
  · simpa [height] using log_le_log hp hL

-- A maximizing coefficient gives a supporting line at each temperature.
lemma peak_line (m : ℕ) (t u : ℝ) :
    ((peak m t : ℝ)*(t-u)) ≤ height m u-height m t := by
  have hk := (peak_ex m t).choose_spec.1
  have hm := (peak_ex m u).choose_spec.2 _ hk
  change mass m (peak m t) u ≤ mass m (peak m u) u at hm
  have ht := (peak_bounds m t).1
  have he : mass m (peak m t) u = mass m (peak m t) t * exp ((peak m t:ℝ)*(t-u)) := by
    unfold mass
    rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [he] at hm
  have h := log_le_log (mul_pos ht (exp_pos _)) hm
  rw [log_mul ht.ne' (exp_pos _).ne', log_exp] at h
  unfold height
  linarith

lemma tendsto_support {ι : Type*} {l : Filter ι} {F : ℝ → ι → ℝ} {G : ι → ℝ}
    {f : ℝ → ℝ} {r d : ℝ} (hr : 0 < r) (hd : HasDerivAt f d r)
    (hl : ∀ x, 0 < x → Tendsto (F x) l (𝓝 (f x)))
    (hs : ∀ x, 0 < x → ∀ᶠ i in l, (x-r)*G i ≤ F x i - F r i) :
    Tendsto G l (𝓝 d) := by
  obtain ⟨hL,hR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have near (x : ℝ) (hx : 0 < x) :
      Tendsto (fun i => (F x i-F r i)/(x-r)) l (𝓝 (slope f r x)) := by
    rw [slope_def_field]
    exact ((hl x hx).sub (hl r hr)).div_const _
  apply tendsto_order.2
  constructor
  · intro b hb
    have hp : ∀ᶠ x : ℝ in 𝓝[<] r, 0 < x := nhdsWithin_le_nhds (Ioi_mem_nhds hr)
    obtain ⟨x,hb',hx,hr'⟩ := ((hL.eventually (Ioi_mem_nhds hb)).and
      (hp.and
      (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[<] r, x < r))).exists
    filter_upwards [(near x hx).eventually (Ioi_mem_nhds hb'), hs x hx] with i hi hi'
    exact hi.trans_le ((div_le_iff_of_neg (sub_neg.mpr hr')).2 (by linarith))
  · intro b hb
    obtain ⟨x,hb',hx⟩ := ((hR.eventually (Iio_mem_nhds hb)).and
      (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] r, r < x)).exists
    filter_upwards [(near x (hr.trans hx)).eventually (Iio_mem_nhds hb'), hs x (hr.trans hx)] with i hi hi'
    exact lt_of_le_of_lt ((le_div_iff₀ (sub_pos.mpr hx)).2 (by linarith)) hi

noncomputable def cutoff (s : ℝ) (n : ℕ) := ⌊s*n⌋₊

lemma target_top : Tendsto target atTop atTop := by
  apply tendsto_atTop_mono' _ ((eventually_ge_atTop 3).mono fun n hn => target_ge_rpow n hn)
  exact (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp tendsto_natCast_atTop_atTop)).const_mul_atTop
    (by have := zeta3_pos; positivity)

lemma cutoff_top {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (cutoff s n:ℝ)*(c*t_opt n)/2) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => (s*c/6)*target n) atTop atTop :=
    target_top.const_mul_atTop (by positivity)
  have ht : Tendsto (fun n : ℕ => (cutoff s n:ℝ)*(c*t_opt n)/2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hl
    filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/s))] with n hn hn'
    have hcut := Nat.lt_floor_add_one (s*n)
    have hl' := (div_le_iff₀ hs).mp hn'
    have he : s*n/2 ≤ (cutoff s n:ℝ) := by unfold cutoff; linarith
    have ht := t_opt_pos n hn
    have hab := n_mul_t_opt n hn
    nlinarith [mul_le_mul_of_nonneg_right he (mul_pos hc ht).le,
      congrArg (fun x : ℝ => s*c*x) hab]
  exact ht

lemma Fcut_limit {s c : ℝ} (hs : 0<s) (hc : 0<c) :
    Tendsto (fun n : ℕ => Fpart (cutoff s n) (c*t_opt n)/target n) atTop (𝓝 (1/(3*c^2))) := by
  have ht : Tendsto (fun n => c*t_opt n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨by simpa using (tendsto_nhdsWithin_iff.mp tendsto_t_opt_zero).1.const_mul c, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact mul_pos hc (t_opt_pos n hn)
  have hm : Tendsto (fun n : ℕ => (cutoff s n:ℝ)*(c*t_opt n)) atTop atTop := by
    apply ((cutoff_top hs hc).const_mul_atTop (show 0<(2:ℝ) by norm_num)).congr
    intro n; ring
  have h1 := normalizedF ht hm
  have h2 := (tendsto_log_inv_c_t_opt c hc).pow 2
  have h := (h1.mul h2).const_mul (8/(zeta3*c^2))
  have he : 8/(zeta3*c^2)*(3/8*zeta3*(1/3:ℝ)^2) = 1/(3*c^2) := by field_simp [zeta3_pos.ne',hc.ne']
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2, (tendsto_nhdsWithin_iff.mp ht).1.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hn'
  have ht' := t_opt_pos n hn
  have hp := F_term_t_opt n hn
  have hl := log_pos ((one_lt_div (mul_pos hc ht')).2 hn')
  have hnlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
  have htar : target n = 3*((3/8:ℝ)*zeta3*((1/3:ℝ)*log (n:ℝ))^2/t_opt n^2) := by linarith
  rw [htar]
  field_simp [zeta3_pos.ne',hc.ne',ht'.ne',hnlog.ne',hl.ne']

lemma upper_bound_eventually (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, log (a n:ℝ) ≤ (1+ε)*target n := by
  have h := (Fcut_limit (s:=1) (c:=1) one_pos one_pos).eventually (Iio_mem_nhds (by norm_num; linarith : (1:ℝ)/(3*1^2)<1/3+ε))
  filter_upwards [h,eventually_ge_atTop 2] with n hb hn
  simp only [cutoff,one_mul,Nat.floor_natCast] at hb
  have hT := target_pos n hn
  have hF := (div_lt_iff₀ hT).1 hb
  have hn' : n ≤ n^5 := Nat.le_pow (by decide)
  have hs := single_le_sum (f:=fun j => mass n j (t_opt n)) (fun j _ => by unfold mass; positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hn'))
  rw [mass_eval] at hs
  have ha : 0 < (a n:ℝ) := by exact_mod_cast a_pos n
  change (a n:ℝ)*exp (-(n:ℝ)*t_opt n) ≤ _ at hs
  have hi := log_le_log (mul_pos ha (exp_pos _)) hs
  rw [log_mul ha.ne' (exp_pos _).ne',log_exp,log_exp] at hi
  linarith [n_mul_t_opt n hn]

lemma log_count_small {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    Tendsto (fun n : ℕ => log ((cutoff s n:ℝ)^5+1)/target n) atTop (𝓝 0) := by
  let C := (3:ℝ)^(2/3:ℝ)*zeta3^(1/3:ℝ)/(2:ℝ)^(5/3:ℝ)
  have hC : 0 < C := by dsimp [C]; have := zeta3_pos; positivity
  have h := tendsto_log_div_rpow (2/3) (by norm_num)
  have h0 : Tendsto (fun n : ℕ => log 2/(n:ℝ)^(2/3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp tendsto_natCast_atTop_atTop)
  have hhi := ((h.const_mul 5).add h0).div_const C
  simp only [mul_zero, add_zero, zero_div] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact div_nonneg (log_nonneg (by linarith [show 0 ≤ (cutoff s n:ℝ)^5 by positivity])) (target_pos n (by omega)).le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hc' : (cutoff s n:ℝ) ≤ n := (Nat.floor_le (by positivity)).trans (by nlinarith)
    have hp := one_le_pow₀ hn' (n:=5)
    have hl : (cutoff s n:ℝ)^5+1 ≤ 2*(n:ℝ)^5 := by nlinarith [pow_le_pow_left₀ (by positivity) hc' 5]
    have hh := log_le_log (by positivity) hl
    rw [log_mul (by norm_num) (by positivity), log_pow] at hh
    have hd : C*(n:ℝ)^(2/3:ℝ) ≤ target n := target_ge_rpow n hn
    calc _ ≤ (log 2+5*log (n:ℝ))/(C*(n:ℝ)^(2/3:ℝ)) := by
               apply div_le_div₀ (by have := log_nonneg hn'; have := log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity) hh (by positivity) hd
         _ = _ := by ring

lemma height_limit {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => height (cutoff s n) (c*t_opt n)/target n) atTop (𝓝 (1/(3*c^2))) := by
  have h := Fcut_limit hs hc
  have h' := h.sub (log_count_small hs hs')
  rw [sub_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (peak_bounds _ _).2.1 (target_pos n hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (peak_bounds _ _).2.2 (target_pos n hn).le

-- Leave one larger factor available to raise the selected degree to exactly n.
lemma lower_bound_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*target n ≤ log (a n:ℝ) := by
  have hnear : Tendsto (fun x : ℝ => 1/x^2) (𝓝[>] 1) (𝓝 1) := by
    have h : ContinuousAt (fun x : ℝ => 1/x^2) 1 := by fun_prop (disch := norm_num)
    simpa using (h.continuousWithinAt (s:=Set.Ioi 1)).tendsto
  obtain ⟨r, hbest, hr⟩ := ((hnear.eventually (Ioi_mem_nhds (by linarith : 1-ε<1))).and
    (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 1, 1<x)).exists
  have hr0 : 0 < r := by linarith
  have hr3 : 1 < r^3 := one_lt_pow₀ hr (by decide)
  let s := (1-1/r^3)/2
  have hs : 0 < s := by dsimp [s]; linarith [(div_lt_one (by positivity : 0<r^3)).2 hr3]
  have hs' : s ≤ 1 := by dsimp [s]; have := one_div_pos.mpr (by positivity : 0<r^3); linarith
  let k (n : ℕ) := peak (cutoff s n) (r*t_opt n)
  let g (n : ℕ) := (k n:ℝ)*t_opt n / target n
  have hd : HasDerivAt (fun x : ℝ => 1/(3*x^2)) (-(2/(3*r^3))) r := by
    simp only [one_div]
    apply (((hasDerivAt_pow 2 r).const_mul 3).inv (by positivity)).congr_deriv
    norm_num; field_simp
  have ht := tendsto_support (F:=fun x n => height (cutoff s n) (x*t_opt n)/target n)
    (G:=fun n => -g n) hr0 hd (height_limit hs hs') (by
      intro x _
      filter_upwards [eventually_ge_atTop 2] with n hn
      have h := peak_line (cutoff s n) (r*t_opt n) (x*t_opt n)
      have hT := target_pos n hn
      dsimp [g,k]; field_simp; linarith)
  have hg : Tendsto g atTop (𝓝 (2/(3*r^3))) := by simpa using ht.neg
  have hgl : 2/(3*r^3) < (1-s)*(2/3) := by dsimp [s]; field_simp; nlinarith
  have hcoef := (height_limit hs hs' r hr0).add (hg.const_mul r)
  have hval : 1/(3*r^2)+r*(2/(3*r^3)) = 1/r^2 := by field_simp; ring
  rw [hval] at hcoef
  filter_upwards [hcoef.eventually (Ioi_mem_nhds hbest), hg.eventually (Iio_mem_nhds hgl),
    eventually_ge_atTop 2] with n hbest' hgap hn
  have ht0 := t_opt_pos n hn
  have hT := target_pos n hn
  have hnt := n_mul_t_opt n hn
  have hcut : (cutoff s n:ℝ) ≤ s*n := Nat.floor_le (by positivity)
  have hg' : (k n:ℝ)*t_opt n < (1-s)*(2/3)*target n := (div_lt_iff₀ hT).mp hgap
  have hpad : cutoff s n + k n < n := by
    have h : ((cutoff s n:ℝ)+k n)*t_opt n < n*t_opt n := by
      nlinarith [mul_le_mul_of_nonneg_right hcut ht0.le, congrArg (fun x : ℝ => s*x) hnt]
    exact_mod_cast (lt_of_mul_lt_mul_right h ht0.le)
  have hp := (peak_bounds (cutoff s n) (r*t_opt n)).1
  have hk : 0 < ((Q_poly (cutoff s n)).coeff (k n):ℝ) := pos_of_mul_pos_left hp (exp_pos _).le
  have hm := log_le_log (y:= (a n:ℝ)) hk (by exact_mod_cast pad hpad)
  have he : height (cutoff s n) (r*t_opt n) =
      log ((Q_poly (cutoff s n)).coeff (k n):ℝ) - k n*(r*t_opt n) := by
    unfold height mass; rw [log_mul hk.ne' (exp_pos _).ne',log_exp]; ring
  change 1-ε < height (cutoff s n) (r*t_opt n)/target n + r*((k n:ℝ)*t_opt n/target n) at hbest'
  rw [he] at hbest'
  field_simp at hbest'
  linarith

end Bounds
open Real

theorem OMA.solution : type_of% @OMA.S_oeis_a318414.main := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Bounds.upper_bound_eventually c hc,
    Bounds.lower_bound_eventually c hc, Filter.eventually_ge_atTop 2] with n hup hlo hn
  have hTpos : 0 < Bounds.target n := Bounds.target_pos n hn
  change ‖log (OMA.S_oeis_a318414.a n : ℝ) - Bounds.target n‖ ≤
    c * ‖Bounds.target n‖
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos hTpos, abs_le]
  constructor <;> linarith
