import OMAStatements.S_mo_368914

open MeasureTheory Set Filter Finset
open scoped BigOperators Topology

open OMA.S_mo_368914

private theorem coeff_nonneg (m : ℕ) (t : ℝ) (n : ℕ) : 0 ≤ coefficient m t n := by
  induction n with
  | zero =>
    rw [coefficient]
    exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
  | succ n ih =>
    rw [coefficient]
    exact mul_nonneg ih (by positivity)

private theorem term_nonneg {m : ℕ} {t y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ term m t y n := mul_nonneg (coeff_nonneg m t n) (pow_nonneg hy n)

private theorem term_mono {m : ℕ} {t y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ b) (n : ℕ) :
    term m t y n ≤ term m t b n := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyb n) (coeff_nonneg m t n)

private theorem majorant_nonneg {m : ℕ} {t b : ℝ} (hb : 0 ≤ b) (N : ℕ) :
    0 ≤ majorant m t b N := mul_nonneg hb (sq_nonneg _)

private theorem step_bound {m N n : ℕ} {t b : ℝ} (hb : 0 ≤ b) (hn : N ≤ n) :
    term m t b (n+1) ≤ majorant m t b N * term m t b n := by
  let D : ℝ := (m : ℝ) + 1 + |t|
  let s : ℝ := (n : ℝ) + 1
  let u : ℝ := (N : ℝ) + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hus : u ≤ s := by
    dsimp [u, s]
    have h : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : (n : ℝ) + m + 1/2 ≤ s+D := by
    dsimp [s, D]; linarith [abs_nonneg t]
  have h2 : ((n : ℝ) + m + 1/2)^2 + t^2 ≤ (s+D)^2 := by
    have hl : 0 ≤ (n : ℝ) + m + 1/2 := by positivity
    have ha := sq_abs t
    have hz : (n : ℝ) + m + 1/2 + |t| ≤ s+D := by dsimp [s, D]; linarith
    calc
      _ ≤ ((n : ℝ) + m + 1/2 + |t|)^2 := by nlinarith [mul_nonneg hl (abs_nonneg t)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hz 2
  have h3 : s + D ≤ s * (1 + D/u) := by
    have hh := mul_le_mul_of_nonneg_right hus (div_nonneg hD hu.le)
    have he : u * (D/u) = D := by field_simp
    rw [he] at hh
    linarith
  have h4 : (((n : ℝ) + m + 1/2)^2 + t^2) / (s * ((n : ℝ) + m + 1)) ≤
      (1+D/u)^2 := by
    have hd : 0 < s * ((n : ℝ) + m + 1) := mul_pos hs (by positivity)
    apply (div_le_iff₀ hd).2
    calc
      _ ≤ (s+D)^2 := h2
      _ ≤ (s*(1+D/u))^2 := pow_le_pow_left₀ (add_nonneg hs.le hD) h3 2
      _ = (1+D/u)^2 * (s*s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by dsimp [s]; linarith [Nat.cast_nonneg (α:=ℝ) m]) hs.le) (sq_nonneg _)
  rw [term, coefficient, pow_succ]
  change coefficient m t n * _ * (b^n*b) ≤ b * (1 + D/u)^2 * (coefficient m t n * b^n)
  calc
    _ = (coefficient m t n * b^n * b) *
        ((((n : ℝ) + m + 1 / 2)^2 + t^2) / (s * ((n : ℝ) + m + 1))) := by dsimp [s]; ring
    _ ≤ (coefficient m t n * b^n * b) * (1+D/u)^2 :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg (term_nonneg hb n) hb)
    _ = _ := by ring

private theorem cutoff_exists {m : ℕ} {t b : ℝ} (hb : 0 ≤ b) (h1 : b < 1) :
    ∃ N : ℕ, majorant m t b N < 1 := by
  let D : ℝ := (m : ℝ) + 1 + |t|
  obtain ⟨N, hN⟩ := exists_nat_gt (4*D/(1-b))
  refine ⟨N, ?_⟩
  let z : ℝ := D/(N+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hz : 0 ≤ z := div_nonneg hD (by positivity)
  have hzu : z ≤ (1-b)/4 := by
    apply (div_le_iff₀ (show 0 < (N:ℝ)+1 by positivity)).2
    have hh := (div_lt_iff₀ (sub_pos.mpr h1)).1 hN
    nlinarith
  have hz1 : z ≤ 1 := by linarith
  have hsq : (1+z)^2 ≤ 2-b := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1)]
  calc
    majorant m t b N = b*(1+z)^2 := rfl
    _ ≤ b*(2-b) := mul_le_mul_of_nonneg_left hsq hb
    _ < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr h1)]

private theorem tail_dom {m N : ℕ} {t b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    term m t b (k+N) ≤ term m t b N * (majorant m t b N)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ]
    calc
      _ ≤ majorant m t b N * term m t b (k+N) := step_bound hb (Nat.le_add_left _ _)
      _ ≤ majorant m t b N * (term m t b N * (majorant m t b N)^k) :=
        mul_le_mul_of_nonneg_left ih (majorant_nonneg hb N)
      _ = _ := by ring

private theorem geometric_summable {m N : ℕ} {t b : ℝ} (hb : 0 ≤ b)
    (hq : majorant m t b N < 1) :
    Summable (fun k : ℕ => term m t b N * (majorant m t b N)^k) :=
  (summable_geometric_of_lt_one (majorant_nonneg hb N) hq).mul_left _

private theorem summable_at {m N : ℕ} {t y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ b)
    (hq : majorant m t b N < 1) : Summable (term m t y) := by
  have hb := hy.trans hyb
  apply (summable_nat_add_iff N).1
  exact (geometric_summable hb hq).of_nonneg_of_le (fun k => term_nonneg hy _) fun k =>
    (term_mono hy hyb _).trans (tail_dom hb k)

private theorem series_continuousOn {m N : ℕ} {t b : ℝ} (hb : 0 ≤ b)
    (hq : majorant m t b N < 1) : ContinuousOn (series m t) (Icc 0 b) := by
  apply continuousOn_tsum (fun n => (show Continuous (fun y => term m t y n) by unfold term; fun_prop).continuousOn)
    (summable_at hb le_rfl hq)
  intro n x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg hx.1 n)]
  exact term_mono hx.1 hx.2 n

private theorem partial_eval (m : ℕ) (t y : ℝ) (N : ℕ) :
    (partialPoly m t N).eval y = ∑ n ∈ Finset.range N, term m t y n := by
  simp [partialPoly, term, Polynomial.eval_finsetSum]

private theorem partial_and_tail {m N : ℕ} {t y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ b)
    (hq : majorant m t b N < 1) :
    let P := (partialPoly m t N).eval y
    let E := term m t b N / (1 - majorant m t b N)
    0 ≤ P ∧ P ≤ (partialPoly m t N).eval b ∧ P ≤ series m t y ∧ series m t y ≤ P + E := by
  have hb := hy.trans hyb
  have hsum := summable_at hy hyb hq
  rw [partial_eval, partial_eval]
  have htail0 : 0 ≤ ∑' k, term m t y (k+N) := tsum_nonneg fun k => term_nonneg hy _
  have htail := ((summable_nat_add_iff N).2 hsum).tsum_le_tsum
    (fun k => (term_mono hy hyb _).trans (tail_dom hb (N:=N) k)) (geometric_summable hb hq)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (majorant_nonneg hb N) hq, ← div_eq_mul_inv] at htail
  have he := hsum.sum_add_tsum_nat_add N
  unfold series
  exact ⟨Finset.sum_nonneg fun n _ => term_nonneg hy n,
    Finset.sum_le_sum fun n _ => term_mono hy hyb n, by linarith, by linarith⟩

private theorem integrate_poly (p : Polynomial ℝ) (b : ℝ) :
    (∫ x in (0:ℝ)..b, p.eval x) = p.sum fun n c => c * (b^(n+1)/(n+1)) := by
  have he (x : ℝ) : p.eval x = p.sum fun n c => c * x^n := Polynomial.eval_eq_sum
  simp_rw [he]
  unfold Polynomial.sum
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  · intro n hn
    exact (show Continuous (fun x : ℝ => p.coeff n * x^n) by fun_prop).intervalIntegrable _ _

private theorem weighted_eval (m : ℕ) (t y : ℝ) (N : ℕ) :
    (weightedPoly m t N).eval y = (y*(1-y))^m * ((partialPoly m t N).eval y)^2 := by
  simp [weightedPoly]

private theorem conical_sq {m : ℕ} {t y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    conical m t (1-2*y)^2 = (y*(1-y))^m * (series m t y)^2 := by
  unfold conical
  have he : (1 - (1-2*y))/2 = y := by ring
  rw [he, mul_pow, Real.sq_sqrt (pow_nonneg (mul_nonneg hy (sub_nonneg.mpr hy1)) m)]


private theorem affine_integral {m : ℕ} {t a b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : b = (1-a)/2) :
    (∫ x in a..1, conical m t x ^ 2) = 2 * ∫ y in (0:ℝ)..b, (y*(1-y))^m * (series m t y)^2 := by
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (a := (0 : ℝ)) (b := b) (f := fun x => conical m t x^2) (-2) 1
  have he : (-2 : ℝ) * b + 1 = a := by linarith
  simp only [mul_zero, zero_add, he, smul_eq_mul] at hsub
  rw [intervalIntegral.integral_symm a 1] at hsub
  have hcongr : (∫ y in (0:ℝ)..b, conical m t ((-2)*y+1)^2) =
      ∫ y in (0:ℝ)..b, (y*(1-y))^m * (series m t y)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    intro y hy
    change conical m t ((-2)*y+1)^2 = (y*(1-y))^m * (series m t y)^2
    rw [show (-2 : ℝ)*y+1 = 1-2*y by ring]
    exact conical_sq hy.1 (hy.2.trans hb1)
  rw [hcongr] at hsub
  linarith

private theorem integral_bracket {m N : ℕ} {t a b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : b = (1-a)/2) (hq : majorant m t b N < 1) :
    quadrature m t b N ≤ (∫ x in a..1, conical m t x ^ 2) ∧
    (∫ x in a..1, conical m t x ^ 2) ≤ quadrature m t b N + errorBound m t b N := by
  let E := term m t b N / (1 - majorant m t b N)
  let P := (partialPoly m t N).eval b
  let f := fun y : ℝ => (y*(1-y))^m * (series m t y)^2
  let g := fun y : ℝ => (weightedPoly m t N).eval y
  have hE : 0 ≤ E := div_nonneg (term_nonneg hb _) (by linarith)
  have hP := (partial_and_tail hb le_rfl hq).1
  have hf : IntervalIntegrable f volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact (show Continuous (fun y : ℝ => (y*(1-y))^m) by fun_prop).continuousOn.mul
      ((series_continuousOn hb hq).pow 2)
  have hg : IntervalIntegrable g volume 0 b :=
    (show Continuous g by dsimp [g]; fun_prop).intervalIntegrable _ _
  have hdiff : ∀ y ∈ Icc 0 b, 0 ≤ f y - g y ∧ f y - g y ≤ E*(2*P+E) := by
    intro y hy
    obtain ⟨hp0, hpP, hpS, hSP⟩ := partial_and_tail hy.1 hy.2 hq
    let U := (partialPoly m t N).eval y
    let V := series m t y
    change 0 ≤ U at hp0
    change U ≤ P at hpP
    change U ≤ V at hpS
    change V ≤ U + E at hSP
    have hv0 : 0 ≤ V := hp0.trans hpS
    have hweight0 : 0 ≤ y*(1-y) := mul_nonneg hy.1 (sub_nonneg.mpr (hy.2.trans hb1))
    have hweight1 : y*(1-y) ≤ 1 := by
      calc
        _ ≤ y*1 := mul_le_mul_of_nonneg_left (by linarith [hy.1]) hy.1
        _ ≤ 1 := by simpa using hy.2.trans hb1
    have hw0 : 0 ≤ (y*(1-y))^m := pow_nonneg hweight0 _
    have hw1 : (y*(1-y))^m ≤ 1 := by simpa using pow_le_pow_left₀ hweight0 hweight1 m
    have he : f y - g y = (y*(1-y))^m * ((V-U)*(V+U)) := by
      dsimp [f, g, V, U]
      rw [weighted_eval]
      ring
    have hvu : 0 ≤ V-U := sub_nonneg.mpr hpS
    have huv : 0 ≤ V+U := add_nonneg hv0 hp0
    have htt : (V-U)*(V+U) ≤ E*(2*P+E) :=
      mul_le_mul (by linarith) (by linarith) huv hE
    rw [he]
    exact ⟨mul_nonneg hw0 (mul_nonneg hvu huv),
      (mul_le_of_le_one_left (mul_nonneg hvu huv) hw1).trans htt⟩
  have hlow := intervalIntegral.integral_mono_on hb hg hf fun y hy => sub_nonneg.mp (hdiff y hy).1
  have hu := intervalIntegral.integral_mono_on hb (hf.sub hg)
      (intervalIntegrable_const (c := E*(2*P+E))) fun y hy => (hdiff y hy).2
  rw [intervalIntegral.integral_sub hf hg, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hu
  rw [affine_integral hb hb1 hab]
  simp only [quadrature, ← integrate_poly, errorBound]
  change 2 * (∫ y in (0:ℝ)..b, g y) ≤ 2 * (∫ y in (0:ℝ)..b, f y) ∧
    2 * (∫ y in (0:ℝ)..b, f y) ≤ 2 * (∫ y in (0:ℝ)..b, g y) + 2*b*E*(2*P+E)
  exact ⟨by linarith, by linarith⟩

private theorem majorant_anti {m : ℕ} {t b : ℝ} (hb : 0 ≤ b) :
    Antitone (majorant m t b) := by
  intro M N hMN
  have h0 : 0 ≤ (m : ℝ) + 1 + |t| := by positivity
  have h1 : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    have h : (M : ℝ) ≤ N := by exact_mod_cast hMN
    linarith
  have h2 := div_le_div_of_nonneg_left h0 (show 0 < (M : ℝ)+1 by positivity) h1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hb

private theorem find_precision {m : ℕ} {t b ε : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (hε : 0 < ε) :
    ∃ N, majorant m t b N < 1 ∧ errorBound m t b N < ε := by
  obtain ⟨M, hM⟩ := cutoff_exists (m:=m) (t:=t) hb hb1
  have hs := summable_at hb le_rfl hM
  let A := series m t b
  let T := fun N => term m t b N / (1 - majorant m t b M)
  have hT : Tendsto T atTop (𝓝 0) := by
    simpa [T] using hs.tendsto_atTop_zero.div_const (1 - majorant m t b M)
  have hlim : Tendsto (fun N => 2*b*T N*(2*A+T N)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 2*b)).mul hT).mul
      ((tendsto_const_nhds (x := 2*A)).add hT)
  obtain ⟨N, hN, hprec⟩ := ((eventually_ge_atTop M).and (hlim.eventually (gt_mem_nhds hε))).exists
  have hle := majorant_anti hb hN (m:=m) (t:=t)
  refine ⟨N, hle.trans_lt hM, lt_of_le_of_lt ?_ hprec⟩
  let E := term m t b N / (1 - majorant m t b N)
  have hE : 0 ≤ E := div_nonneg (term_nonneg hb _) (by linarith)
  have hET : E ≤ T N := div_le_div_of_nonneg_left (term_nonneg hb _) (by linarith) (by linarith)
  have hP := partial_and_tail hb le_rfl (hle.trans_lt hM)
  have hQ : 0 ≤ 2 * (partialPoly m t N).eval b + E := by linarith [hP.1]
  have hd : 2 * (partialPoly m t N).eval b + E ≤ 2*A + T N := by
    exact add_le_add (mul_le_mul_of_nonneg_left hP.2.2.1 (by norm_num)) hET
  calc
    errorBound m t b N = (2*b) * (E * (2*(partialPoly m t N).eval b+E)) := by unfold errorBound E; ring
    _ ≤ (2*b) * (T N * (2*A+T N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hET hd hQ (hE.trans hET)) (by positivity)
    _ = _ := by ring


private theorem original_integrable {m : ℕ} {t a b : ℝ} (ha : a ≤ 1) (hab : b = (1-a)/2)
    (hb : 0 ≤ b) (hb1 : b < 1) : IntervalIntegrable (fun x => conical m t x^2) volume a 1 := by
  obtain ⟨N, hN⟩ := cutoff_exists (m:=m) (t:=t) hb hb1
  have hy : Continuous (fun x : ℝ => (1-x)/2) := by fun_prop
  have hm : MapsTo (fun x : ℝ => (1-x)/2) (Icc a 1) (Icc 0 b) := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hS := (series_continuousOn hb hN).comp hy.continuousOn hm
  have hW : Continuous (fun x : ℝ => Real.sqrt ((((1-x)/2)*(1-(1-x)/2))^m)) := by fun_prop
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha]
  exact (hW.continuousOn.mul hS).pow 2

theorem OMA.solution : type_of% @OMA.S_mo_368914.main := by
  intro m t a ha ha'
  dsimp only
  have hb : 0 ≤ (1-a)/2 := by linarith
  have hb1 : (1-a)/2 < 1 := by linarith
  exact ⟨original_integrable ha'.le rfl hb hb1,
    fun _ hN => integral_bracket hb hb1.le rfl hN,
    fun _ hε => find_precision hb hb1 hε⟩
