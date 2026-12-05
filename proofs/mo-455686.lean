import OMAStatements.S_mo_455686

/-!
# Continued-fraction denominators and a full-measure approximation law

Source: https://mathoverflow.net/questions/455686
Credit: @yintangyang123

The recurrence for convergents and the Fibonacci lower bound give the
partial-quotient criterion. For the measure statement, Borel–Cantelli
controls approximations by p/q at scale 1/(q² (log q)²), which bounds
successive convergent denominators almost everywhere.
-/

namespace OMA.S_mo_455686

open Filter
open scoped Topology

private theorem nonterminal {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬ (GenContFract.of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := (GenContFract.terminates_iff_rat x).mp ⟨n, h⟩
  exact hx ⟨r, hr.symm⟩

private theorem fib_growth (j : ℕ) : 2 ^ j ≤ Nat.fib (2*j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, Nat.fib_add_two, pow_succ]
    have h := Nat.fib_le_fib_succ (n := 2*j+1)
    omega

theorem denominator_bound {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.log 2 / 3 ≤ Real.log (q x n) := by
  have hq : (Nat.fib (n+1) : ℝ) ≤ q x n :=
    GenContFract.succ_nth_fib_le_of_nth_den (Or.inr (nonterminal hx _))
  have hf := (fib_growth (n/2)).trans (Nat.fib_mono (show 2*(n/2)+1 ≤ n+1 by omega))
  have hr : (2 : ℝ) ^ (n/2) ≤ q x n := le_trans (by exact_mod_cast hf) hq
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  have hn' : (n : ℝ) ≤ 3 * (↑(n/2) : ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hn' h2.le]

private theorem weight_zero {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n : ℕ => Real.log n / Real.log (q x n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have topBound : Tendsto (fun n : ℕ => (Real.log n / n) * (3 / Real.log 2)) atTop (𝓝 0) := by
    simpa using hlim.mul_const (3 / Real.log 2)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply squeeze_zero' _ _ topBound
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h := denominator_bound hx hn
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h := denominator_bound hx hn
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < Real.log (q x n) := by nlinarith
    have hnpos : (0 : ℝ) < n := by linarith
    have he : Real.log n / Real.log (q x n) ≤ Real.log n / ((n : ℝ) * Real.log 2 / 3) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) h
    convert he using 1; ring

private theorem digit_bounds {x : ℝ} (hx : Irrational x) (k : ℕ) :
    1 ≤ nextDigit x (k+1) ∧
    nextDigit x (k+1) * q x (k+1) ≤ q x (k+2) ∧
    q x (k+2) ≤ 2 * nextDigit x (k+1) * q x (k+1) := by
  let g := GenContFract.of x
  obtain ⟨gp, hp⟩ : ∃ gp, g.s.get? (k+1) = some gp :=
    Option.ne_none_iff_exists'.mp (nonterminal hx (k+1))
  have hpden := GenContFract.partDen_eq_s_b hp
  have digit : nextDigit x (k+1) = gp.b := by simpa [nextDigit, g] using congrArg (fun o => o.getD 0) hpden
  have hone := GenContFract.of_one_le_get?_partDen hpden
  have hrec := GenContFract.dens_recurrence hp rfl rfl
  have hnum := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hp)
  have hmono : q x k ≤ q x (k+1) := GenContFract.of_den_mono
  have hnn : 0 ≤ q x k := GenContFract.zero_le_of_den
  have hpos : 0 ≤ q x (k+1) := GenContFract.zero_le_of_den
  change q x (k+2) = gp.b * q x (k+1) + gp.a * q x k at hrec
  rw [digit, hnum, one_mul] at *
  exact ⟨hone, by linarith, by nlinarith [mul_le_mul_of_nonneg_right hone hpos]⟩

theorem digit_criterion {x : ℝ} (hx : Irrational x) :
    asymptotic x ↔ Tendsto (fun n : ℕ =>
      Real.log n * Real.log (nextDigit x n) / Real.log (q x n)) atTop (𝓝 0) := by
  let w := fun n : ℕ => Real.log n / Real.log (q x n)
  let L := fun n : ℕ => w n * Real.log (q x (n+1) / q x n)
  let D := fun n : ℕ => Real.log n * Real.log (nextDigit x n) / Real.log (q x n)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bounds : ∀ᶠ n : ℕ in atTop,
      (0 < q x n ∧ 0 < q x (n+1) ∧ 0 ≤ L n - D n ∧ L n - D n ≤ w n * Real.log 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hnreal : (2 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast hn
    have hlog := denominator_bound hx hn
    have hqlog : 0 < Real.log (q x (k+1)) := by nlinarith
    have hq : 0 < q x (k+1) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) ((Real.log_pos_iff GenContFract.zero_le_of_den).mp hqlog).le
    obtain ⟨hd, hlo, hhi⟩ := digit_bounds hx k
    have ha : 0 < nextDigit x (k+1) := by linarith
    have hrlo := (le_div_iff₀ hq).mpr hlo
    have hrhi := (div_le_iff₀ hq).mpr hhi
    have hrpos := lt_of_lt_of_le ha hrlo
    have loglo := Real.log_le_log ha hrlo
    have loghi := Real.log_le_log hrpos hrhi
    rw [Real.log_mul (by norm_num) ha.ne'] at loghi
    have hw : 0 ≤ w (k+1) := div_nonneg (Real.log_nonneg (by linarith)) hqlog.le
    have hD : D (k+1) = w (k+1) * Real.log (nextDigit x (k+1)) := by dsimp [D,w]; ring
    refine ⟨hq, lt_of_lt_of_le (mul_pos ha hq) hlo, ?_, ?_⟩ <;>
      rw [hD] <;> dsimp only [L] <;>
      nlinarith [mul_le_mul_of_nonneg_left loglo hw, mul_le_mul_of_nonneg_left loghi hw]
  have diff : Tendsto (fun n => L n - D n) atTop (𝓝 0) := by
    apply squeeze_zero' (bounds.mono fun _ h => h.2.2.1) (bounds.mono fun _ h => h.2.2.2)
    simpa [w] using (weight_zero hx).mul_const (Real.log 2)
  have eqexp : ∀ᶠ n : ℕ in atTop, (q x (n+1)) ^ (Real.log n / Real.log (q x n)) / n = Real.exp (L n) := by
    filter_upwards [bounds,eventually_ge_atTop 2] with n hb hn
    have hden := denominator_bound hx hn
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hqlog : 0 < Real.log (q x n) := by nlinarith
    have hnpos : 0 < (n : ℝ) := by linarith
    rw [Real.rpow_def_of_pos hb.2.1, show (n:ℝ) = Real.exp (Real.log n) from (Real.exp_log hnpos).symm]
    simp only [Real.log_exp]
    rw [← Real.exp_sub]
    congr 1
    dsimp [L,w]
    rw [Real.log_div hb.2.1.ne' hb.1.ne']
    field_simp [hqlog.ne']
  have log_iff : asymptotic x ↔ Tendsto L atTop (𝓝 0) := by
    constructor
    · intro h
      have eh : Tendsto (fun n => Real.exp (L n)) atTop (𝓝 1) := h.congr' eqexp
      simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp eh
    · intro h
      have eh : Tendsto (fun n => Real.exp (L n)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h
      exact eh.congr' (eqexp.mono fun _ he => he.symm)
  rw [log_iff]
  change Tendsto L atTop (𝓝 0) ↔ Tendsto D atTop (𝓝 0)
  constructor
  · intro h
    simpa only [zero_sub, neg_zero, sub_sub_cancel] using h.sub diff
  · intro h
    simpa only [zero_add, sub_add_cancel] using diff.add h


end OMA.S_mo_455686

namespace OMA.S_mo_455686

open GenContFract

private theorem integerContinuants (x : ℝ) (n : ℕ) :
    ∃ w : GenContFract.Pair ℤ,
      (GenContFract.of x).contsAux n = w.map (fun z : ℤ => (z : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨⟨1, 0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊x⌋, 1⟩, by simp [contsAux, Pair.map]⟩
    · obtain ⟨w, hw⟩ := ih (n + 1) (by omega)
      cases hgp : (GenContFract.of x).s.get? n with
      | none =>
        exact ⟨w, (contsAux_stable_of_terminated (n + 1).le_succ hgp).trans hw⟩
      | some gp =>
        obtain ⟨v, hv⟩ := ih n (by omega)
        obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hgp
        refine ⟨⟨z * w.a + v.a, z * w.b + v.b⟩, ?_⟩
        rw [contsAux_recurrence hgp hv hw, ha, hz]
        cases v
        cases w
        simp [Pair.map]

theorem convergent_approx {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ p : ℤ, ∃ d : ℕ, (d : ℝ) = q x n ∧
      |x - (p : ℝ) / (d : ℝ)| ≤ 1 / (q x n * q x (n + 1)) := by
  obtain ⟨⟨a, b⟩, h⟩ := integerContinuants x (n + 1)
  have ha : (GenContFract.of x).nums n = (a : ℝ) := by
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h]
    rfl
  have hb : (GenContFract.of x).dens n = (b : ℝ) := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h]
    rfl
  have hb0 : 0 ≤ (b : ℝ) := hb ▸ zero_le_of_den
  have hnat : (b.toNat : ℝ) = (b : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ b by exact_mod_cast hb0)
  refine ⟨a, b.toNat, hnat.trans hb.symm, ?_⟩
  have hn : ¬ (GenContFract.of x).TerminatedAt n := by
    intro hn
    obtain ⟨r, hr⟩ := (terminates_iff_rat x).mp ⟨n, hn⟩
    exact hx ⟨r, hr.symm⟩
  simpa only [q, conv_eq_num_div_den, ha, hb, hnat] using abs_sub_convs_le hn

end OMA.S_mo_455686

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_455686

private noncomputable def radius (q : ℕ) : ℝ := ((q : ℝ)^2 * (Real.log q)^2)⁻¹

private theorem sum_log_weight :
    Summable (fun n : ℕ => ((n : ℝ) * (Real.log n)^2)⁻¹) := by
  let f : ℕ → ℝ := fun n => ((n : ℝ) * (Real.log n)^2)⁻¹
  change Summable f
  apply (summable_condensed_iff_of_eventually_nonneg (f := f) ?_ ?_).mp
  · have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    apply (h.mul_right ((Real.log 2)^2)⁻¹).congr
    intro n
    simp [f, Nat.cast_pow, Real.log_pow, mul_pow, mul_inv_rev, mul_comm, mul_left_comm]
  · exact Eventually.of_forall fun n => by dsimp [f]; positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hln : 0 < Real.log n := Real.log_pos hpos
    have hsucc : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    dsimp [f]
    push_cast
    apply inv_anti₀ (by positivity)
    gcongr <;> linarith

private noncomputable def nums (B q : ℕ) : Finset ℤ := Finset.Icc (-(B*q : ℕ) : ℤ) (B*q : ℕ)

private noncomputable def bad (B q : ℕ) : Set ℝ :=
  ⋃ p ∈ nums B q, Metric.ball ((p : ℝ) / q) (radius q)

private theorem count_nums (B q : ℕ) : (nums B q).card = 2 * (B*q) + 1 := by
  simp [nums, Int.card_Icc]
  omega

private theorem bad_measure (B q : ℕ) :
    volume (bad B q) ≤ ENNReal.ofReal (((2 * (B*q) + 1 : ℕ) : ℝ) * (2 * radius q)) := by
  unfold bad
  refine (measure_biUnion_finset_le (μ := volume) (nums B q) _).trans_eq ?_
  simp only [Real.volume_ball, Finset.sum_const, count_nums, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (p := ((2 * (B*q)+1 : ℕ):ℝ)) (by positivity), ENNReal.ofReal_natCast]

private theorem local_finite (B : ℕ) : (∑' q : ℕ, volume (bad B q)) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (bad_measure B))
  apply Summable.tsum_ofReal_ne_top
  apply Summable.of_nonneg_of_le (fun n => by unfold radius; positivity)
      (f := fun q : ℕ => (4 * (B : ℝ) + 2) * ((q : ℝ) * (Real.log q)^2)⁻¹)
  · intro q
    rcases eq_or_ne q 0 with rfl | hq
    · simp [radius]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have he : ((q : ℝ) * (Real.log q)^2)⁻¹ = q * radius q := by
      unfold radius
      rw [mul_inv_rev, mul_inv_rev, ← inv_pow]
      field_simp [show (q : ℝ) ≠ 0 by positivity]
    rw [he]
    push_cast
    have hr : 0 ≤ radius q := by unfold radius; positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') hr]
  · exact sum_log_weight.mul_left _

theorem ae_rationalApproximation_lower :
    ∀ᵐ x : ℝ ∂volume, ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      ((q : ℝ)^2 * (Real.log q)^2)⁻¹ ≤ |x - (p : ℝ) / q| := by
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ B : ℕ, ∀ᶠ q : ℕ in atTop, x ∉ bad B q :=
    ae_all_iff.mpr fun B => ae_eventually_notMem (local_finite B)
  filter_upwards [hall] with x hx
  obtain ⟨B, hB⟩ := exists_nat_gt (|x| + 1)
  have hlog : ∀ᶠ q : ℕ in atTop, 1 ≤ Real.log q :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hx B, eventually_ge_atTop 1, hlog] with q hbad hq hl
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hr : radius q ≤ 1 := by
    unfold radius
    apply inv_le_one_of_one_le₀
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) (one_le_pow₀ hl)
  intro p
  by_contra! hp
  change |x - (p : ℝ)/q| < radius q at hp
  have hpB : |(p : ℝ)/q| ≤ B := calc
    |(p : ℝ)/q| = |((p : ℝ)/q - x) + x| := by ring_nf
    _ ≤ |(p : ℝ)/q - x| + |x| := abs_add_le ..
    _ ≤ B := by rw [abs_sub_comm]; linarith
  rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0, abs_le] at hpB
  have hm : p ∈ nums B q := by
    apply Finset.mem_Icc.mpr
    exact_mod_cast hpB
  apply hbad
  exact mem_iUnion₂.mpr ⟨p, hm, by simpa [Metric.mem_ball, Real.dist_eq] using hp⟩

end OMA.S_mo_455686

namespace OMA.S_mo_455686
open Filter
open scoped Topology

theorem logDen_tendsto_atTop {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n : ℕ => Real.log (q x n)) atTop atTop := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply tendsto_atTop_mono' atTop (f₂ := fun n : ℕ => Real.log (q x n)) ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const h₂ |>.atTop_div_const (by norm_num : (0 : ℝ) < 3))
  filter_upwards [eventually_ge_atTop 2] with n hn using denominator_bound hx hn

theorem subpolynomial_growth {x : ℝ} (hx : Irrational x)
    (hslow : ∀ᶠ n : ℕ in atTop, q x (n+1) ≤ q x n * (Real.log (q x n))^2) :
    exponentTwo x ∧ asymptotic x := by
  let B := fun n => Real.log (q x n)
  let A := fun n => Real.log (q x (n+1) / q x n)
  have hB : Tendsto B atTop atTop := logDen_tendsto_atTop hx
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bounds : ∀ᶠ n : ℕ in atTop, 0 < q x n ∧ 0 < q x (n+1) ∧ 0 < B n ∧
      0 ≤ Real.log n ∧ Real.log n ≤ 2 * Real.log (B n) ∧ 0 ≤ A n ∧ A n ≤ 2*Real.log (B n) := by
    filter_upwards [hslow, eventually_ge_atTop 2, hB.eventually_ge_atTop (3/Real.log 2),
      hB.eventually_ge_atTop 1] with n hs hn hb hb₁
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : 0 < (n:ℝ) := by linarith
    have hbpos : 0 < B n := by linarith
    have hq : 0 < q x n := zero_lt_one.trans ((Real.log_pos_iff GenContFract.zero_le_of_den).1 hbpos)
    have hmono : q x n ≤ q x (n+1) := GenContFract.of_den_mono
    have hqn := hq.trans_le hmono
    have hlow : (n:ℝ)*Real.log 2/3 ≤ B n := denominator_bound hx hn
    have hc := (div_le_iff₀ h₂).mp hb
    have hnsq : (n:ℝ) ≤ (B n)^2 := by
      apply (mul_le_mul_iff_left₀ h₂).1
      nlinarith [mul_le_mul_of_nonneg_right hc hbpos.le]
    have hlog := Real.log_le_log hnpos hnsq
    rw [Real.log_pow] at hlog
    have hrat : 1 ≤ q x (n+1) / q x n := (one_le_div hq).mpr hmono
    have hur : q x (n+1) / q x n ≤ (B n)^2 := (div_le_iff₀ hq).mpr (by simpa [B,mul_comm] using hs)
    have hu := Real.log_le_log (zero_lt_one.trans_le hrat) hur
    rw [Real.log_pow] at hu
    exact ⟨hq,hqn,hbpos,Real.log_nonneg (by linarith),by simpa using hlog,Real.log_nonneg hrat,by simpa [A] using hu⟩
  have hsmall : Tendsto (fun n => Real.log (B n) / B n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hB
  have hsquare : Tendsto (fun n => Real.log (B n)^2 / B n) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp hB
  have hr : Tendsto (fun n => A n / B n) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n => 2 * (Real.log (B n)/B n)) (bounds.mono fun _ h => div_nonneg h.2.2.2.2.2.1 h.2.2.1.le) ?_ ?_
    · filter_upwards [bounds] with n h
      calc
        A n / B n ≤ (2*Real.log (B n)) / B n := div_le_div_of_nonneg_right h.2.2.2.2.2.2 h.2.2.1.le
        _ = 2*(Real.log (B n)/B n) := by ring
    · simpa using hsmall.const_mul 2
  have ht : Tendsto (fun n : ℕ => Real.log n * A n / B n) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n => 4*(Real.log (B n)^2/B n)) (bounds.mono fun _ h => div_nonneg (mul_nonneg h.2.2.2.1 h.2.2.2.2.2.1) h.2.2.1.le) ?_ ?_
    · filter_upwards [bounds] with n h
      have hm := mul_le_mul h.2.2.2.2.1 h.2.2.2.2.2.2 h.2.2.2.2.2.1 (h.2.2.2.1.trans h.2.2.2.2.1)
      calc
        Real.log n * A n / B n ≤ (2*Real.log (B n))*(2*Real.log (B n))/B n := div_le_div_of_nonneg_right hm h.2.2.1.le
        _ = 4*(Real.log (B n)^2 / B n) := by ring
    · simpa using hsquare.const_mul 4
  constructor
  · have h1 : Tendsto (fun n => A n/B n + 1) atTop (𝓝 1) := by simpa using hr.add_const 1
    apply h1.congr'
    filter_upwards [bounds] with n h
    dsimp [A,B]
    rw [Real.log_div h.2.1.ne' h.1.ne']
    field_simp [show Real.log (q x n) ≠ 0 from h.2.2.1.ne']; ring
  · have h1 : Tendsto (fun n : ℕ => Real.exp (Real.log n * A n / B n)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ht
    apply h1.congr'
    filter_upwards [bounds,eventually_ge_atTop 2] with n h hn
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.rpow_def_of_pos h.2.1, show (n:ℝ) = Real.exp (Real.log n) from (Real.exp_log hnpos).symm,
      Real.log_exp, ← Real.exp_sub]
    congr 1
    dsimp [A,B]
    rw [Real.log_div h.2.1.ne' h.1.ne']
    field_simp [show Real.log (q x n) ≠ 0 from h.2.2.1.ne']


end OMA.S_mo_455686

namespace OMA.S_mo_455686

open Filter MeasureTheory
open scoped Topology

theorem ae_convergent_growth
    (lower : ∀ᵐ x : ℝ ∂volume, ∀ᶠ d : ℕ in atTop, ∀ p : ℤ,
      ((d : ℝ)^2 * (Real.log d)^2)⁻¹ ≤ |x - (p : ℝ) / d|)
    (logs : ∀ {x : ℝ}, Irrational x →
      Tendsto (fun n : ℕ => Real.log (q x n)) atTop atTop) :
    ∀ᵐ x : ℝ ∂volume, Irrational x ∧
      ∀ᶠ n : ℕ in atTop, q x (n+1) ≤ q x n * (Real.log (q x n))^2 := by
  have hrat : ∀ᵐ x : ℝ ∂volume, ∀ r : ℚ, x ≠ (r : ℝ) :=
    ae_all_iff.mpr fun r => volume.ae_ne (r : ℝ)
  filter_upwards [lower, hrat] with x hx hr
  have hi : Irrational x := by
    rintro ⟨r, rfl⟩
    exact hr r rfl
  refine ⟨hi, ?_⟩
  obtain ⟨D, hD⟩ := eventually_atTop.1 hx
  filter_upwards [(logs hi).eventually_ge_atTop ((D : ℝ) + 1)] with n hn
  have hnn : 0 ≤ q x n := GenContFract.zero_le_of_den
  have hln : 0 < Real.log (q x n) := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have hq : 0 < q x n := zero_lt_one.trans ((Real.log_pos_iff hnn).mp hln)
  have hqn : 0 < q x (n+1) := hq.trans_le GenContFract.of_den_mono
  obtain ⟨p, d, hd, happ⟩ := convergent_approx hi n
  have hdD : D ≤ d := by
    have := Real.log_le_self hnn
    exact_mod_cast (show (D : ℝ) ≤ (d : ℝ) by rw [hd]; linarith)
  have he := (hD d hdD p).trans happ
  rw [hd, one_div] at he
  have hc := (inv_le_inv₀ (by positivity : 0 < (q x n)^2 * (Real.log (q x n))^2)
    (mul_pos hq hqn)).mp he
  apply (mul_le_mul_iff_right₀ hq).mp
  nlinarith only [hc]

end OMA.S_mo_455686

open Filter MeasureTheory OMA.S_mo_455686 in
theorem OMA.solution : type_of% @OMA.S_mo_455686.main := by
  refine ⟨fun _ hx _ => digit_criterion hx, ?_⟩
  filter_upwards [ae_convergent_growth ae_rationalApproximation_lower (@logDen_tendsto_atTop)] with x hx
  exact ⟨hx.1, subpolynomial_growth hx.1 hx.2⟩
