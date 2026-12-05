import OMAStatements.S_oeis_a227582

/-!
The harmonic estimates follow the monotone-correction and logarithm-series argument
for A227582 in Adamczewski, *OEIS Open* (arXiv:2608.11941v2). The rational bounds
below are uniform in the residue class. The coefficient proof works directly
with the generating function.
-/

namespace Proof_oeis_a227582

open Filter Topology

private noncomputable def upperCorrection (x : ℝ) : ℝ :=
  1 / (2 * x) - 1 / (12 * x^2) + 1 / (120 * x^4)

private noncomputable def lowerCorrection (x : ℝ) : ℝ :=
  upperCorrection x - (1 / 252) / x^6

private lemma log_step_bounds (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) + lowerCorrection x - lowerCorrection (x + 1) <
        Real.log ((x + 1) / x) ∧
    Real.log ((x + 1) / x) <
        1 / (x + 1) + upperCorrection x - upperCorrection (x + 1) := by
  let t : ℝ := 1 / (2 * x + 1)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hratio : (1 + t) / (1 - t) = (x + 1) / x := by
    rw [div_eq_div_iff (sub_pos.mpr ht1).ne' hx.ne']
    dsimp [t]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div ht0 ht1 4
  have hupp := Real.log_div_le_sum_range_add ht0 ht1 3
  rw [hratio] at hlow hupp
  norm_num [Finset.sum_range_succ] at hlow hupp
  have htail : 1 - t^2 = 4 * x * (x + 1) / (2 * x + 1)^2 := by
    dsimp [t]
    field_simp
    ring
  constructor
  · have hidentity :
        2 * (t + t^3 / 3 + t^5 / 5 + t^7 / 7) -
          (1 / (x + 1) + lowerCorrection x - lowerCorrection (x + 1)) =
        (10612*x^10 + 53060*x^9 + 119322*x^8 + 158928*x^7 + 138774*x^6 +
          82926*x^5 + 34317*x^4 + 9720*x^3 + 1809*x^2 + 200*x + 10) /
          (2520*x^6*(x + 1)^6*(2*x + 1)^7) := by
      unfold lowerCorrection upperCorrection t
      field_simp
      ring
    have hpos : 0 < 2 * (t + t^3 / 3 + t^5 / 5 + t^7 / 7) -
        (1 / (x + 1) + lowerCorrection x - lowerCorrection (x + 1)) := by
      rw [hidentity]
      positivity
    linarith
  · have hidentity :
        1 / (x + 1) + upperCorrection x - upperCorrection (x + 1) -
          2 * (t + t^3 / 3 + t^5 / 5 + t^7 / (1 - t^2)) =
        (40*x^6 + 120*x^5 + 182*x^4 + 164*x^3 + 76*x^2 + 14*x + 1) /
          (120*x^4*(x + 1)^4*(2*x + 1)^5) := by
      rw [htail]
      unfold upperCorrection t
      field_simp
      ring
    have hpos : 0 < 1 / (x + 1) + upperCorrection x - upperCorrection (x + 1) -
        2 * (t + t^3 / 3 + t^5 / 5 + t^7 / (1 - t^2)) := by
      rw [hidentity]
      positivity
    linarith

private noncomputable def harmonicError (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n

private lemma harmonicError_step (n : ℕ) (hn : 0 < n) :
    harmonicError (n + 1) - harmonicError n =
      1 / ((n : ℝ) + 1) - Real.log (((n : ℝ) + 1) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold harmonicError
  rw [harmonic_succ, Real.log_div (by positivity) hn'.ne']
  push_cast
  ring

private lemma corrected_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => harmonicError n - (upperCorrection n - c / (n : ℝ)^6))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hcont : Continuous (fun t : ℝ => -t / 2 + t^2 / 12 - t^4 / 120 + c * t^6) := by
    fun_prop
  have hzero := (hcont.tendsto (0 : ℝ)).comp tendsto_one_div_atTop_nhds_zero_nat
  norm_num at hzero
  have hsum := Real.tendsto_harmonic_sub_log.add hzero
  rw [add_zero] at hsum
  apply hsum.congr
  intro n
  simp only [harmonicError, upperCorrection, Function.comp_def]
  ring

/-- Rational Euler–Maclaurin bounds obtained by monotone corrections to the limit. -/
private lemma harmonic_bounds (n : ℕ) (hn : 1 ≤ n) :
    lowerCorrection n ≤ harmonicError n - Real.eulerMascheroniConstant ∧
      harmonicError n - Real.eulerMascheroniConstant ≤ upperCorrection n := by
  have hu : Monotone (fun k : ℕ => harmonicError (k + 1) - upperCorrection (k + 1)) := by
    apply monotone_nat_of_le_succ
    intro k
    have hb := (log_step_bounds (↑(k + 1) : ℝ) (by positivity)).2
    have he := harmonicError_step (k + 1) (by omega)
    push_cast at hb he ⊢
    linarith
  have hl : Antitone (fun k : ℕ => harmonicError (k + 1) - lowerCorrection (k + 1)) := by
    apply antitone_nat_of_succ_le
    intro k
    have hb := (log_step_bounds (↑(k + 1) : ℝ) (by positivity)).1
    have he := harmonicError_step (k + 1) (by omega)
    push_cast at hb he ⊢
    linarith
  have hlimU :
      Tendsto (fun k : ℕ => harmonicError (k + 1) - upperCorrection (k + 1))
        atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [Function.comp_def] using (corrected_tendsto 0).comp (tendsto_add_atTop_nat 1)
  have hlimL :
      Tendsto (fun k : ℕ => harmonicError (k + 1) - lowerCorrection (k + 1))
        atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [Function.comp_def, lowerCorrection] using
      (corrected_tendsto (1 / 252)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hbL := hl.le_of_tendsto hlimL k
  have hbU := hu.ge_of_tendsto hlimU k
  push_cast
  constructor <;> linarith

private noncomputable def logApprox (x : ℝ) : ℝ :=
  let t := (x - 1) / ((x + 1) * (2 * x - 1))
  2 * (t + t^3 / 3)

private noncomputable def logRemainder (x : ℝ) : ℝ :=
  (x - 1)^5 / (2 * x^2 * (x^2 + x - 1) * ((x + 1) * (2 * x - 1))^3)

private lemma log_bounds (x : ℝ) (hx : 1 ≤ x) :
    logApprox x ≤ Real.log (x^2 + x - 1) - 2 * Real.log x ∧
    Real.log (x^2 + x - 1) - 2 * Real.log x ≤ logApprox x + logRemainder x := by
  have hx0 : 0 < x := by linarith
  have hm : 0 < x^2 + x - 1 := by nlinarith
  let s := (x + 1) * (2 * x - 1)
  have hs : 0 < s := mul_pos (by linarith) (by linarith)
  let t := (x - 1) / s
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hs.le
  have ht1 : t < 1 := (div_lt_one hs).2 (by dsimp [s]; nlinarith)
  have hratio : (1 + t) / (1 - t) = (x^2 + x - 1) / x^2 := by
    rw [div_eq_div_iff (sub_pos.mpr ht1).ne' (by positivity)]
    dsimp [t]
    field_simp [hs.ne']
    dsimp [s]
    ring
  have htail : 2 * (t^5 / (1 - t^2)) = logRemainder x := by
    have hden : 1 - t^2 = 4 * x^2 * (x^2 + x - 1) / s^2 := by
      dsimp [t]
      field_simp [hs.ne']
      dsimp [s]
      ring
    rw [hden]
    unfold logRemainder
    change 2 * (((x - 1) / s)^5 / (4 * x^2 * (x^2 + x - 1) / s^2)) =
      (x - 1)^5 / (2 * x^2 * (x^2 + x - 1) * s^3)
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div ht0 ht1 2
  have hupp := Real.log_div_le_sum_range_add ht0 ht1 2
  rw [hratio, Real.log_div hm.ne' (by positivity), Real.log_pow] at hlow hupp
  norm_num [Finset.sum_range_succ] at hlow hupp
  change 2 * (t + t^3 / 3) ≤ Real.log (x^2 + x - 1) - 2 * Real.log x ∧
    Real.log (x^2 + x - 1) - 2 * Real.log x ≤ 2 * (t + t^3 / 3) + logRemainder x
  constructor <;> linarith

private noncomputable def lowerDenominator (x : ℝ) : ℝ :=
  2 * lowerCorrection x - upperCorrection (x^2 + x - 1) - logApprox x - logRemainder x

private noncomputable def upperDenominator (x : ℝ) : ℝ :=
  let m := x^2 + x - 1
  2 * upperCorrection x - (1 / (2 * m) - 1 / (12 * m^2)) - logApprox x

private noncomputable def denominator (n : ℕ) : ℝ :=
  2 * (harmonic n : ℝ) - (harmonic (n^2 + n - 1) : ℝ) - Real.eulerMascheroniConstant

private lemma denominator_bounds (n : ℕ) (hn : 1 ≤ n) :
    lowerDenominator n ≤ denominator n ∧ denominator n ≤ upperDenominator n := by
  let m := n^2 + n - 1
  have hn2 : 1 ≤ n^2 := Nat.one_le_pow 2 n (by omega)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmcast : (m : ℝ) = (n : ℝ)^2 + n - 1 := by dsimp [m]; push_cast [show 1 ≤ n^2 + n by omega]; rfl
  have hb := harmonic_bounds n hn
  have hbm := harmonic_bounds m hm
  have hlog := log_bounds (n : ℝ) (by exact_mod_cast hn)
  rw [← hmcast] at hlog
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hsmall : 1 / (2 * (m : ℝ)) - 1 / (12 * (m : ℝ)^2) ≤ lowerCorrection m := by
    have hs : (1 : ℝ) ≤ (m : ℝ)^2 := by nlinarith
    unfold lowerCorrection upperCorrection
    field_simp
    nlinarith [mul_nonneg (pow_nonneg hm0.le 4) (sub_nonneg.mpr hs)]
  constructor
  · unfold lowerDenominator denominator harmonicError at *
    rw [← hmcast]
    change _ ≤ 2 * (harmonic n : ℝ) - (harmonic m : ℝ) - Real.eulerMascheroniConstant
    linarith [hb.1, hbm.2, hlog.2]
  · unfold upperDenominator denominator harmonicError at *
    dsimp only
    rw [← hmcast]
    change 2 * (harmonic n : ℝ) - (harmonic m : ℝ) - Real.eulerMascheroniConstant ≤ _
    linarith [hb.2, hbm.1, hlog.1]

private noncomputable def leadingTerm (x : ℝ) : ℝ := (6 * x^2 + 6 * x) / 5

/-- Clearing denominators after shifting by one gives polynomials with positive coefficients. -/
private lemma rational_bounds (x : ℝ) (hx : 1 ≤ x) :
    1 < leadingTerm x * lowerDenominator x ∧
    (leadingTerm x - 1 / 5) * upperDenominator x < 1 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ x = 1 + t := ⟨x - 1, by linarith, by ring⟩
  have hm : (1 + t)^2 + (1 + t) - 1 = t^2 + 3*t + 1 := by ring
  have h₁ : 0 < (1 + t : ℝ) := by positivity
  have h₂ : 0 < (t + 2 : ℝ) := by positivity
  have h₃ : 0 < (2*t + 1 : ℝ) := by positivity
  have h₄ : 0 < t^2 + 3*t + 1 := by positivity
  constructor
  · rw [← sub_pos]
    have he :
        leadingTerm (1 + t) * lowerDenominator (1 + t) - 1 =
        (8 + 996*t + 15302*t^2 + 115115*t^3 + 539334*t^4 + 1729919*t^5 +
          3970228*t^6 + 6658089*t^7 + 8231758*t^8 + 7519367*t^9 +
          5066430*t^10 + 2509178*t^11 + 909860*t^12 + 240144*t^13 +
          45116*t^14 + 5544*t^15 + 336*t^16) /
        (2100 * (1 + t)^5 * (t + 2)^2 * (2*t + 1)^3 * (t^2 + 3*t + 1)^4) := by
      unfold leadingTerm lowerDenominator lowerCorrection upperCorrection logApprox logRemainder
      dsimp only
      simp only [hm, show 1 + t + 1 = t + 2 by ring, show 2 * (1 + t) - 1 = 2*t + 1 by ring]
      field_simp
      ring
    rw [he]
    positivity
  · rw [← sub_pos]
    have he :
        1 - (leadingTerm (1 + t) - 1 / 5) * upperDenominator (1 + t) =
        (112 + 2088*t + 16156*t^2 + 70634*t^3 + 196886*t^4 + 370567*t^5 +
          483394*t^6 + 439942*t^7 + 276966*t^8 + 117664*t^9 + 32096*t^10 +
          5068*t^11 + 352*t^12) /
        (300 * (1 + t)^4 * (t + 2)^3 * (2*t + 1)^3 * (t^2 + 3*t + 1)^2) := by
      unfold leadingTerm upperDenominator upperCorrection logApprox
      dsimp only
      simp only [hm, show 1 + t + 1 = t + 2 by ring, show 2 * (1 + t) - 1 = 2*t + 1 by ring]
      field_simp
      ring
    rw [he]
    positivity

private def closed (n : ℕ) : ℕ := (6 * n^2 + 6 * n - 1) / 5

private lemma floor_eq_closed (n : ℕ) (hn : 1 ≤ n) :
    ⌊1 / denominator n⌋ = (closed n : ℤ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < leadingTerm n := by
    unfold leadingTerm
    positivity
  have hpos' : 0 < leadingTerm n - 1 / 5 := by
    unfold leadingTerm
    nlinarith
  have hd := denominator_bounds n hn
  have hr := rational_bounds (n : ℝ) hn'
  have hlo := hr.1.trans_le (mul_le_mul_of_nonneg_left hd.1 hpos.le)
  have hhi := (mul_le_mul_of_nonneg_left hd.2 hpos'.le).trans_lt hr.2
  have hp : 0 < denominator n := by
    by_contra! h
    exact (lt_irrefl (1 : ℝ)) (hlo.trans_le
      ((mul_nonpos_of_nonneg_of_nonpos hpos.le h).trans (by norm_num)))
  have hk₁ : 5 * closed n ≤ 6 * n^2 + 6 * n - 1 := by unfold closed; omega
  have hk₂ : 6 * n^2 + 6 * n ≤ 5 * (closed n + 1) := by unfold closed; omega
  have hc₁ : (↑(5 * closed n) : ℝ) ≤ (↑(6 * n^2 + 6 * n - 1 : ℕ) : ℝ) := by exact_mod_cast hk₁
  have hc₂ : (↑(6 * n^2 + 6 * n : ℕ) : ℝ) ≤ (↑(5 * (closed n + 1)) : ℝ) := by exact_mod_cast hk₂
  push_cast [show 1 ≤ 6 * n^2 + 6 * n by omega] at hc₁ hc₂
  have hklo : (closed n : ℝ) ≤ leadingTerm n - 1 / 5 := by
    unfold leadingTerm
    linarith
  have hkhi : leadingTerm n ≤ (closed n : ℝ) + 1 := by
    unfold leadingTerm
    linarith
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨hklo.trans ((lt_div_iff₀ hp).2 hhi).le,
    ((div_lt_iff₀ hp).2 hlo).trans_le hkhi⟩

private lemma closed_add_five (n : ℕ) (hn : 1 ≤ n) :
    closed (n + 5) = closed n + 12 * n + 36 := by
  have he : 6 * (n + 5)^2 + 6 * (n + 5) = 6 * n^2 + 6 * n + 5 * (12 * n + 36) := by ring
  unfold closed
  rw [he]
  omega

open PowerSeries

private noncomputable def closedSeries : PowerSeries ℚ :=
  PowerSeries.mk fun m => (closed (m + 1) : ℚ)

private noncomputable def generatingDenominator : PowerSeries ℚ :=
  1 - 2 * X + X^2 - X^5 + 2 * X^6 - X^7

private noncomputable def generatingNumerator : PowerSeries ℚ :=
  2 + 3 * X + 2 * X^2 + 2 * X^3 + 3 * X^4 + X^5 - X^6

private lemma generating_product : closedSeries * generatingDenominator = generatingNumerator := by
  have hden : closedSeries * generatingDenominator =
      closedSeries - C 2 * (closedSeries * X^1) + closedSeries * X^2
      - closedSeries * X^5 + C 2 * (closedSeries * X^6) - closedSeries * X^7 := by
    simp [generatingDenominator, map_ofNat]
    ring
  have hnum : generatingNumerator =
      C 2 + C 3 * X^1 + C 2 * X^2 + C 2 * X^3 + C 3 * X^4 + X^5 - X^6 := by
    simp [generatingNumerator, map_ofNat]
  apply PowerSeries.ext
  intro m
  rw [hden, hnum]
  simp only [map_add, map_sub, coeff_C_mul, coeff_C,
    coeff_X_pow, coeff_mul_X_pow', closedSeries, coeff_mk]
  by_cases hm : m < 7
  · interval_cases m <;> norm_num [closed]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 7 := ⟨m - 7, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    rw [show k + 7 - 1 + 1 = (k + 2) + 5 by omega,
      show k + 7 - 2 + 1 = (k + 1) + 5 by omega,
      show k + 7 - 5 + 1 = k + 3 by omega,
      show k + 7 - 6 + 1 = k + 2 by omega,
      show k + 7 - 7 + 1 = k + 1 by omega,
      show k + 7 + 1 = (k + 3) + 5 by omega,
      closed_add_five (k + 3) (by omega), closed_add_five (k + 2) (by omega),
      closed_add_five (k + 1) (by omega)]
    push_cast
    ring

private lemma coeff_eq_closed (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a227582.a n = (closed n : ℚ) := by
  have hconst : constantCoeff generatingDenominator ≠ 0 := by
    norm_num [generatingDenominator]
  have hgf : OMA.S_oeis_a227582.gf = closedSeries := by
    change generatingNumerator * generatingDenominator⁻¹ = closedSeries
    rw [← generating_product, mul_assoc, PowerSeries.mul_inv_cancel _ hconst, mul_one]
  simp [OMA.S_oeis_a227582.a, hgf, closedSeries, Nat.sub_add_cancel hn]

end Proof_oeis_a227582

theorem OMA.solution : type_of% @OMA.S_oeis_a227582.main := by
  intro n hn
  rw [Proof_oeis_a227582.coeff_eq_closed n hn]
  change (⌊1 / Proof_oeis_a227582.denominator n⌋ : ℚ) = _
  rw [Proof_oeis_a227582.floor_eq_closed n hn]
  norm_cast
