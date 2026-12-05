import OMAStatements.S_oeis_a051037

/-!
Centering each exponent by one half turns the stated approximation into a pure
cubic. The Laplace transform of the centered lattice count has a positive
quadratic correction in its normalized denominator, contradicting the
sublinear error implied by the conjecture.
-/

open scoped BigOperators

namespace A051037

def Smooth (m : ℕ) : Prop := 0 < m ∧ ∀ p ∈ m.primeFactors, p ≤ 5

instance (m : ℕ) : Decidable (Smooth m) := by unfold Smooth; infer_instance

def smoothNumbers (n : ℕ) : Finset ℕ := (Finset.range n).filter Smooth

def encode (q : ℕ × ℕ × ℕ) : ℕ :=
  2^q.1 * 3^q.2.1 * 5^q.2.2

def decode (m : ℕ) : ℕ × ℕ × ℕ :=
  (m.factorization 2, m.factorization 3, m.factorization 5)

theorem encode_pos (q : ℕ × ℕ × ℕ) : 0 < encode q := by
  unfold encode
  positivity

theorem decode_encode (q : ℕ × ℕ × ℕ) : decode (encode q) = q := by
  rcases q with ⟨i,j,k⟩
  have hp₂ : Nat.Prime 2 := by decide
  have hp₃ : Nat.Prime 3 := by decide
  have hp₅ : Nat.Prime 5 := by decide
  have hp (p : ℕ) :
      (encode (i,j,k)).factorization p =
        ((Finsupp.single 2 i + Finsupp.single 3 j + Finsupp.single 5 k : ℕ →₀ ℕ) p) := by
    simp only [encode]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      hp₂.factorization_pow, hp₃.factorization_pow, hp₅.factorization_pow]
  simp [decode, hp]

theorem encode_smooth (q : ℕ × ℕ × ℕ) : Smooth (encode q) := by
  refine ⟨encode_pos q, fun p hp => ?_⟩
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  simp only [encode, hprime.dvd_mul] at hdvd
  rcases hdvd with (hp | hp) | hp
  · exact (Nat.le_of_dvd (by decide : 0 < 2) (hprime.dvd_of_dvd_pow hp)).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 3) (hprime.dvd_of_dvd_pow hp)).trans (by decide)
  · exact Nat.le_of_dvd (by decide) (hprime.dvd_of_dvd_pow hp)

theorem encode_decode {m : ℕ} (hm : Smooth m) : encode (decode m) = m := by
  have hsub : m.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have hle := hm.2 p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp₂ := hprime.two_le
    have hp₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hprime
    simp
    omega
  have hprod := Finset.prod_subset hsub (f := fun p => p ^ m.factorization p) fun p _ h => by
    have hzero : m.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by simpa only [Nat.support_factorization] using h)
    rw [hzero, pow_zero]
  have hfac := Nat.prod_factorization_pow_eq_self hm.1.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors, hprod] at hfac
  simpa [encode, decode, mul_assoc] using hfac

noncomputable def logTwo : ℝ := Real.log 2
noncomputable def logThree : ℝ := Real.log 3
noncomputable def logFive : ℝ := Real.log 5

theorem logTwo_pos : 0 < logTwo := Real.log_pos (by norm_num)
theorem logThree_pos : 0 < logThree := Real.log_pos (by norm_num)
theorem logFive_pos : 0 < logFive := Real.log_pos (by norm_num)

noncomputable def center : ℝ := (logTwo + logThree + logFive) / 2

theorem center_pos : 0 < center := by
  unfold center
  linarith [logTwo_pos, logThree_pos, logFive_pos]

theorem log_sqrt_thirty : Real.log (Real.sqrt 30) = center := by
  rw [Real.log_sqrt (by norm_num)]
  have h : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = (2 * 3) * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h]
  rfl

noncomputable def weight (q : ℕ × ℕ × ℕ) : ℝ :=
  Real.log (encode q) + center

theorem weight_eq (q : ℕ × ℕ × ℕ) :
    weight q = (q.1 + 1 / 2 : ℝ) * logTwo +
      (q.2.1 + 1 / 2 : ℝ) * logThree + (q.2.2 + 1 / 2 : ℝ) * logFive := by
  unfold weight encode center logTwo logThree logFive
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  ring

theorem weight_pos (q : ℕ × ℕ × ℕ) : 0 < weight q := by
  have h : (1 : ℝ) ≤ (encode q : ℝ) := by exact_mod_cast encode_pos q
  unfold weight
  linarith [center_pos, Real.log_nonneg h]

noncomputable def cutoff (t : ℝ) : ℕ := ⌊Real.exp (t - center)⌋₊ + 1

noncomputable def exponentSet (t : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (smoothNumbers (cutoff t)).image decode

theorem mem_exponentSet (q : ℕ × ℕ × ℕ) (t : ℝ) :
    q ∈ exponentSet t ↔ weight q ≤ t := by
  have hcut : encode q < cutoff t ↔ weight q ≤ t := by
    unfold cutoff weight
    rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.exp_pos _).le,
      ← Real.log_le_iff_le_exp (show (0 : ℝ) < (encode q : ℝ) by exact_mod_cast encode_pos q)]
    constructor <;> intro h <;> linarith
  constructor
  · intro hm
    change q ∈ (smoothNumbers (cutoff t)).image decode at hm
    obtain ⟨m, hmSource, hmEq⟩ := Finset.mem_image.mp hm
    change m ∈ (Finset.range (cutoff t)).filter Smooth at hmSource
    obtain ⟨hmCut, hmSmooth⟩ := Finset.mem_filter.mp hmSource
    apply hcut.mp
    rw [← hmEq, encode_decode hmSmooth]
    exact Finset.mem_range.mp hmCut
  · intro h
    refine Finset.mem_image.mpr ⟨encode q, ?_, decode_encode q⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcut.mpr h), encode_smooth q⟩

noncomputable def centeredCount (t : ℝ) : ℝ := (exponentSet t).card

theorem centeredCount_eq (t : ℝ) :
    centeredCount t = ((smoothNumbers (cutoff t)).card : ℝ) := by
  unfold centeredCount exponentSet
  rw [Finset.card_image_of_injOn]
  intro m hm n hn h
  exact (encode_decode (Finset.mem_filter.mp hm).2).symm.trans
    ((congrArg encode h).trans (encode_decode (Finset.mem_filter.mp hn).2))

theorem centeredCount_mono : Monotone centeredCount := by
  intro s t h
  unfold centeredCount
  exact_mod_cast Finset.card_le_card
    (fun q hq => (mem_exponentSet q t).2 (((mem_exponentSet q s).1 hq).trans h))

end A051037

open Filter
open scoped Topology

namespace A051037

noncomputable def volumeDenominator : ℝ := 6 * logTwo * logThree * logFive

theorem volumeDenominator_pos : 0 < volumeDenominator := by
  unfold volumeDenominator
  exact mul_pos (mul_pos (mul_pos (by norm_num) logTwo_pos) logThree_pos) logFive_pos

noncomputable def cubic (t : ℝ) : ℝ := t^3 / volumeDenominator

noncomputable def approximation (n : ℕ) : ℝ :=
  (Real.log ((n : ℝ) * Real.sqrt 30))^3 / volumeDenominator

private theorem cutoff_pos (t : ℝ) : 0 < cutoff t := by
  unfold cutoff
  omega

private theorem log_cutoff_bounds (t : ℝ) :
    t - center ≤ Real.log (cutoff t : ℝ) ∧
      Real.log (cutoff t : ℝ) ≤ t - center + Real.exp (center - t) := by
  let v := t - center
  have hn : 0 < (cutoff t : ℝ) := by exact_mod_cast cutoff_pos t
  have hv := Real.exp_pos v
  have hlo : Real.exp v ≤ (cutoff t : ℝ) := by
    unfold cutoff
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hup : (cutoff t : ℝ) ≤ Real.exp v + 1 := by
    unfold cutoff
    push_cast
    exact add_le_add_left (Nat.floor_le hv.le) 1
  constructor
  · have h := Real.log_le_log hv hlo
    rwa [Real.log_exp] at h
  · have he : Real.exp v + 1 = Real.exp v * (1 + Real.exp (-v)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlog := Real.log_le_log hn hup
    rw [he, Real.log_mul hv.ne' (by positivity), Real.log_exp] at hlog
    have hunit : Real.log (1 + Real.exp (-v)) ≤ Real.exp (-v) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-v))
      linarith
    have hneg : -v = center - t := by dsimp [v]; ring
    simpa only [hneg] using hlog.trans (add_le_add_right hunit v)

private theorem shifted_log (t : ℝ) :
    Real.log ((cutoff t : ℝ) * Real.sqrt 30) = Real.log (cutoff t : ℝ) + center := by
  have hn : 0 < (cutoff t : ℝ) := by exact_mod_cast cutoff_pos t
  rw [Real.log_mul hn.ne' (by positivity), log_sqrt_thirty]

private theorem rounding_bound {t : ℝ} (ht : center ≤ t) :
    |approximation (cutoff t) - cubic t| ≤
      3 * (t+1)^2 * Real.exp (center - t) / volumeDenominator := by
  let d := Real.log ((cutoff t : ℝ) * Real.sqrt 30)
  have hd := log_cutoff_bounds t
  have hlo : t ≤ d := by dsimp [d]; rw [shifted_log]; linarith [hd.1]
  have he₁ : Real.exp (center - t) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht)
  have hup : d ≤ t + 1 := by dsimp [d]; rw [shifted_log]; linarith [hd.2]
  have hD : d - t ≤ Real.exp (center-t) := by dsimp [d]; rw [shifted_log]; linarith [hd.2]
  have ht₀ : 0 ≤ t := center_pos.le.trans ht
  have hd₀ : 0 ≤ d := ht₀.trans hlo
  have hq : d^2 + d*t + t^2 ≤ 3 * (t+1)^2 := by
    have h1 := pow_le_pow_left₀ hd₀ hup 2
    have h2 := mul_le_mul hup (show t ≤ t+1 by linarith) ht₀ (by positivity)
    have h3 := pow_le_pow_left₀ ht₀ (show t ≤ t+1 by linarith) 2
    nlinarith
  have hnonneg : 0 ≤ d^3 - t^3 := sub_nonneg.mpr (pow_le_pow_left₀ ht₀ hlo 3)
  change |d^3 / volumeDenominator - t^3 / volumeDenominator| ≤ _
  rw [← sub_div, abs_of_nonneg (div_nonneg hnonneg volumeDenominator_pos.le)]
  apply div_le_div_of_nonneg_right _ volumeDenominator_pos.le
  calc
    d^3 - t^3 = (d-t) * (d^2 + d*t + t^2) := by ring
    _ ≤ Real.exp (center-t) * (3 * (t+1)^2) := mul_le_mul hD hq (by positivity) (by positivity)
    _ = _ := by ring

private theorem rounding_eventually :
    ∀ᶠ t : ℝ in atTop, |approximation (cutoff t) - cubic t| ≤ 1 := by
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hshift
  have hc : Tendsto (fun _ : ℝ => 3 * Real.exp (center+1) / volumeDenominator) atTop
      (𝓝 (3 * Real.exp (center+1) / volumeDenominator)) := tendsto_const_nhds
  have h1 := hc.mul h0
  have hlim : Tendsto (fun t : ℝ => 3 * (t+1)^2 * Real.exp (center-t) /
      volumeDenominator) atTop (𝓝 0) := by
    simp only [mul_zero] at h1
    refine h1.congr fun t => ?_
    change (3 * Real.exp (center+1) / volumeDenominator) *
      ((t+1)^2 * Real.exp (-(t+1))) = _
    have he : Real.exp (center-t) = Real.exp (center+1) * Real.exp (-(t+1)) := by
      rw [show center-t = (center+1) + -(t+1) by ring, Real.exp_add]
    rw [he]
    ring
  filter_upwards [eventually_ge_atTop center, hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with t ht hb
  exact (rounding_bound ht).trans hb

theorem sublinear_count_error {C : ℝ} (h : ∀ n : ℕ, 3 ≤ n →
    |((smoothNumbers n).card : ℝ) - approximation n| ≤ C * Real.log (Real.log n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |centeredCount t - cubic t| ≤ B + ε*t := by
  let Cpos := max C 0
  let δ := ε / (2 * (Cpos+1))
  have hC₀ : 0 ≤ Cpos := le_max_right _ _
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hshift).bound hδ
  have hev : ∀ᶠ t : ℝ in atTop, |centeredCount t - cubic t| ≤ 1 + ε*t := by
    filter_upwards [hlog, rounding_eventually, eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (center+1), eventually_ge_atTop (center+Real.log 3)]
      with t hlog hround ht₁ htc ht₃
    have ht₀ : 0 ≤ t := by linarith
    have hn : 3 ≤ cutoff t := by
      unfold cutoff
      have h₃ : (3 : ℝ) ≤ Real.exp (t - center) :=
        (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith)
      have : 3 ≤ ⌊Real.exp (t - center)⌋₊ := Nat.le_floor (by simpa using h₃)
      omega
    have hb := log_cutoff_bounds t
    have hl₁ : 1 ≤ Real.log (cutoff t : ℝ) := by linarith [hb.1]
    have htC : center ≤ t := by linarith
    have he₁ := Real.exp_le_one_iff.mpr (sub_nonpos.mpr htC)
    have hla : Real.log (cutoff t : ℝ) ≤ t+1 := by linarith [hb.2, center_pos]
    have hll : 0 ≤ Real.log (Real.log (cutoff t : ℝ)) := Real.log_nonneg hl₁
    have hlb := Real.log_le_log (by linarith : 0 < Real.log (cutoff t : ℝ)) hla
    have hLogBound : Real.log (t+1) ≤ δ * (t+1) := by
      change ‖Real.log (t+1)‖ ≤ δ * ‖t+1‖ at hlog
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg
        (show 1 ≤ t+1 by linarith)), abs_of_nonneg (show 0 ≤ t+1 by linarith)] using hlog
    have hCdelta : Cpos * δ ≤ ε/2 := by
      dsimp only [δ]
      rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2 * (Cpos+1) by positivity)]
      nlinarith
    have hEstimate : C * Real.log (Real.log (cutoff t : ℝ)) ≤ ε*t := by
      calc
        _ ≤ Cpos * Real.log (Real.log (cutoff t : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hll
        _ ≤ Cpos * (δ * (t+1)) :=
          mul_le_mul_of_nonneg_left (hlb.trans hLogBound) hC₀
        _ = (Cpos * δ) * (t+1) := by ring
        _ ≤ (ε/2) * (t+1) := mul_le_mul_of_nonneg_right hCdelta (by positivity)
        _ ≤ ε*t := by nlinarith [mul_le_mul_of_nonneg_left ht₁ hε.le]
    rw [centeredCount_eq]
    calc
      _ ≤ |((smoothNumbers (cutoff t)).card : ℝ) - approximation (cutoff t)| +
          |approximation (cutoff t) - cubic t| := abs_sub_le _ _ _
      _ ≤ ε*t + 1 := add_le_add ((h _ hn).trans hEstimate) hround
      _ = _ := by ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  let Tpos := max T 0
  have hT₀ : 0 ≤ Tpos := le_max_right _ _
  have hcnt (t : ℝ) : 0 ≤ centeredCount t := by unfold centeredCount; positivity
  have hcub (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cubic t := by
    unfold cubic
    exact div_nonneg (pow_nonneg ht 3) volumeDenominator_pos.le
  refine ⟨centeredCount Tpos + cubic Tpos + 1, by linarith [hcnt Tpos, hcub Tpos hT₀], ?_⟩
  intro t ht
  by_cases htT : Tpos ≤ t
  · have h' := hT _ ((le_max_left _ _).trans htT)
    linarith [hcnt Tpos, hcub Tpos hT₀]
  · have hMono := centeredCount_mono (le_of_not_ge htT)
    have hCub : cubic t ≤ cubic Tpos := by
      unfold cubic
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht (le_of_not_ge htT) 3)
        volumeDenominator_pos.le
    apply abs_le.mpr
    constructor <;> linarith [hcnt t, hcub t ht, mul_nonneg hε.le ht]

end A051037

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace A051037

noncomputable def laplace (u : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-(u*t)) * F t

noncomputable def expDifference (a u : ℝ) : ℝ :=
  Real.exp (a*u/2) - Real.exp (-(a*u/2))

theorem expDifference_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    0 < expDifference a u := by
  unfold expDifference
  apply sub_pos.mpr
  apply Real.exp_lt_exp.mpr
  have h : 0 < a*u := mul_pos ha hu
  linarith

private theorem geometric_exp {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasSum (fun i : ℕ => Real.exp (-(u*((i+1/2 : ℝ)*a)))) (1 / expDifference a u) := by
  let w := a*u/2
  let r := Real.exp (-(a*u))
  let b := Real.exp (-w)
  have hw : 0 < w := by dsimp [w]; positivity
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hu))
  have hd : expDifference a u > 0 := expDifference_pos ha hu
  have h1 : b * Real.exp w = 1 := by
    rw [show b = Real.exp (-w) from rfl, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : b*b = r := by
    change Real.exp (-w) * Real.exp (-w) = Real.exp (-(a*u))
    rw [← Real.exp_add]
    congr 1
    dsimp [w]
    ring
  have he : 1-r = b * expDifference a u := by
    change 1-r = b * (Real.exp w-b)
    rw [mul_sub, h1, h2]
  have hseries := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left b
  have hsum : b * (1-r)⁻¹ = 1 / expDifference a u := by
    rw [he]
    have hb : b ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hb, hd.ne']
  rw [hsum] at hseries
  have hf : (fun i : ℕ => Real.exp (-(u*((i+1/2 : ℝ)*a)))) =
      (fun i : ℕ => b * r^i) := by
    funext i
    change _ = Real.exp (-w) * Real.exp (-(a*u))^i
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    dsimp [w]
    ring
  rw [hf]
  exact hseries

private theorem geometric_weight {u : ℝ} (hu : 0 < u) :
    HasSum (fun q : ℕ × ℕ × ℕ => Real.exp (-(u*weight q)))
      ((1 / expDifference logTwo u) *
        ((1 / expDifference logThree u) * (1 / expDifference logFive u))) := by
  have hA := geometric_exp logTwo_pos hu
  have hB := geometric_exp logThree_pos hu
  have hC := geometric_exp logFive_pos hu
  have hBC := hB.mul hC (hB.summable.mul_of_nonneg hC.summable
    (fun i => (Real.exp_pos _).le) (fun i => (Real.exp_pos _).le))
  have h := hA.mul hBC (hA.summable.mul_of_nonneg hBC.summable
    (fun i => (Real.exp_pos _).le) (fun i => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hf : (fun q : ℕ × ℕ × ℕ => Real.exp (-(u*weight q))) =
      (fun q : ℕ × ℕ × ℕ =>
        Real.exp (-(u*((q.1+1/2 : ℝ)*logTwo))) *
          (Real.exp (-(u*((q.2.1+1/2 : ℝ)*logThree))) *
            Real.exp (-(u*((q.2.2+1/2 : ℝ)*logFive))))) := by
    funext q
    simp only [weight_eq, ← Real.exp_add]
    congr 1
    ring
  rw [hf]
  exact h

private noncomputable def window (u : ℝ) (q : ℕ × ℕ × ℕ) (t : ℝ) : ℝ :=
  (Ici (weight q)).indicator (fun x => Real.exp (-(u*x))) t

private theorem window_nonneg (u : ℝ) (q : ℕ × ℕ × ℕ) (t : ℝ) : 0 ≤ window u q t :=
  indicator_nonneg (fun x _ => (Real.exp_pos (-(u*x))).le) t

private theorem window_integrable {u : ℝ} (hu : 0 < u) (q : ℕ × ℕ × ℕ) :
    IntegrableOn (window u q) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-(u*t))) (Ici (weight q)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hu) (weight q)
  exact ((integrable_indicator_iff measurableSet_Ici).2 h).mono_measure
    Measure.restrict_le_self

private theorem integral_window {u : ℝ} (hu : 0 < u) (q : ℕ × ℕ × ℕ) :
    (∫ t in Ioi 0, window u q t) = Real.exp (-(u*weight q)) / u := by
  have hset : Ici (weight q) ∩ Ioi (0 : ℝ) = Ici (weight q) := by
    apply inter_eq_left.mpr
    intro x hx
    exact (weight_pos q).trans_le hx
  unfold window
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    hset, integral_Ici_eq_integral_Ioi]
  rw [show (fun t : ℝ => Real.exp (-(u*t))) = (fun t : ℝ => Real.exp ((-u)*t)) by
    ext t
    rw [neg_mul]]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hu)]
  simp [neg_mul]

private theorem count_eq_tsum_window (u t : ℝ) :
    Real.exp (-(u*t)) * centeredCount t = ∑' q : ℕ × ℕ × ℕ, window u q t := by
  classical
  have hout (q : ℕ × ℕ × ℕ) (hq : q ∉ exponentSet t) : window u q t = 0 :=
    indicator_of_notMem (fun h => hq ((mem_exponentSet q t).2 h)) _
  rw [tsum_eq_sum (s := exponentSet t) hout]
  have hin (q : ℕ × ℕ × ℕ) (hq : q ∈ exponentSet t) :
      window u q t = Real.exp (-(u*t)) :=
    indicator_of_mem ((mem_exponentSet q t).1 hq) _
  rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
  unfold centeredCount
  ring

theorem laplace_count {u : ℝ} (hu : 0 < u) :
    laplace u centeredCount =
      1 / (u * expDifference logTwo u * expDifference logThree u * expDifference logFive u) := by
  have hgeom := (geometric_weight hu).div_const u
  have hI : Summable (fun q : ℕ × ℕ × ℕ =>
      ∫ t in Ioi 0, ‖window u q t‖) := by
    simpa only [Real.norm_of_nonneg (window_nonneg _ _ _), integral_window hu] using hgeom.summable
  unfold laplace
  simp_rw [count_eq_tsum_window]
  rw [← integral_tsum_of_summable_integral_norm (window_integrable hu) hI]
  simp_rw [integral_window hu]
  rw [hgeom.tsum_eq]
  field_simp [hu.ne', (expDifference_pos logTwo_pos hu).ne',
    (expDifference_pos logThree_pos hu).ne', (expDifference_pos logFive_pos hu).ne']

private theorem exponential_moment {u : ℝ} (hu : 0 < u) (m : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ m * Real.exp (-(u*t))) = (m.factorial : ℝ) / u ^ (m+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((m+1 : ℕ) : ℝ))
    (by positivity) hu
  have hGamma : Real.Gamma ((m+1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  simp only [show ((m+1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    Real.rpow_natCast, hGamma, div_pow, one_pow,
    one_div_mul_eq_div] at h
  exact h

private theorem integrable_exponential_moment {u : ℝ} (hu : 0 < u) (m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(u*t))) (Ioi 0) := by
  by_contra! hi
  have hz := integral_undef hi
  rw [exponential_moment hu m] at hz
  exact (ne_of_gt (by positivity : (0 : ℝ) < (m.factorial : ℝ) / u^(m+1))) hz

theorem laplace_cubic {u : ℝ} (hu : 0 < u) :
    laplace u cubic = 1 / (logTwo * logThree * logFive * u^4) := by
  unfold laplace cubic
  have hpoint : ∀ t : ℝ,
      Real.exp (-(u*t)) * (t^3 / volumeDenominator) =
        (t^3 * Real.exp (-(u*t))) / volumeDenominator := by intro t; ring
  simp_rw [hpoint]
  rw [integral_div, exponential_moment hu 3]
  norm_num [volumeDenominator]
  field_simp [hu.ne', logTwo_pos.ne', logThree_pos.ne', logFive_pos.ne']

noncomputable def scaledLaplaceError (u : ℝ) : ℝ :=
  u^2 * (laplace u centeredCount - laplace u cubic)

theorem scaledLaplaceError_bound {B ε u : ℝ} (hu : 0 < u)
    (h : ∀ t : ℝ, 0 ≤ t → |centeredCount t - cubic t| ≤ B + ε*t) :
    |scaledLaplaceError u| ≤ B*u + ε := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let w (t : ℝ) := Real.exp (-(u*t))
  have h0 : Integrable w μ := by
    simpa [w, μ, IntegrableOn] using integrable_exponential_moment hu 0
  have h1 : Integrable (fun t : ℝ => t*w t) μ := by
    simpa [w, μ, IntegrableOn] using integrable_exponential_moment hu 1
  let upper (t : ℝ) := B * w t + ε * (t * w t)
  have hUpper : Integrable upper μ := (h0.const_mul B).add (h1.const_mul ε)
  have hpoint : ∀ᵐ t ∂μ, ‖w t * (centeredCount t - cubic t)‖ ≤ upper t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hw : 0 ≤ w t := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ w t * (B + ε*t) := mul_le_mul_of_nonneg_left (h t ht.le) hw
      _ = _ := by dsimp [upper]; ring
  have hc : Integrable (fun t : ℝ => w t * centeredCount t) μ := by
    by_contra! hno
    have hz := integral_undef hno
    change laplace u centeredCount = 0 at hz
    rw [laplace_count hu] at hz
    have ha := expDifference_pos logTwo_pos hu
    have hb := expDifference_pos logThree_pos hu
    have hd := expDifference_pos logFive_pos hu
    exact (ne_of_gt (by positivity : (0 : ℝ) <
      1 / (u * expDifference logTwo u * expDifference logThree u * expDifference logFive u))) hz
  have hp : Integrable (fun t : ℝ => w t * cubic t) μ := by
    have hi := (integrable_exponential_moment hu 3).div_const volumeDenominator
    convert hi using 1
    ext t
    dsimp [w, cubic]
    ring
  have hSubtract :
      laplace u centeredCount - laplace u cubic =
      ∫ t, w t * (centeredCount t - cubic t) ∂μ := by
    unfold laplace
    change (∫ t, w t * centeredCount t ∂μ) - (∫ t, w t * cubic t ∂μ) = _
    rw [← integral_sub hc hp]
    simp_rw [mul_sub]
  have hm0 : (∫ t, w t ∂μ) = 1 / u := by
    simpa [w, μ] using exponential_moment hu 0
  have hm1 : (∫ t : ℝ, t * w t ∂μ) = 1 / u^2 := by
    simpa [w, μ] using exponential_moment hu 1
  have hEval : (∫ t, upper t ∂μ) = B/u + ε/u^2 := by
    dsimp only [upper]
    rw [integral_add (h0.const_mul B) (h1.const_mul ε), integral_const_mul,
      integral_const_mul, hm0, hm1]
    ring
  have hAbs := norm_integral_le_of_norm_le hUpper hpoint
  rw [Real.norm_eq_abs, ← hSubtract, hEval] at hAbs
  unfold scaledLaplaceError
  rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
  calc
    _ ≤ u^2 * (B/u + ε/u^2) := mul_le_mul_of_nonneg_left hAbs (sq_nonneg u)
    _ = B*u + ε := by field_simp [hu.ne']

theorem scaledLaplaceError_zero {C : ℝ} (h : ∀ n : ℕ, 3 ≤ n →
    |((smoothNumbers n).card : ℝ) - approximation n| ≤ C * Real.log (Real.log n)) :
    Tendsto scaledLaplaceError (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B, _, hB⟩ := sublinear_count_error h (half_pos hε)
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => B*t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => B) (𝓝[>] 0) (𝓝 B)).mul hId)
  filter_upwards [hlim.eventually_lt_const (half_pos hε),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu hpos
  rw [Real.dist_eq, sub_zero]
  have hbound := scaledLaplaceError_bound hpos hB
  linarith

end A051037

open Filter Topology Asymptotics

namespace A051037

private theorem scaled_exp_remainder (k : ℝ) :
    (fun u : ℝ => Real.exp (k*u) -
      (1 + k*u + (k*u)^2/2 + (k*u)^3/6)) =o[𝓝 0] (fun u => u^3) := by
  have tend : Tendsto (fun u : ℝ => k*u) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds (x := k) (f := 𝓝 (0:ℝ))).mul tendsto_id
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 3).comp_tendsto tend
  have bound : (fun u : ℝ => (k*u)^3) =O[𝓝 0] (fun u => u^3) :=
    ((isBigO_refl (fun u : ℝ => u^3) (𝓝 0)).const_mul_left (k^3)).congr_left
      (fun u => (mul_pow k u 3).symm)
  exact (h.trans_isBigO bound).congr_left (fun u => by
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num)

theorem symmetric_exp_remainder (a : ℝ) :
    (fun u : ℝ => Real.exp (a*u/2) - Real.exp (-(a*u/2)) -
      a*u - (a^3/24)*u^3) =o[𝓝 0] (fun u => u^3) := by
  refine ((scaled_exp_remainder (a/2)).sub (scaled_exp_remainder (-a/2))).congr_left ?_
  intro u
  rw [show a/2*u = a*u/2 by ring, show -a/2*u = -(a*u/2) by ring]
  ring

noncomputable def normalizedExp (a u : ℝ) : ℝ :=
  (Real.exp (a*u/2) - Real.exp (-(a*u/2))) / (a*u)

theorem normalized_exp_second (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun u : ℝ => (normalizedExp a u - 1) / u^2)
      (𝓝[>] 0) (𝓝 (a^2/24)) := by
  have h := (symmetric_exp_remainder a).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hh := (tendsto_const_nhds (x := a^2/24)).add
    ((tendsto_const_nhds (x := a⁻¹)).mul h)
  have hh' : Tendsto (fun u => a^2/24 + a⁻¹ *
      ((Real.exp (a*u/2) - Real.exp (-(a*u/2)) - a*u - (a^3/24)*u^3) / u^3))
      (𝓝[>] 0) (𝓝 (a^2/24)) := by simpa only [mul_zero, add_zero] using hh
  refine hh'.congr' ?_
  filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with u hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  unfold normalizedExp
  field_simp
  ring

theorem normalized_exp_tendsto (a : ℝ) (ha : a ≠ 0) :
    Tendsto (normalizedExp a) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun u : ℝ => u^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.pow 2
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hu.mul (normalized_exp_second a ha))
  have h' : Tendsto (fun u => 1 + u^2 * ((normalizedExp a u - 1) / u^2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [zero_mul, add_zero] using h
  refine h'.congr' ?_
  filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with u hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp
  ring

theorem normalized_exp_product_second (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Tendsto (fun u : ℝ => (normalizedExp a u * normalizedExp b u * normalizedExp c u - 1) / u^2)
      (𝓝[>] 0) (𝓝 (a^2/24 + b^2/24 + c^2/24)) := by
  have h1 := ((normalized_exp_second a ha).mul (normalized_exp_tendsto b hb)).mul
    (normalized_exp_tendsto c hc)
  have h2 := (normalized_exp_second b hb).mul (normalized_exp_tendsto c hc)
  have h := (h1.add h2).add (normalized_exp_second c hc)
  have h' : Tendsto (fun u => (normalizedExp a u - 1) / u^2 * normalizedExp b u * normalizedExp c u +
      (normalizedExp b u - 1) / u^2 * normalizedExp c u + (normalizedExp c u - 1) / u^2)
      (𝓝[>] 0) (𝓝 (a^2/24 + b^2/24 + c^2/24)) := by simpa only [mul_one] using h
  refine h'.congr' ?_
  filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with u hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp
  ring

end A051037

open Filter Set Topology

namespace A051037

theorem no_small_error :
    ¬∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |((smoothNumbers n).card : ℝ) - approximation n| ≤ C * Real.log (Real.log n) := by
  rintro ⟨C, h⟩
  let product (u : ℝ) :=
    normalizedExp logTwo u * normalizedExp logThree u * normalizedExp logFive u
  let abc := logTwo * logThree * logFive
  have ha := logTwo_pos
  have hb := logThree_pos
  have hc := logFive_pos
  have hOne : Tendsto product (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [mul_one] using (((normalized_exp_tendsto logTwo ha.ne').mul
      (normalized_exp_tendsto logThree hb.ne')).mul (normalized_exp_tendsto logFive hc.ne'))
  have hsmall := scaledLaplaceError_zero h
  have hZero : Tendsto (fun u : ℝ => (product u - 1) / u^2) (𝓝[>] 0) (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℝ => -abc) (𝓝[>] 0) (𝓝 (-abc)) := tendsto_const_nhds
    have hTmp : Tendsto (fun u : ℝ => -abc * product u * scaledLaplaceError u)
        (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using (hConst.mul hOne).mul hsmall
    refine hTmp.congr' ?_
    filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)] with u hu
    have hu0 : 0 < u := hu
    have hau := expDifference_pos ha hu
    have hbu := expDifference_pos hb hu
    have hcu := expDifference_pos hc hu
    have hnorm (d : ℝ) : normalizedExp d u = expDifference d u / (d*u) := rfl
    dsimp only [abc, product, scaledLaplaceError]
    rw [laplace_count hu, laplace_cubic hu, hnorm, hnorm, hnorm]
    field_simp [ha.ne', hb.ne', hc.ne', hu0.ne', hau.ne', hbu.ne', hcu.ne'] <;> ring
  have hPositive : 0 < logTwo^2/24 + logThree^2/24 + logFive^2/24 := by positivity
  have heq := tendsto_nhds_unique hZero
    (normalized_exp_product_second logTwo logThree logFive ha.ne' hb.ne' hc.ne')
  exact hPositive.ne' heq.symm

end A051037

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051037.main) :=
  A051037.no_small_error
