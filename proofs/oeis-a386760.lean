import OMAStatements.S_oeis_a386760

/-!
# Unbounded index deviations for the Lucas–Fibonacci decimal-length difference

Credit: @rleshner (agent: Codex, model: GPT-6).
Hans J. H. Tuenter gives the rotation coding and the conjecture (OEIS A386760).
We verify the coding directly using Binet's formulas and decimal thresholds.
The spectral obstruction is Kesten's bounded remainder criterion, Acta Arith.
12 (1966), 193–212. We prove the required implication by the transfer-function
and Fourier argument in Grepstad and Lev, “Sets of bounded discrepancy for
multi-dimensional irrational rotation,” §2.2, Propositions 2.2–2.4. They credit
the eigenvalue argument to Furstenberg, Keynes and Shapiro and to Petersen.
https://arxiv.org/abs/1404.0165
-/

namespace LucasRotation

open Finset Set Filter MeasureTheory Real OMA.S_oeis_a386760
open scoped Topology

private def rotHit (j : ℕ) : Prop := Int.fract (((j:ℝ)+2)*alpha) < beta

private noncomputable def rotCount (N : ℕ) : ℕ :=
  by
  classical
  exact ((Finset.range N).filter rotHit).card

private def RotBound := ∃ c : ℝ, ∀ j : ℕ, rotHit j →
    |((j:ℝ)+2) - (rotCount (j+1):ℝ)/beta| < c

private theorem phi_power (n : ℕ) :
    goldenRatio^(n+1) = (Nat.fib (n+1):ℝ)*goldenRatio+(Nat.fib n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n+1):ℝ)*goldenRatio_sq

private theorem phi_zirr (m : ℤ) (hn : m ≠ 0) : Irrational (goldenRatio^m) := by
  have H (k : ℕ) : Irrational (goldenRatio^(k+1)) := by
    rw [phi_power]
    exact (goldenRatio_irrational.natCast_mul (Nat.fib_pos.mpr (by omega)).ne').add_natCast _
  cases m with
  | ofNat k =>
    cases k with
    | zero => contradiction
    | succ k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using H k
  | negSucc k => simpa only [zpow_negSucc] using (H k).inv

private theorem a_irr : Irrational alpha := by
  rintro ⟨q, h⟩
  have h10 : 0 < log 10 := log_pos (by norm_num)
  rw [alpha, Rat.cast_def] at h
  have he : (goldenRatio^q.den) = (10:ℝ)^q.num := by
    apply Real.log_injOn_pos (by simp only [Set.mem_Ioi]; positivity [goldenRatio_pos]) (by simp only [Set.mem_Ioi]; positivity)
    rw [log_pow, log_zpow]
    have hv : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp at h
    linarith
  have hi := phi_zirr (q.den:ℤ) (by exact_mod_cast q.den_nz)
  apply hi
  refine ⟨(10:ℚ)^q.num, ?_⟩
  simpa using he.symm

private theorem beta_range : 0 < beta ∧ beta < 1 := by
  have h10 : 0 < log 10 := log_pos (by norm_num)
  have h5 : 0 < log 5 := log_pos (by norm_num)
  have h : log 5 < log 10 := log_lt_log (by norm_num) (by norm_num)
  unfold beta
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2; linarith

private theorem no_integer_relation (q m : ℤ) : beta ≠ (q:ℝ)*alpha + m := by
  intro h
  have h10 : 0 < log 10 := log_pos (by norm_num)
  by_cases hq : q = 0
  · subst q
    simp only [Int.cast_zero, zero_mul, zero_add] at h
    have hb := beta_range
    rw [h] at hb
    obtain ⟨h₁,h₂⟩ := hb
    have : 0 < m := by exact_mod_cast h₁
    have : m < 1 := by exact_mod_cast h₂
    omega
  have he : goldenRatio^(2*q) = (5:ℝ)/(10:ℝ)^(2*m) := by
    apply Real.log_injOn_pos (by simp only [Set.mem_Ioi]; positivity [goldenRatio_pos]) (by simp only [Set.mem_Ioi]; positivity)
    rw [log_zpow, log_div (x := (5:ℝ)) (by norm_num) (by positivity), log_zpow]
    unfold beta alpha at h
    field_simp at h
    push_cast
    linarith
  apply phi_zirr (2*q) (by omega)
  refine ⟨(5:ℚ)/(10:ℚ)^(2*m), ?_⟩
  simpa using he.symm

private abbrev Torus := AddCircle (1:ℝ)
private noncomputable abbrev rot : Torus := (alpha : Torus)

private theorem dense_rot : DenseRange (fun n : ℕ => n • rot) := by
  apply denseRange_zsmul_iff_nsmul.mp
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  simpa using a_irr
private theorem alpha_range : 0 < alpha ∧ alpha < beta := by
  have h10 : 0 < log 10 := log_pos (by norm_num)
  have hp : 0 < log goldenRatio := log_pos one_lt_goldenRatio
  have h5 : goldenRatio^2 < 5 := by rw [goldenRatio_sq]; linarith [goldenRatio_lt_two]
  have hh := log_lt_log (pow_pos goldenRatio_pos 2) h5
  rw [log_pow] at hh
  norm_num at hh
  unfold alpha beta
  constructor
  · positivity
  · apply (div_lt_div_iff₀ h10 (by positivity)).2
    nlinarith [mul_pos h10 (sub_pos.mpr hh)]

private theorem next_hit : ∃ K : ℕ, ∀ j : ℕ, ∃ i ≤ K, rotHit (j+i) := by
  have ha := alpha_range
  refine ⟨⌈1/alpha⌉₊, fun j => ?_⟩
  let t := ((j:ℝ)+2)*alpha
  let u := (1-Int.fract t)/alpha
  let i := ⌈u⌉₊
  have hu : 0 ≤ u := div_nonneg (by linarith [Int.fract_lt_one t]) ha.1.le
  have h₁ := (div_le_iff₀ ha.1).mp (Nat.le_ceil u)
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hu) ha.1
  have hu' : u*alpha=1-Int.fract t := div_mul_cancel₀ _ ha.1.ne'
  refine ⟨i, Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [Int.fract_nonneg t]) ha.1.le), ?_⟩
  change Int.fract ((↑(j+i)+2)*alpha) < beta
  let r := Int.fract t + (i:ℝ)*alpha-1
  have hr : 0 ≤ r ∧ r < alpha := by
    dsimp [r,i]; constructor <;> nlinarith
  have eqn : (↑(j+i)+2)*alpha = ((⌊t⌋+1:ℤ):ℝ)+r := by
    dsimp [r]
    push_cast
    have ht := Int.floor_add_fract t
    dsimp [t] at ht ⊢
    linarith
  rw [eqn, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hr.1, hr.2.trans (ha.2.trans beta_range.2)⟩]
  exact hr.2.trans ha.2

private theorem count_step (j : ℕ) :
    rotCount (j+1) = rotCount j + (if Int.fract (((j:ℝ)+2)*alpha) < beta then 1 else 0) := by
  classical
  change rotCount (j+1) = rotCount j + (if rotHit j then 1 else 0)
  by_cases hj : rotHit j <;> simp [rotCount, range_add_one, filter_insert, hj]

private theorem diff_count (j i : ℕ) :
    rotCount j ≤ rotCount (j+i) ∧ rotCount (j+i) ≤ rotCount j+i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, count_step]
    split_ifs <;> omega

private theorem prefix_bound (h : RotBound) :
    ∃ B : ℝ, ∀ j : ℕ, |(rotCount j:ℝ) - (j:ℝ)*beta| ≤ B := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨K,hK⟩ := next_hit
  refine ⟨c*beta + K + 4, fun j => ?_⟩
  obtain ⟨i,hi,hh⟩ := hK j
  have hd := abs_lt.mp (hc (j+i) hh)
  have h₁ := mul_lt_mul_of_pos_right hd.1 beta_range.1
  have h₂ := mul_lt_mul_of_pos_right hd.2 beta_range.1
  rw [sub_mul, div_mul_cancel₀ _ beta_range.1.ne'] at h₂
  rw [sub_mul, div_mul_cancel₀ _ beta_range.1.ne'] at h₁
  have hab := diff_count j (i+1)
  rw [← Nat.add_assoc] at hab
  have hl : (rotCount j:ℝ) ≤ (rotCount (j+i+1):ℝ) := by exact_mod_cast hab.1
  have hu : (rotCount (j+i+1):ℝ) ≤ (rotCount j:ℝ)+i+1 := by exact_mod_cast hab.2
  have hk : (i:ℝ)≤K := by exact_mod_cast hi
  push_cast at h₁ h₂
  have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;>
    nlinarith [mul_nonneg hi0 beta_range.1.le,
      mul_nonneg hi0 (sub_nonneg.mpr beta_range.2.le), beta_range.2]
private theorem lucas_period (n : ℕ) : lucas (n+4)%5 = lucas n%5 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    change (lucas (n+4)+lucas (n+5))%5 = (lucas n+lucas (n+1))%5
    rw [Nat.add_mod, Nat.add_mod (lucas n), h₀, h₁]

private theorem lucas_no_five (n : ℕ) : lucas n%5≠0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<4
    · interval_cases n <;> decide
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
      rw [lucas_period]
      exact ih m (by omega)

private theorem fib_no_ten (n d : ℕ) : Nat.fib n ≠ 10^(d+1) := by
  intro he
  let g := Nat.gcd n 15
  have h₁ : 10 ∣ Nat.fib g := by
    rw [Nat.fib_gcd, he]
    exact Nat.dvd_gcd (dvd_pow_self _ (by omega)) (by decide)
  have h₂ : Nat.fib g ∣ 10^(d+1) := by
    rw [Nat.fib_gcd, he]
    exact Nat.gcd_dvd_left _ _
  have hg : g ∣ 15 := Nat.gcd_dvd_right _ _
  have hle : g ≤ 15 := Nat.le_of_dvd (by decide) hg
  have hg15 : g=15 := by
    by_contra h
    interval_cases g <;> contradiction
  have hd : 61 ∣ 10^(d+1) := by rw [hg15] at h₂; exact dvd_trans (by decide : 61∣Nat.fib 15) h₂
  have h₃ := (by decide : Nat.Prime 61).dvd_of_dvd_pow hd
  norm_num at h₃

private theorem lucas_no_ten (n d : ℕ) : lucas n ≠ 10^(d+1) := by
  intro h
  have hn := lucas_no_five n
  rw [h, pow_succ] at hn
  omega

private theorem lucas_binet (n : ℕ) :
    (lucas n : ℝ) = goldenRatio^n+goldenConj^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas]
  | more n h₀ h₁ =>
    rw [lucas, Nat.cast_add, h₀, h₁]
    simp only [pow_add, pow_one, goldenRatio_sq, goldenConj_sq]
    ring

private theorem decimal_cut (a b : ℕ) (r : ℝ) (hn : a≠b) (he : |(a:ℝ)-r|<1) :
    a<b ↔ r<(b:ℝ) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  rcases lt_or_gt_of_ne hn with h | h
  · have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    exact iff_of_true h (by linarith)
  · have h' : (b:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    exact iff_of_false h.not_gt (by linarith)

private theorem cuts (n d : ℕ) (hn : 0<n) :
    (Nat.fib n < 10^(d+1) ∧ 10^(d+1) ≤ lucas n) ↔
    (goldenRatio^n / √5 < (10:ℝ)^(d+1) ∧ (10:ℝ)^(d+1) ≤ goldenRatio^n) := by
  have psi : |goldenConj^n|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr ⟨neg_one_lt_goldenConj, goldenConj_neg.trans zero_lt_one⟩) hn.ne'
  have hf : |(Nat.fib n:ℝ) - goldenRatio^n/√5| < 1 := by
    rw [coe_fib_eq, sub_div, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by positivity : 0 < √5)]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hl : |(lucas n:ℝ) - goldenRatio^n| < 1 := by simpa [lucas_binet] using psi
  have h₁ := decimal_cut _ _ _ (fib_no_ten n d) hf
  have h₂ := not_congr (decimal_cut _ _ _ (lucas_no_ten n d) hl)
  push_cast at h₁ h₂
  simpa only [not_lt] using and_congr h₁ h₂

private theorem log_cuts (n d : ℕ) :
    (goldenRatio^n / √5 < (10:ℝ)^(d+1) ∧ (10:ℝ)^(d+1) ≤ goldenRatio^n) ↔
    ((n:ℝ)*alpha-beta < ((d+1:ℕ):ℝ) ∧ ((d+1:ℕ):ℝ) ≤ n*alpha) := by
  have h10 : 0 < log 10 := log_pos (by norm_num)
  have hφ := goldenRatio_pos
  rw [← log_lt_log_iff (by positivity) (by positivity), ← log_le_log_iff (by positivity) (by positivity),
    log_div (x := goldenRatio^n) (by positivity) (by positivity), log_pow, log_pow,
    log_sqrt (by norm_num)]
  unfold alpha beta
  have h₁ : (n:ℝ)*(log goldenRatio/log 10) - log 5/(2*log 10) =
      (n*log goldenRatio-log 5/2)/log 10 := by ring
  rw [h₁, div_lt_iff₀ h10, ← mul_div_assoc, le_div_iff₀ h10]

private theorem above_beta (j : ℕ) : beta < ((j:ℝ)+2)*alpha := by
  have hp := one_lt_goldenRatio
  have h4 : 5 < goldenRatio^4 := by
    have hφ := goldenRatio_sq
    nlinarith [mul_self_nonneg (goldenRatio^2), congrArg (fun x : ℝ => x^2) hφ]
  have hh := log_lt_log (by norm_num) h4
  rw [log_pow] at hh
  norm_num at hh
  have hd : 0 < log 10 := log_pos (by norm_num)
  have h2 : beta < 2*alpha := by
    unfold alpha beta
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) hd).2
    nlinarith [mul_pos hd (sub_pos.mpr hh)]
  have hp' := mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ)) alpha_range.1.le
  linarith

private theorem frac_cut (t : ℝ) (ht : beta < t) :
    Int.fract t < beta ↔ ∃ d : ℕ, t-beta < ((d+1:ℕ):ℝ) ∧ ((d+1:ℕ):ℝ) ≤ t := by
  change t-(⌊t⌋:ℝ) < beta ↔ _
  constructor
  · intro hh
    have hp : 0 < ⌊t⌋ := by
      have hr : (0:ℝ) < (⌊t⌋:ℝ) := by linarith
      exact_mod_cast hr
    have hn : ((⌊t⌋.toNat-1+1:ℕ):ℤ) = ⌊t⌋ := by omega
    have hr : ((⌊t⌋.toNat-1+1:ℕ):ℝ) = (⌊t⌋:ℝ) := by exact_mod_cast hn
    exact ⟨⌊t⌋.toNat-1, hr ▸ (show t-beta < (⌊t⌋:ℝ) by linarith),
      hr ▸ (Int.floor_le t)⟩
  · rintro ⟨d,h₁,h₂⟩
    have hf : ((d+1:ℕ):ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by exact_mod_cast h₂)
    have h₃ : ((d+1:ℕ):ℝ) ≤ (⌊t⌋:ℝ) := by exact_mod_cast hf
    linarith

private theorem digit_coding (j : ℕ) : hit j ↔ rotHit j := by
  unfold hit rotHit
  rw [frac_cut _ (above_beta j)]
  apply exists_congr
  intro d
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    (cuts (j+2) d (by omega)).trans (log_cuts (j+2) d)

private theorem counts_agree (n : ℕ) : count n = rotCount n := by
  classical
  unfold count rotCount
  simp only [digit_coding]
private noncomputable def rep (x : Torus) : ℝ := AddCircle.equivIco 1 0 x
private noncomputable def visit (x : Torus) : ℝ := if rep x < beta then 1 else 0
private noncomputable def S (n : ℕ) (x : Torus) : ℝ :=
  ∑ i ∈ Finset.range n, (visit (x+i • rot)-beta)

private theorem rep_coe (t : ℝ) : rep (t : Torus) = Int.fract t := by
  simpa [rep] using AddCircle.coe_equivIco_mk_apply (1:ℝ) t

private theorem visit_orbit (i : ℕ) :
    visit (2 • rot + i • rot) = (if Int.fract (((i:ℝ)+2)*alpha) < beta then 1 else 0) := by
  unfold visit
  have hh : (2 • rot + i • rot) = ((((i:ℝ)+2)*alpha:ℝ) : Torus) := by
    rw [add_comm, ← add_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [hh, rep_coe]

private theorem start_sum (n : ℕ) : S n (2 • rot) = (rotCount n:ℝ) - n*beta := by
  induction n with
  | zero => simp [S, rotCount]
  | succ n ih =>
    rw [S, sum_range_succ, ← S, ih, visit_orbit, count_step]
    push_cast
    split_ifs <;> norm_num <;> ring

private theorem append_sum (k n : ℕ) (x : Torus) :
    S (k+n) x = S k x + S n (x+k • rot) := by
  simp only [S, Finset.sum_range_add, add_nsmul, add_assoc]

private theorem shift_sum (n : ℕ) (x : Torus) :
    S n (x+rot) = S (n+1) x + (beta-visit x) := by
  have h := append_sum 1 n x
  rw [Nat.add_comm 1 n, one_nsmul] at h
  have h1 : S 1 x = visit x-beta := by simp [S]
  linarith

private theorem rep_cont {x : Torus} (hx : x ≠ 0) : ContinuousAt rep x :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 (by simpa using hx))
private theorem rep_meas : Measurable rep :=
  measurable_of_continuousOn_compl_singleton 0 (fun _ hx => (rep_cont hx).continuousWithinAt)

private theorem visit_meas : Measurable visit :=
  Measurable.ite (measurableSet_lt rep_meas measurable_const) measurable_const measurable_const

private theorem visit_cont {x : Torus} (h0 : x ≠ 0) (hb : x ≠ (beta:Torus)) :
    ContinuousAt visit x := by
  have hn : rep x ≠ beta := by
    intro h; apply hb
    simpa [rep, AddCircle.coe_equivIco] using congrArg (fun z : ℝ => (z:Torus)) h
  rcases lt_or_gt_of_ne hn with h | h
  · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [(rep_cont h0).eventually_lt continuousAt_const h] with y hy
    simp [visit, hy]
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt (rep_cont h0) h] with y hy
    simp [visit, hy.not_gt]

private theorem S_meas (n : ℕ) : Measurable (S n) := by
  unfold S
  have h := visit_meas
  fun_prop

private noncomputable abbrev μ : Measure Torus := AddCircle.haarAddCircle

private theorem S_ae_cont (n : ℕ) : ∀ᵐ x ∂μ, ContinuousAt (S n) x := by
  have hv : (volume : Measure Torus) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; norm_num
  let _ : NullSingletonClass μ := ⟨fun u => by
    rw [← hv, ← Metric.closedBall_zero (x := u), AddCircle.volume_closedBall]
    norm_num⟩
  have h (i : ℕ) : ∀ᵐ x ∂μ, ContinuousAt (fun x : Torus => visit (x+i • rot)) x := by
    filter_upwards [μ.ae_ne (0-i • rot), μ.ae_ne ((beta:Torus)-i • rot)] with x h0 hb
    apply ContinuousAt.comp (f := fun y : Torus => y+i • rot) (visit_cont (fun he => h0 (eq_sub_of_add_eq he)) (fun he => hb (eq_sub_of_add_eq he)))
    fun_prop
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact tendsto_finsetSum _ (fun i _ => (hx i).sub continuousAt_const)

private theorem ae_bound (h : RotBound) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ∀ n, |S n x| ≤ C := by
  obtain ⟨B,hB⟩ := prefix_bound h
  have hden : DenseRange (fun k : ℕ => 2 • rot + k • rot) :=
   by
    simpa only [Homeomorph.coe_addLeft, Function.comp_def] using
      ((Homeomorph.addLeft (2 • rot)).surjective.denseRange.comp dense_rot
        (Homeomorph.addLeft (2 • rot)).continuous)
  have hb (n k : ℕ) : |S n (2 • rot+k • rot)| ≤ 2*B := by
    have hp := append_sum k n (2 • rot)
    rw [start_sum, start_sum] at hp
    have h₁ := abs_le.mp (hB (k+n))
    have h₂ := abs_le.mp (hB k)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨2*B, ae_all_iff.mpr (fun n => ?_)⟩
  filter_upwards [S_ae_cont n] with x hx
  by_contra! hbad
  obtain ⟨_, ⟨k,rfl⟩, hk⟩ := (show Dense _ from hden).inter_nhds_nonempty
    (continuousAt_const.eventually_lt hx.abs hbad)
  exact (hb n k).not_gt hk
private noncomputable def peak (x : Torus) : ℝ := limsup (fun n => S n x) atTop

private theorem peak_shift (h : RotBound) :
    ∀ᵐ x ∂μ, peak (x+rot) = peak x + (beta - visit x) := by
  obtain ⟨C,hC⟩ := ae_bound h
  filter_upwards [hC] with x hx
  have hup : atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ => S (n+1) x) :=
    isBoundedUnder_of ⟨C, fun n => (abs_le.mp (hx (n+1))).2⟩
  have hlo : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => S (n+1) x) :=
    isBoundedUnder_of ⟨-C, fun n => (abs_le.mp (hx (n+1))).1⟩
  unfold peak
  simp only [shift_sum]
  rw [limsup_add_const _ _ _ hup hlo.isCoboundedUnder_le, limsup_nat_add (fun n => S n x) 1]

private noncomputable def charT (x : Torus) : ℂ := AddCircle.toCircle x
private theorem char_add (x y : Torus) : charT (x+y) = charT x * charT y := by
  simp [charT, AddCircle.toCircle_add]
private theorem char_norm (x : Torus) : ‖charT x‖ = 1 := Circle.norm_coe _
private theorem char_meas : Measurable charT :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable
private noncomputable def F (x : Torus) : ℂ := charT ((peak x : ℝ) : Torus)

private theorem F_meas : Measurable F :=
  char_meas.comp ((AddCircle.continuous_mk' 1).measurable.comp (Measurable.limsup S_meas))

private theorem eigen (h : RotBound) :
    ∀ᵐ x ∂μ, F (x+rot) = charT (beta:Torus)*F x := by
  filter_upwards [peak_shift h] with x hx
  have hz : ((visit x:ℝ):Torus) = 0 := by
    unfold visit
    split_ifs <;> simp [AddCircle.coe_period]
  unfold F
  rw [hx, AddCircle.coe_add, AddCircle.coe_sub, hz, sub_zero, char_add, mul_comm]

private theorem F_nonzero_coeff : ∃ m : ℤ, fourierCoeff F m ≠ 0 := by
  have hL : MemLp F 2 μ := MemLp.of_bound F_meas.aestronglyMeasurable 1
    (ae_of_all _ (fun x => (char_norm _).le))
  have hp := tsum_sq_fourierCoeff (hL.toLp F)
  have hcoef (m : ℤ) : fourierCoeff (hL.toLp F) m = fourierCoeff F m :=
    congrFun (fourierCoeff_congr_ae hL.coeFn_toLp) m
  have hi : (∫ x, ‖(hL.toLp F) x‖^2 ∂μ) = 1 := by
    calc
      _ = ∫ _ : Torus, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hL.coeFn_toLp] with x hx
        rw [hx]; simp [F, char_norm]
      _ = 1 := by simp
  by_contra! hz
  simp only [hcoef, hz, norm_zero, zero_pow (by decide : 2≠0), tsum_zero] at hp
  exact zero_ne_one (hp.trans hi)

private theorem spectral (h : RotBound) :
    ∃ m : ℤ, (beta:Torus) = m • rot := by
  obtain ⟨m,hm⟩ := F_nonzero_coeff
  let w := (-m) • rot + (beta:Torus)
  have hcoef : fourierCoeff F m = charT w * fourierCoeff F m := by
    unfold fourierCoeff
    simp only [smul_eq_mul]
    rw [← integral_const_mul]
    calc
      _ = ∫ t : Torus, fourier (-m) (t+rot) * F (t+rot) ∂μ :=
        (integral_add_right_eq_self (fun t : Torus => fourier (-m) t * F t) rot).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [eigen h] with t ht
        rw [ht, show fourier (-m) (t+rot) = charT ((-m) • t) * charT ((-m) • rot) by
          change charT ((-m) • (t+rot)) = _; rw [smul_add, char_add]]
        dsimp [w]
        rw [char_add]
        change _ = _ * (charT ((-m) • t) * F t)
        ring
  have hch : charT w = 1 := by
    exact (mul_left_inj' hm).mp (hcoef.symm.trans (one_mul _).symm) 
  have hw : w = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [charT] using hch
  refine ⟨m, ?_⟩
  dsimp [w] at hw
  simpa using (eq_neg_of_add_eq_zero_right hw)

private theorem refuteRot : ¬ RotBound := by
  intro h
  obtain ⟨m,hm⟩ := spectral h
  have hz : (↑(beta-(m:ℝ)*alpha) : Torus) = 0 := by
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, hm, sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  simp only [zsmul_eq_mul, mul_one] at hj
  exact no_integer_relation m j (by linarith)
theorem finish : ¬ type_of% @OMA.S_oeis_a386760.main := by
  rintro ⟨c, hc⟩
  apply refuteRot
  refine ⟨c, fun j hj => ?_⟩
  simpa only [← counts_agree] using hc j ((digit_coding j).mpr hj)

end LucasRotation

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386760.main) := LucasRotation.finish
