import OMAStatements.S_oeis_a270270
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs


namespace PluriLimits
open Filter
open scoped Topology

/-- The ratio of sequences has the same finite limit as the ratio of their
successive differences, if the denominator tends to infinity and has
eventually positive differences. -/
theorem ratio_of_diff_ratio (U : ℕ → ℝ) (r : ℝ)
    (hInfinity : Tendsto U atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < U (n+1)-U n)
    (hInc : Tendsto (fun n : ℕ => (U (n+2)-U (n+1))/(U (n+1)-U n)) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => U (n+1) / U n) atTop (𝓝 r) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  let Δ (n : ℕ) := U (n+1) - U n
  let E (n : ℕ) := U (n+1) - r * U n
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hInc δ hd
  obtain ⟨P,hP⟩ := eventually_atTop.mp hpos
  let N := max M P
  have hlocal (n : ℕ) (hn : N ≤ n) : |E (n+1) - E n| ≤ δ * Δ n := by
    have h₁ := hM n ((le_max_left M P).trans hn)
    have hp : 0 < Δ n := hP n ((le_max_right M P).trans hn)
    rw [Real.dist_eq] at h₁
    change |Δ (n+1) / Δ n - r| < δ at h₁
    have hEq : E (n+1) - E n = (Δ (n+1) / Δ n - r) * Δ n := by
      dsimp [E,Δ] at *
      field_simp [hp.ne']; ring
    rw [hEq, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right h₁.le hp.le
  have htelescope (n : ℕ) (hn : N ≤ n) :
      |E n - E N| ≤ δ * (U n - U N) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hNn ih =>
      have hEE : E (n+1) - E N = (E (n+1)-E n)+(E n-E N) := by ring
      rw [hEE]
      calc
        _ ≤ |E (n+1)-E n| + |E n-E N| := abs_add_le _ _
        _ ≤ δ * Δ n + δ * (U n - U N) := add_le_add (hlocal n hNn) ih
        _ = _ := by dsimp [Δ]; ring
  let C := |E N| + δ * |U N|
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (mul_nonneg hd.le (abs_nonneg _))
  have hglobal (n : ℕ) (hn : N ≤ n) : |E n| ≤ δ * U n + C := by
    have hAdd : E n = (E n - E N) + E N := by ring
    calc
      _ ≤ |E n - E N| + |E N| := by
        conv_lhs => rw [hAdd]
        exact abs_add_le _ _
      _ ≤ δ * (U n - U N) + |E N| := add_le_add (htelescope n hn) le_rfl
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left (neg_le_abs (U N)) hd.le
        dsimp [C]
        linarith only [hm]
  obtain ⟨Q,hQ⟩ := (tendsto_atTop_atTop.mp hInfinity) (C / δ + 1)
  refine ⟨max N Q, fun n hn => ?_⟩
  have hb := hQ n ((le_max_right N Q).trans hn)
  have hbpos : 0 < U n := lt_of_lt_of_le (by positivity) hb
  have hcdiv : C / δ < U n := by linarith only [hb]
  have hc : C < δ * U n := by
    simpa only [mul_comm] using (div_lt_iff₀ hd).mp hcdiv
  rw [Real.dist_eq]
  have hquot : U (n+1) / U n - r = E n / U n := by
    dsimp [E]
    field_simp [hbpos.ne']
  rw [hquot, abs_div, abs_of_pos hbpos]
  apply (div_lt_iff₀ hbpos).mpr
  have hglobal' := hglobal n ((le_max_left N Q).trans hn)
  calc
    _ ≤ δ * U n + C := hglobal'
    _ < δ * U n + δ * U n := add_lt_add_of_le_of_lt le_rfl hc
    _ = _ := by dsimp [δ]; ring

end PluriLimits


namespace OMA.S_oeis_a270270

theorem b_strict : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [b]
  have hh : 0 < (k+1)*(Nat.log 10 (b k)+1) := Nat.mul_pos (by omega) (by omega)
  omega

theorem le_b (k : ℕ) : k ≤ b k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (b_strict (Nat.lt_succ_self k)))

def twiceTri (k : ℕ) : ℕ := k*(k+1)

theorem twiceTri_le (k : ℕ) : twiceTri k ≤ 2 * b k := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold twiceTri at *
    have hm : k+1 ≤ (k+1)*(Nat.log 10 (b k)+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1)
        (show 1 ≤ Nat.log 10 (b k)+1 by omega)
    calc
      (k+1)*(k+1+1) = k*(k+1)+2*(k+1) := by ring
      _ ≤ 2*b k + 2*((k+1)*(Nat.log 10 (b k)+1)) :=
        Nat.add_le_add ih (Nat.mul_le_mul_left 2 hm)
      _ = 2*b (k+1) := by rw [b]; ring

def threshold (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, 10 ^ n ≤ b k from ⟨10 ^ n, le_b _⟩)

theorem threshold_spec (n : ℕ) : 10 ^ n ≤ b (threshold n) := by
  unfold threshold
  exact @Nat.find_spec (fun k => 10 ^ n ≤ b k) _ _

theorem threshold_min {n k : ℕ} (h : 10 ^ n ≤ b k) : threshold n ≤ k := Nat.find_min' _ h

theorem threshold_lt_iff {n k : ℕ} : k < threshold n ↔ b k < 10 ^ n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    exact fun hh => Nat.not_le_of_lt h (threshold_min hh)
  · intro h
    by_contra hn
    exact (Nat.not_le_of_lt h) ((threshold_spec n).trans (b_strict.monotone (Nat.le_of_not_gt hn)))

theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  apply threshold_lt_iff.mpr
  change 0 < 10 ^ n
  exact Nat.pow_pos (by decide)

theorem threshold_mono : Monotone threshold := by
  intro n m hn
  exact threshold_min ((Nat.pow_le_pow_right (by decide : 0 < 10) hn).trans (threshold_spec m))

private theorem digits_eq_succ {n x : ℕ} (hn : 0 < n) :
    Nat.log 10 x + 1 = n + 1 ↔ 10 ^ n ≤ x ∧ x < 10 ^ (n+1) := by
  by_cases hx : x = 0
  · subst x
    have hh : 0 < 10 ^ n := Nat.pow_pos (by decide)
    change 0+1 = n+1 ↔ 10^n ≤ 0 ∧ 0 < 10^(n+1)
    omega
  · have hlo : n ≤ Nat.log 10 x ↔ 10 ^ n ≤ x :=
      Nat.le_log_iff_pow_le (by decide : 1 < 10) hx
    have hhi : Nat.log 10 x < n+1 ↔ x < 10 ^ (n+1) :=
      Nat.log_lt_iff_lt_pow (by decide : 1 < 10) hx
    rw [← hlo, ← hhi]
    omega

theorem a_eq_threshold_sub {n : ℕ} (hn : 0 < n) :
    a (n+1) = threshold (n+1) - threshold n := by
  unfold a
  have he : (Finset.range (10 ^ (n+1))).filter (fun k => Nat.log 10 (b k) + 1 = n+1) =
      Finset.Ico (threshold n) (threshold (n+1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, digits_eq_succ hn, threshold_lt_iff]
    constructor
    · rintro ⟨_, hlow, hhigh⟩
      exact ⟨threshold_min hlow, hhigh⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨(le_b k).trans_lt hhi, (threshold_spec n).trans (b_strict.monotone hlo), hhi⟩
  rw [he, Nat.card_Ico]

private theorem digits_in_block {n k : ℕ} (hn : 0 < n)
    (hk : threshold n ≤ k) (hK : k < threshold (n+1)) :
    Nat.log 10 (b k) + 1 = n+1 :=
  (digits_eq_succ hn).mpr
    ⟨(threshold_spec n).trans (b_strict.monotone hk), threshold_lt_iff.mp hK⟩

theorem block_identity {n : ℕ} (hn : 0 < n) :
    2*b (threshold (n+1)) + (n+1)*twiceTri (threshold n) =
      2*b (threshold n) + (n+1)*twiceTri (threshold (n+1)) := by
  have inner : ∀ l : ℕ, threshold n ≤ l → l ≤ threshold (n+1) →
      2*b l + (n+1)*twiceTri (threshold n) =
        2*b (threshold n) + (n+1)*twiceTri l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
      intro hkk
      have hk' : k < threshold (n+1) := by omega
      have ih' := ih (Nat.le_of_lt hk')
      rw [b, digits_in_block hn hk hk']
      have ht : twiceTri (k+1) = twiceTri k + 2*(k+1) := by unfold twiceTri; ring
      rw [ht]
      calc
        2 * (b k + (k + 1) * (n + 1)) + (n + 1) * twiceTri (threshold n) =
          (2*b k + (n+1)*twiceTri (threshold n)) + (n+1)*(2*(k+1)) := by ring
        _ = _ := by rw [ih']; ring
  exact inner _ (threshold_mono (by omega)) (Nat.le_refl _)

theorem threshold_upper (n : ℕ) : threshold n ≤ 2 * 4^n := by
  apply threshold_min
  have hf := twiceTri_le (2*4^n)
  have hg : (4:ℕ)^n * 4^n = 16^n := by rw [← Nat.mul_pow]
  have hp : (10:ℕ)^n ≤ 16^n := Nat.pow_le_pow_left (by decide) _
  unfold twiceTri at hf
  have hh : (2*4^n) * (2*4^n + 1) = 4*16^n + 2*4^n := by
    rw [← hg]
    ring
  rw [hh] at hf
  omega

theorem threshold_overshoot {n : ℕ} (hn : 0 < n) :
    b (threshold n) ≤ 10^n + n * (2*4^n) := by
  have hpos := threshold_pos n
  have hpred : threshold n - 1 < threshold n := by omega
  have hprec := threshold_lt_iff.mp hpred
  have hdigits : Nat.log 10 (b (threshold n - 1)) + 1 ≤ n := by
    by_cases he : b (threshold n - 1) = 0
    · simp [he]
      omega
    · have hh := (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) he).mpr hprec
      omega
  have hi : threshold n - 1 + 1 = threshold n := by omega
  have hstep : b (threshold n) = b (threshold n - 1) +
      threshold n * (Nat.log 10 (b (threshold n - 1)) + 1) := by
    conv_lhs => rw [← hi, b]
    rw [hi]
  have hprod := (Nat.mul_le_mul_left (threshold n) hdigits).trans
    (Nat.mul_le_mul_right n (threshold_upper n))
  rw [hstep, Nat.mul_comm n]
  exact Nat.add_le_add hprec.le hprod

end OMA.S_oeis_a270270


namespace OMA.S_oeis_a270270
open Filter
open scoped Topology

def B (n : ℕ) : ℝ := (b (threshold n) : ℝ)
def U (n : ℕ) : ℝ := (twiceTri (threshold n) : ℝ)
def T (n : ℕ) : ℝ := (threshold n : ℝ)
noncomputable def NB (n : ℕ) : ℝ := B n / (10 : ℝ)^n
noncomputable def ND (n : ℕ) : ℝ := ((n : ℝ)+1) * (U (n+1)-U n) / (10 : ℝ)^n

theorem tendsto_NB : Tendsto NB atTop (𝓝 1) := by
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ) * ((2:ℝ)/5)^n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have hh : Tendsto (fun n : ℕ => 1 + 2*((n : ℝ) * ((2:ℝ)/5)^n)) atTop (𝓝 1) := by
    simpa using (h₁.const_mul 2).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards with n
    have hlo : (10 : ℝ)^n ≤ B n := by
      unfold B
      exact_mod_cast threshold_spec n
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hlo)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hhi : B n ≤ (10 : ℝ)^n + (n:ℝ)*(2*(4:ℝ)^n) := by
      unfold B
      exact_mod_cast threshold_overshoot (Nat.zero_lt_of_lt hn)
    apply (div_le_iff₀ (by positivity)).mpr
    have hpow : ((2:ℝ)/5)^n * (10:ℝ)^n = (4:ℝ)^n := by
      rw [← mul_pow]
      norm_num
    change B n ≤ (1 + 2*((n:ℝ)*((2:ℝ)/5)^n)) * (10:ℝ)^n
    calc
      B n ≤ (10 : ℝ)^n + (n:ℝ)*(2*(4:ℝ)^n) := hhi
      _ = (10 : ℝ)^n + (n:ℝ)*(2*(((2:ℝ)/5)^n * (10:ℝ)^n)) := by rw [hpow]
      _ = _ := by ring

private theorem powThreshold (n : ℕ) : n+1 ≤ 10^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem threshold_atTop : Tendsto threshold atTop atTop := by
  refine tendsto_atTop.2 (fun k => ?_)
  filter_upwards [eventually_ge_atTop (b k)] with n hn
  have hb : b k < 10 ^ n := by have h := powThreshold n; omega
  exact (threshold_lt_iff.mpr hb).le

theorem T_atTop : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.comp threshold_atTop

theorem U_atTop : Tendsto U atTop atTop := by
  apply tendsto_atTop_mono _ T_atTop
  intro n
  unfold U T twiceTri
  push_cast
  have hh : (0 : ℝ) ≤ (threshold n : ℝ)^2 := sq_nonneg _
  nlinarith

theorem U_formula (n : ℕ) : U n = T n * (T n + 1) := by
  simp [U, T, twiceTri]

private theorem NB_shift (n : ℕ) :
    B (n+1)/(10 : ℝ)^n = 10*NB (n+1) := by
  unfold NB
  rw [pow_succ]
  field_simp

theorem ND_repr {n : ℕ} (hn : 0 < n) :
    ND n = 2 * (10 * NB (n+1) - NB n) := by
  have h : 2 * B (n+1) + ((n:ℝ)+1)*U n =
      2 * B n + ((n:ℝ)+1)*U (n+1) := by
    unfold B U
    exact_mod_cast block_identity hn
  have hh : ((n:ℝ)+1)*(U (n+1)-U n) = 2*(B (n+1)-B n) := by linarith
  unfold ND
  rw [hh, mul_div_assoc, sub_div, NB_shift]
  rfl

theorem tendsto_ND : Tendsto ND atTop (𝓝 18) := by
  have h₂ := tendsto_NB.comp (tendsto_add_atTop_nat 1)
  have h := ((h₂.const_mul (10 : ℝ)).sub tendsto_NB).const_mul (2 : ℝ)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (ND_repr (Nat.zero_lt_of_lt hn)).symm

theorem ND_eventually_pos : ∀ᶠ n in atTop, 0 < ND n :=
  tendsto_ND.eventually_const_lt (by norm_num)

theorem U_eventually_increments_pos : ∀ᶠ n in atTop, 0 < U (n+1) - U n := by
  filter_upwards [ND_eventually_pos] with n hn
  have hh : 0 < ((n:ℝ)+1)*(U (n+1)-U n) :=
    (div_pos_iff_of_pos_right (show (0:ℝ)<10^n by positivity)).mp hn
  exact pos_of_mul_pos_right hh (by positivity)

private theorem n_frac :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n:ℝ)+2)) atTop (𝓝 1) := by
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp htop
  have hh := hi.const_sub (1:ℝ)
  simp only [sub_zero] at hh
  refine hh.congr (fun n => ?_)
  change 1 - ((n:ℝ)+2)⁻¹ = _
  have hden : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

theorem U_increments_ratio :
    Tendsto (fun n : ℕ => (U (n+2)-U (n+1))/(U (n+1)-U n)) atTop (𝓝 10) := by
  have hs := tendsto_ND.comp (tendsto_add_atTop_nat 1)
  have hh := (((hs.div tendsto_ND (by norm_num)).const_mul (10:ℝ)).mul n_frac)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [U_eventually_increments_pos] with n hpos
  change (10:ℝ) * (ND (n+1) / ND n) * (((n:ℝ)+1)/((n:ℝ)+2)) = _
  have h0 : U (n+1) - U n ≠ 0 := hpos.ne'
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  simp only [ND, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

end OMA.S_oeis_a270270


namespace OMA.S_oeis_a270270
open Filter
open scoped Topology

private theorem T_pos (n : ℕ) : 0 < T n := by
  unfold T
  exact_mod_cast threshold_pos n

private theorem corrections_limit : Tendsto (fun n => 1 + (T n)⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_inv_atTop_zero.comp T_atTop).const_add (1:ℝ)

private theorem corrections_factor (n : ℕ) :
    U n = (T n)^2 * (1 + (T n)⁻¹) := by
  rw [U_formula]
  have hn := (T_pos n).ne'
  field_simp

theorem T_ratio (hu : Tendsto (fun n => U (n+1)/U n) atTop (𝓝 10)) :
    Tendsto (fun n => T (n+1)/T n) atTop (𝓝 (Real.sqrt 10)) := by
  have ht := corrections_limit.comp (tendsto_add_atTop_nat 1)
  have hp := hu.mul (corrections_limit.div ht (by norm_num))
  norm_num at hp
  have hs : Tendsto (fun n => (T (n+1)/T n)^2) atTop (𝓝 10) := by
    refine hp.congr (fun n => ?_)
    change U (n+1) / U n * ((1+(T n)⁻¹)/(1+(T (n+1))⁻¹)) = _
    rw [corrections_factor, corrections_factor]
    have hn := (T_pos n).ne'
    have hn1 := (T_pos (n+1)).ne'
    have hc : T n + 1 ≠ 0 := by linarith [T_pos n]
    have hc1 : T (n+1) + 1 ≠ 0 := by linarith [T_pos (n+1)]
    field_simp
  have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  refine hsq.congr (fun n => ?_)
  change Real.sqrt ((T (n+1)/T n)^2) = T (n+1)/T n
  exact Real.sqrt_sq (div_nonneg (T_pos _).le (T_pos _).le)

theorem digit_ratio_from_threshold
    (ht : Tendsto (fun n => T (n+1)/T n) atTop (𝓝 (Real.sqrt 10))) :
    Tendsto (fun n : ℕ => (a (n+1) : ℝ)/(a n : ℝ)) atTop (𝓝 (Real.sqrt 10)) := by
  have hroot : 1 < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  let r : ℕ → ℝ := fun n => T (n+1)/T n
  change Tendsto r atTop (𝓝 (Real.sqrt 10)) at ht
  have hnum := (ht.comp (tendsto_add_atTop_nat 1)).sub_const (1:ℝ)
  have hden := ht.sub_const (1:ℝ)
  have hneq : Real.sqrt 10 - 1 ≠ 0 := (sub_pos.mpr hroot).ne'
  have h := ht.mul (hnum.div hden hneq)
  rw [div_self hneq, mul_one] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_const_lt hroot] with n hn hn'
  change r n * ((r (n+1)-1)/(r n-1)) = (a (n+1+1) : ℝ)/(a (n+1) : ℝ)
  rw [a_eq_threshold_sub (Nat.zero_lt_of_lt hn),
    a_eq_threshold_sub (Nat.succ_pos n)]
  push_cast [Nat.cast_sub (threshold_mono (Nat.le_succ n)),
    Nat.cast_sub (threshold_mono (Nat.le_succ (n+1)))]
  change r n * ((r (n+1)-1)/(r n-1)) =
    (T (n+2)-T (n+1))/(T (n+1)-T n)
  have hn0 := (T_pos n).ne'
  have hn1 := (T_pos (n+1)).ne'
  have hdiff : T (n+1)-T n ≠ 0 := by
    change 1 < T (n+1)/T n at hn'
    have hh := (lt_div_iff₀ (T_pos n)).mp hn'
    linarith
  have hr : r n-1 ≠ 0 := (sub_pos.mpr hn').ne'
  unfold r at hr ⊢
  field_simp

end OMA.S_oeis_a270270
open OMA.S_oeis_a270270
theorem OMA.solution : type_of% @OMA.S_oeis_a270270.main :=
  digit_ratio_from_threshold (T_ratio
    (PluriLimits.ratio_of_diff_ratio U 10 U_atTop U_eventually_increments_pos U_increments_ratio))
