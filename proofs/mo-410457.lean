import OMAStatements.S_mo_410457

section

/-!
# MathOverflow 410457: worst-case entropy-constrained scalar quantization

Source question: https://mathoverflow.net/questions/410457

`ScalarQuantization.argmax_empty_iff` characterizes the parameter regime in
which no variance-one distribution maximizes the optimal error.
`ScalarQuantization.worst_case_supremum` gives the value of the supremum.
This file uses Mathlib from revision 0df444a360ea and Lean 4.33.1. It includes
the strict binary construction, the finite dyadic lower bound, and the
optimization and attainment theorems. Quantizers are measurable, deterministic
nearest-codeword selectors; the entropy is evaluated in bits including ties
according to the chosen selector.
-/

/-!
# Strict improvement by two symmetric reconstruction points

For a real-valued random variable of variance one, expand around its mean `c` and
choose the offset `s = E |X-c|`. The reconstruction below is deterministic even
at `x=c`. Binary output entropy is measured in bits. Its argument below is the actual mass of the
lower reconstruction label; the complementary outcome is the upper label.
-/

open MeasureTheory ProbabilityTheory Filter

namespace ScalarQuantization

/-- Reconstruct from the side of the threshold; ties select the upper value. -/
noncomputable def binaryCode (c s x : ℝ) := if x < c then c - s else c + s

/-- Shannon entropy of a binary output with probabilities `p` and `1-p` in bits. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

theorem binaryEntropyBits_le_one (p : ℝ) : binaryEntropyBits p ≤ 1 := by
  unfold binaryEntropyBits
  exact (div_le_one (Real.log_pos (by norm_num))).mpr Real.binEntropy_le_log_two

theorem code_dist_sq (c s x : ℝ) : (x - binaryCode c s x)^2 = (|x-c|-s)^2 := by
  by_cases h : x < c
  · rw [binaryCode, if_pos h, abs_of_neg (sub_neg.mpr h)]; ring
  · rw [binaryCode, if_neg h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]; ring

theorem code_is_nearest {c s x : ℝ} (hs : 0 ≤ s) :
    (x-binaryCode c s x)^2 = min ((x-(c-s))^2) ((x-(c+s))^2) := by
  by_cases h : x < c
  · rw [binaryCode, if_pos h, min_eq_left]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hs]
  · rw [binaryCode, if_neg h, min_eq_right]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) hs]

theorem lower_label_iff {c s x : ℝ} (hs : 0 < s) :
    binaryCode c s x = c-s ↔ x < c := by
  by_cases h : x < c
  · simp [binaryCode, h]
  · have hn : c+s ≠ c-s := by linarith
    simp [binaryCode, h, hn]

/-- An arbitrary real source on a probability space. The reconstruction is
measurable, nearest among its at most `k` available cells, within entropy budget,
and has error `1-s² < 1`. -/
theorem strict_binary_improvement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (hv : variance X μ = 1)
    {k : ℕ} (hk : 2 ≤ k) {H : ℝ} (hH : 1 ≤ H) :
    let c := ∫ ω, X ω ∂μ
    let s := ∫ ω, |X ω-c| ∂μ
    0 < s ∧ (c-s < c+s) ∧ ({c-s, c+s} : Finset ℝ).card ≤ k ∧
    Measurable (fun ω => binaryCode c s (X ω)) ∧
    (∀ ω, binaryCode c s (X ω) ∈ ({c-s,c+s} : Finset ℝ)) ∧
    (∀ ω, (X ω - binaryCode c s (X ω))^2 = min ((X ω-(c-s))^2) ((X ω-(c+s))^2)) ∧
    binaryEntropyBits (μ.real {ω | binaryCode c s (X ω) = c-s}) ≤ H ∧
    (∫ ω, (X ω - binaryCode c s (X ω))^2 ∂μ) = 1-s^2 ∧ 1-s^2 < 1 := by
  classical
  dsimp only
  let c := ∫ ω, X ω ∂μ
  let Y := fun ω => |X ω - c|
  let s := ∫ ω, Y ω ∂μ
  have hX : MemLp X 2 μ := memLp_two_of_variance_ne_zero hm.aestronglyMeasurable (by rw [hv]; norm_num)
  have hZ : MemLp (fun ω => X ω - c) 2 μ := hX.sub (memLp_const c)
  have hY : MemLp Y 2 μ := by simpa only [Y, Real.norm_eq_abs] using hZ.norm
  have hYsq : (∫ ω, (Y ω)^2 ∂μ) = 1 := by
    simpa only [Y, sq_abs, c] using (variance_eq_integral hm.aemeasurable).symm.trans hv
  have hsnonneg : 0 ≤ s := integral_nonneg (fun ω => abs_nonneg _)
  have hs : 0 < s := by
    by_contra! h
    have he : (∫ ω, Y ω ∂μ) = 0 := le_antisymm h hsnonneg
    have hae := (integral_eq_zero_iff_of_nonneg (f := Y) (fun ω => abs_nonneg _)
      (hY.integrable (by norm_num))).mp he
    have zero : (∫ ω, (Y ω)^2 ∂μ) = 0 := by
      calc (∫ ω, (Y ω)^2 ∂μ) = ∫ _, (0:ℝ) ∂μ := by
             apply integral_congr_ae
             filter_upwards [hae] with ω hω
             change Y ω = 0 at hω
             simp [hω]
           _ = 0 := by simp
    linarith
  have hd : (∫ ω, (X ω-binaryCode c s (X ω))^2 ∂μ) = 1 - s^2 := by
    calc _ = ∫ ω, (Y ω-s)^2 ∂μ := by simp_rw [code_dist_sq]; rfl
         _ = variance Y μ := (variance_eq_integral hY.aemeasurable).symm
         _ = _ := by rw [variance_eq_sub hY]; change (∫ ω, (Y ω)^2 ∂μ) - s^2 = _; rw [hYsq]
  have hcard : ({c-s, c+s} : Finset ℝ).card ≤ 2 := by
    calc _ ≤ ({c+s} : Finset ℝ).card + 1 := Finset.card_insert_le ..
         _ = 2 := by simp
  refine ⟨hs, by linarith, hcard.trans hk, ?_, ?_, fun _ => code_is_nearest hs.le,
    (binaryEntropyBits_le_one _).trans hH, hd, by nlinarith [sq_pos_of_pos hs]⟩
  · exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  · intro ω; unfold binaryCode; split <;> simp_all


end ScalarQuantization

/-!
# A finite family approaching the worst-case scalar quantization error

At scale j=0,...,M-1 put equal masses 1/(2 M a²) at +a and -a, a=2^(j+1),
and put the remaining mass at zero. The finite expectation below works on all
functions. Any reconstruction taking values in a codebook Q, regardless of the
assignment rule or entropy budget, has expected squared error ≥ 1−3|Q|/(2M).
-/

open Finset

namespace DyadicQuantization

noncomputable def scale (j : ℕ) : ℝ := 2^(j+1)
noncomputable def atomWeight (M j : ℕ) : ℝ := 1/(2*(M:ℝ)*(scale j)^2)
noncomputable def zeroWeight (M : ℕ) : ℝ := 1 - ∑ j ∈ range M, 2 * atomWeight M j
noncomputable def expect (M : ℕ) (f : ℝ → ℝ) : ℝ :=
  zeroWeight M * f 0 + ∑ j ∈ range M, atomWeight M j * (f (scale j) + f (-scale j))

private theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity
private theorem scale_ge_one (j : ℕ) : 1 ≤ scale j := one_le_pow₀ (by norm_num) 
private theorem scale_succ (j : ℕ) : scale (j+1) = 2*scale j := by simp [scale,pow_succ,mul_comm]

theorem atomWeight_nonneg (M j : ℕ) : 0 ≤ atomWeight M j := by unfold atomWeight; positivity

theorem zeroWeight_nonneg {M : ℕ} (hm : 0 < M) : 0 ≤ zeroWeight M := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have each (j : ℕ) : 2*atomWeight M j ≤ 1/(M:ℝ) := by
    have ha := scale_ge_one j
    have hsq : 1 ≤ (scale j)^2 := by nlinarith
    unfold atomWeight
    rw [le_div_iff₀ hM]
    field_simp [hM.ne', (scale_pos j).ne']
    nlinarith [mul_le_mul_of_nonneg_left hsq hM.le]
  have h := Finset.sum_le_sum (s := range M) (fun j _ => each j)
  unfold zeroWeight
  have hsum : (∑ _j ∈ range M, 1/(M:ℝ)) = 1 := by simp [hM.ne']
  linarith

theorem normalized (M : ℕ) : expect M (fun _ => 1) = 1 := by
  simp only [expect, zeroWeight, mul_one, one_add_one_eq_two, mul_comm (atomWeight M _)]
  ring

theorem mean_zero (M : ℕ) : expect M id = 0 := by simp [expect]

theorem variance_one {M : ℕ} (hm : 0 < M) : expect M (fun x => (x - expect M id)^2) = 1 := by
  rw [mean_zero]
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have w (j : ℕ) : atomWeight M j * ((scale j)^2 + (scale j)^2) = 1/(M:ℝ) := by
    unfold atomWeight; field_simp [hM, (scale_pos j).ne']; ring
  simp [expect, w, hM]

private noncomputable def gain (u x : ℝ) := max (2*u*x-u^2) 0
private noncomputable def phi (t : ℝ) := max (2*t-t^2) 0
private noncomputable def pot (t : ℝ) := 3 - (max (3-2*t) 0)^2/3

private theorem pot_mono : Monotone pot := by
  intro x y hxy
  have h : max (3-2*y) 0 ≤ max (3-2*x) 0 := max_le_max_right _ (by linarith)
  have hsq := sq_le_sq₀ (le_max_right _ _) (le_max_right _ _) |>.mpr h
  unfold pot; linarith

private theorem pot_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ pot t := by
  have hh := pot_mono h
  norm_num [pot] at hh ⊢; exact hh

private theorem pot_le (t : ℝ) : pot t ≤ 3 := by unfold pot; nlinarith [sq_nonneg (max (3-2*t) 0)]

/-- A single scale pays at most the decrease in a bounded potential. -/
private theorem telescoping_gain {t : ℝ} (ht : 0 ≤ t) : phi t ≤ pot t - pot (t/2) := by
  by_cases h2 : 2 ≤ t
  · have hn : 2*t-t^2 ≤ 0 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr h2)]
    rw [phi,max_eq_right hn]; exact sub_nonneg.mpr (pot_mono (by linarith))
  · have hphi : 0 ≤ 2*t-t^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge h2))]
    unfold phi pot
    rw [max_eq_left hphi,max_eq_left (show 0 ≤ 3-2*(t/2) by linarith)]
    by_cases h3 : 0 ≤ 3-2*t
    · rw [max_eq_left h3]; nlinarith
    · rw [max_eq_right (le_of_not_ge h3)]; nlinarith [sq_nonneg (2*t-3)]

private theorem scale_sum_bound (u : ℝ) (M : ℕ) :
    ∑ j ∈ range M, phi (|u|/scale j) ≤ 3 := by
  have partial_bound : ∀ m : ℕ, (∑ j ∈ range m, phi (|u|/scale j)) ≤
      pot (|u|/scale 0) - pot (|u|/scale m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hh := telescoping_gain (div_nonneg (abs_nonneg u) (scale_pos m).le)
      have shift : |u|/scale (m+1) = (|u|/scale m)/2 := by rw [scale_succ]; ring
      rw [Finset.sum_range_succ,shift]; linarith
  have h := partial_bound M
  have h0 := pot_le (|u|/scale 0)
  have h1 := pot_nonneg (div_nonneg (abs_nonneg u) (scale_pos M).le)
  linarith

/-- Of the two atoms of opposite signs, at most the one with the sign of u
can improve upon zero reconstruction. -/
private theorem gain_pair {a : ℝ} (ha : 0 < a) (u : ℝ) :
    gain u a + gain u (-a) = a^2 * phi (|u|/a) := by
  have hpos : 0 ≤ a^2 := sq_nonneg _
  unfold gain phi
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, max_eq_right (show 2*u*(-a)-u^2 ≤ 0 by nlinarith [mul_nonneg hu ha.le, sq_nonneg u]), add_zero]
    rw [mul_max_of_nonneg _ _ hpos, mul_zero]
    congr 1; field_simp [ha.ne']
  · rw [abs_of_neg (lt_of_not_ge hu), max_eq_right (show 2*u*a-u^2 ≤ 0 by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) ha.le, sq_nonneg u]), zero_add]
    rw [mul_max_of_nonneg _ _ hpos, mul_zero]
    congr 1; field_simp [ha.ne']

private theorem one_codeword {M : ℕ} (hm : 0 < M) (u : ℝ) :
    (∑ j ∈ range M, atomWeight M j * (gain u (scale j) + gain u (-scale j))) ≤ 3/(2*(M:ℝ)) := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have eqn (j : ℕ) : atomWeight M j * (gain u (scale j) + gain u (-scale j)) =
      (1/(2*(M:ℝ))) * phi (|u|/scale j) := by
    rw [gain_pair (scale_pos j)]; unfold atomWeight
    field_simp [hM.ne', (scale_pos j).ne']
  simp_rw [eqn]
  rw [← Finset.mul_sum]
  calc _ ≤ (1/(2*(M:ℝ)))*3 := mul_le_mul_of_nonneg_left (scale_sum_bound u M) (by positivity)
       _ = _ := by ring

/-- Any assignment into Q, including the nearest-codeword assignment with any
deterministic tie convention, has this error bound. -/
theorem distortion_lower_bound {M : ℕ} (hm : 0 < M) (Q : Finset ℝ) (r : ℝ → ℝ)
    (hr : ∀ x, r x ∈ Q) : 1-3*(Q.card:ℝ)/(2*(M:ℝ)) ≤ expect M (fun x => (x-r x)^2) := by
  have point (x : ℝ) : x^2 - (x-r x)^2 ≤ ∑ u ∈ Q, gain u x := by
    calc _ = 2*r x*x - (r x)^2 := by ring
         _ ≤ gain (r x) x := le_max_left ..
         _ ≤ _ := Finset.single_le_sum (f := fun u => gain u x) (fun u _ => le_max_right ..) (hr x)
  have pair (j : ℕ) : atomWeight M j * ((scale j)^2 + (-scale j)^2) -
      atomWeight M j * (((scale j)-r (scale j))^2 + ((-scale j)-r (-scale j))^2) ≤
      ∑ u ∈ Q, atomWeight M j * (gain u (scale j) + gain u (-scale j)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (atomWeight_nonneg M j)
    linarith [point (scale j),point (-scale j)]
  have total := Finset.sum_le_sum (s := range M) (fun j _ => pair j)
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at total
  have cap := Finset.sum_le_sum (s := Q) (fun u _ => one_codeword hm u)
  have norm : (∑ j ∈ range M, atomWeight M j * ((scale j)^2+(-scale j)^2)) = 1 := by
    simpa [expect,mean_zero] using variance_one hm
  have origin : 0 ≤ zeroWeight M * (0-r 0)^2 := mul_nonneg (zeroWeight_nonneg hm) (sq_nonneg _)
  rw [norm] at total
  have hc : (∑ _u ∈ Q, 3/(2*(M:ℝ))) = 3*(Q.card:ℝ)/(2*(M:ℝ)) := by simp; ring
  rw [hc] at cap; unfold expect; linarith


end DyadicQuantization

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DyadicQuantization

private noncomputable def atom (w x : ℝ) : Measure ℝ := ENNReal.ofReal w • Measure.dirac x

noncomputable def law (M : ℕ) : Measure ℝ := atom (zeroWeight M) 0 +
  ∑ j ∈ range M, (atom (atomWeight M j) (scale j) + atom (atomWeight M j) (-scale j))

private theorem integrable_atom (f : ℝ → ℝ) (w x : ℝ) : Integrable f (atom w x) :=
  (integrable_dirac (f := f) (a := x) (by finiteness)).smul_measure ENNReal.ofReal_ne_top

private theorem integral_atom (f : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    (∫ a, f a ∂(atom w x)) = w*f x := by
  simp [atom,integral_smul_measure,ENNReal.toReal_ofReal hw]

/-- Every real-valued function is integrable on this finite atomic law. -/
theorem integrable_law (M : ℕ) (f : ℝ → ℝ) : Integrable f (law M) := by
  apply Integrable.add_measure (integrable_atom ..)
  apply integrable_finsetSum_measure.mpr
  exact fun _ _ => (integrable_atom ..).add_measure (integrable_atom ..)

/-- The finite sums give the Bochner integral under the specified atomic law. -/
theorem integral_law {M : ℕ} (hm : 0 < M) (f : ℝ → ℝ) :
    (∫ x, f x ∂(law M)) = expect M f := by
  have integr (j : ℕ) : Integrable f
      (atom (atomWeight M j) (scale j) + atom (atomWeight M j) (-scale j)) :=
    (integrable_atom ..).add_measure (integrable_atom ..)
  rw [law, integral_add_measure (integrable_atom ..) (integrable_finsetSum_measure.mpr (fun j _ => integr j)),
    integral_finsetSum_measure (fun j _ => integr j), integral_atom _ (zeroWeight_nonneg hm)]
  unfold expect
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_add_measure (integrable_atom ..) (integrable_atom ..),
    integral_atom _ (atomWeight_nonneg ..), integral_atom _ (atomWeight_nonneg ..),mul_add]

theorem law_probability {M : ℕ} (hm : 0 < M) : IsProbabilityMeasure (law M) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa using (integral_law hm (fun _ => 1)).trans (normalized M)

theorem law_variance {M : ℕ} (hm : 0 < M) : variance id (law M) = 1 := by
  rw [variance_eq_integral aemeasurable_id, integral_law hm]
  change expect M (fun x => (x - ∫ a, id a ∂(law M))^2) = 1
  rw [integral_law hm id]
  exact variance_one hm

/-- For each fixed maximum number of codewords there are variance-one sources
with error arbitrarily close to 1 from below, simultaneously for all assignments.
Since this includes all nearest-codeword assignments satisfying any entropy bound,
the same lower bound holds for those quantizers. -/
theorem arbitrarily_close (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ variance id μ = 1 ∧
      ∀ Q : Finset ℝ, Q.card ≤ k → ∀ r : ℝ → ℝ, (∀ x, r x ∈ Q) →
        1-ε < ∫ x, (x-r x)^2 ∂μ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (3*(k:ℝ)/(2*ε))
  have hMpos : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  have hMN : 0 < M := by exact_mod_cast hMpos
  refine ⟨law M, law_probability hMN, law_variance hMN, ?_⟩
  intro Q hk r hr
  rw [integral_law hMN]
  apply lt_of_lt_of_le _ (distortion_lower_bound hMN Q r hr)
  have hk' : (Q.card:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hc := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp hM
  have hs : 3*(Q.card:ℝ)/(2*(M:ℝ)) < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  linarith


end DyadicQuantization

/-!
# Supremum for entropy-constrained nearest-codeword quantization

A quantizer is a Borel measurable choice of a nearest word from a nonempty finite
set. The entropy is the Shannon entropy in bits of its actual output labels.
For finite k≥1 and H≥0 the supremum over variance-one real laws is one. For
k≥2 and H≥1 every individual law has strictly smaller optimal distortion.
For H<1 the symmetric two-point law attains the supremum, and for k=1 every
variance-one law attains it. The last theorem unifies these cases.
-/

open MeasureTheory ProbabilityTheory Finset Set

namespace ScalarQuantization

/-- Finite-output Shannon entropy. Mathlib takes `negMulLog 0 = 0`. -/
noncomputable def outputEntropy (μ : Measure ℝ) (Q : Finset ℝ) (r : ℝ → ℝ) : ℝ :=
  (∑ u ∈ Q, Real.negMulLog (μ.real {x | r x = u})) / Real.log 2

def admissible (μ : Measure ℝ) (k : ℕ) (H : ℝ) (Q : Finset ℝ) (r : ℝ → ℝ) : Prop :=
  Q.Nonempty ∧ Q.card ≤ k ∧ Measurable r ∧ (∀ x, r x ∈ Q) ∧
    (∀ x, ∀ u ∈ Q, (x-r x)^2 ≤ (x-u)^2) ∧ outputEntropy μ Q r ≤ H

def errors (μ : Measure ℝ) (k : ℕ) (H : ℝ) : Set ℝ :=
  {d | ∃ Q r, admissible μ k H Q r ∧ d = ∫ x, (x - r x)^2 ∂μ}

noncomputable def optimal (μ : Measure ℝ) (k : ℕ) (H : ℝ) := sInf (errors μ k H)

def performances (k : ℕ) (H : ℝ) : Set ℝ :=
  {d | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ variance id μ = 1 ∧ d = optimal μ k H}

theorem errors_bounded (μ : Measure ℝ) (k : ℕ) (H : ℝ) : BddBelow (errors μ k H) := by
  refine ⟨0, ?_⟩; rintro d ⟨Q,r,_,rfl⟩
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem constant_available (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) : variance id μ ∈ errors μ k H := by
  classical
  let c : ℝ := ∫ x, id x ∂μ
  refine ⟨{c}, fun _ => c, ?_, variance_eq_integral aemeasurable_id⟩
  refine ⟨by simp, by simpa, measurable_const, by simp, ?_, ?_⟩
  · intro x u hu; simpa using (Finset.mem_singleton.mp hu ▸ le_refl ((x-u)^2))
  · simpa [outputEntropy] using hH

/-- A singleton at the mean obeys any nonnegative entropy budget. -/
theorem optimal_le_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) : optimal μ k H ≤ variance id μ :=
  csInf_le (errors_bounded ..) (constant_available μ hk hH)

/-- The supremum equals one for every finite positive k and nonnegative H. -/
theorem worst_case_supremum {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) :
    sSup (performances k H) = 1 := by
  have nonempty : (performances k H).Nonempty := by
    exact ⟨_, DyadicQuantization.law 1, DyadicQuantization.law_probability (by decide),
      DyadicQuantization.law_variance (by decide), rfl⟩
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt nonempty
  · rintro _ ⟨μ, hμ, hv, rfl⟩
    let _ := hμ
    exact (optimal_le_variance μ hk hH).trans_eq hv
  · intro b hb
    let ε : ℝ := (1-b)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨μ,hμ,hv,lower⟩ := DyadicQuantization.arbitrarily_close k he
    let _ := hμ
    refine ⟨optimal μ k H, ⟨μ,hμ,hv,rfl⟩, ?_⟩
    apply lt_of_lt_of_le (b := 1-ε) (by dsimp [ε]; linarith)
    apply le_csInf ⟨_, constant_available μ hk hH⟩
    rintro _ ⟨Q,r,had,rfl⟩
    exact (lower Q had.2.1 r had.2.2.2.1).le

theorem binary_entropy_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) {s : ℝ} (hs : 0 < s) :
    outputEntropy μ {c-s,c+s} (binaryCode c s) =
      binaryEntropyBits (μ.real {x | binaryCode c s x = c-s}) := by
  classical
  have diff : c-s ≠ c+s := by linarith
  have evt : {x | binaryCode c s x = c+s} = {x | binaryCode c s x = c-s}ᶜ := by
    ext x; change (binaryCode c s x = c+s) ↔ ¬ binaryCode c s x = c-s
    rw [lower_label_iff hs]; by_cases h : x < c <;> simp [binaryCode, h, diff]
  have meas : MeasurableSet {x | binaryCode c s x = c-s} := by
    simp only [lower_label_iff hs]; exact measurableSet_lt measurable_id measurable_const
  simp [outputEntropy, diff, evt, probReal_compl_eq_one_sub meas,
    binaryEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- At entropy budget at least one bit and at least two allowed words,
no variance-one distribution attains the worst-case supremum. -/
theorem optimal_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ = 1)
    {k : ℕ} (hk : 2 ≤ k) {H : ℝ} (hH : 1 ≤ H) : optimal μ k H < 1 := by
  classical
  let c := ∫ x, id x ∂μ
  let s := ∫ x, |id x-c| ∂μ
  obtain ⟨hs,hcs,hcard,meas,mem,close,ent,herr,hlt⟩ := strict_binary_improvement μ id measurable_id hv hk hH
  have had : admissible μ k H {c-s,c+s} (binaryCode c s) := by
    refine ⟨by simp,hcard,meas,mem,?_,(binary_entropy_eq μ c hs).le.trans ent⟩
    intro x u hu
    rw [code_is_nearest hs.le]
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact min_le_left ..
    · obtain rfl := Finset.mem_singleton.mp h; exact min_le_right ..
  apply lt_of_le_of_lt (csInf_le (errors_bounded μ k H) (show 1-s^2 ∈ errors μ k H from
    ⟨_, _, had, herr.symm⟩)) hlt


/-- A one-word code recovers the same real number for every input. -/
theorem one_code_optimal (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ = 1)
    {H : ℝ} (hH : 0 ≤ H) : optimal μ 1 H = 1 := by
  apply le_antisymm ((optimal_le_variance μ (by decide) hH).trans_eq hv)
  apply le_csInf ⟨_, constant_available μ (by decide) hH⟩
  rintro _ ⟨Q,r,had,rfl⟩
  let c := r 0
  have eqn (x : ℝ) : r x = c := Finset.card_le_one.mp had.2.1 _ (had.2.2.2.1 x) _ (had.2.2.2.1 0)
  have hX := memLp_two_of_variance_ne_zero (μ := μ) (X := id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hy : MemLp (fun x : ℝ => x-c) 2 μ := hX.sub (memLp_const c)
  have hvar := variance_sub_const (μ := μ) (X := id) measurable_id.aestronglyMeasurable c
  change variance (fun x : ℝ => x-c) μ = variance id μ at hvar
  rw [hv, variance_eq_sub hy] at hvar
  change (∫ x, (x-c)^2 ∂μ) - (∫ x, x-c ∂μ)^2 = 1 at hvar
  simp_rw [eqn]
  nlinarith [sq_nonneg (∫ x, x-c ∂μ)]

/-- Uniform probability on the two values −1 and +1. -/
noncomputable def fairSigns : Measure ℝ :=
  ENNReal.ofReal (1/2) • Measure.dirac (-1) + ENNReal.ofReal (1/2) • Measure.dirac 1

private theorem fair_integral (f : ℝ → ℝ) : (∫ x, f x ∂fairSigns) = (f (-1) + f 1)/2 := by
  have hi (t : ℝ) : Integrable f (ENNReal.ofReal (1/2) • Measure.dirac t) :=
    (integrable_dirac (f := f) (a := t) (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [fairSigns,integral_add_measure (hi _) (hi _)]
  simp [integral_smul_measure]; ring

instance : IsProbabilityMeasure fairSigns := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa using fair_integral (fun _ => 1)

theorem fair_variance : variance id fairSigns = 1 := by
  rw [variance_eq_integral aemeasurable_id, fair_integral id, fair_integral]; norm_num

private theorem separated_entropy (Q : Finset ℝ) (r : ℝ → ℝ) (hm : Measurable r)
    (hL : r (-1) ∈ Q) (hR : r 1 ∈ Q) (hd : r (-1) ≠ r 1) : outputEntropy fairSigns Q r = 1 := by
  classical
  have prob (u : ℝ) : fairSigns.real {x | r x = u} =
      ((if r (-1) = u then 1 else 0) + (if r 1 = u then 1 else 0))/2 := by
    have hs : MeasurableSet {x | r x = u} := hm (measurableSet_singleton u)
    rw [← integral_indicator_one hs, fair_integral]
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  let L := Real.negMulLog ((2:ℝ)⁻¹)
  have term (u : ℝ) : Real.negMulLog (fairSigns.real {x | r x = u}) =
      (if u = r (-1) then L else 0) + (if u = r 1 then L else 0) := by
    rw [prob]
    by_cases h₁ : u = r (-1) <;> by_cases h₂ : u = r 1 <;> simp_all [eq_comm, L]
  have mass : L+L = Real.log 2 := by
    rw [← Real.binEntropy_two_inv, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num [L]
  unfold outputEntropy
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp [hL, hR, mass]; norm_num

/-- For entropy budgets below one bit the Rademacher law attains the supremum. -/
theorem fair_attains {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (h0 : 0 ≤ H) (h1 : H < 1) :
    optimal fairSigns k H = 1 := by
  apply le_antisymm ((optimal_le_variance fairSigns hk h0).trans_eq fair_variance)
  apply le_csInf ⟨_, constant_available fairSigns hk h0⟩
  rintro _ ⟨Q,r,had,rfl⟩
  have eqn : r (-1) = r 1 := by
    by_contra hd
    have e := separated_entropy Q r had.2.2.1 (had.2.2.2.1 _) (had.2.2.2.1 _) hd
    linarith [had.2.2.2.2.2]
  rw [fair_integral,eqn]
  nlinarith [sq_nonneg (r 1)]


/-- The set of maximizing probability laws in the question. -/
def maximizers (k : ℕ) (H : ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ variance id μ = 1 ∧
    IsGreatest (performances k H) (optimal μ k H)}

theorem mem_maximizers_iff {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) (μ : Measure ℝ) :
    μ ∈ maximizers k H ↔ IsProbabilityMeasure μ ∧ variance id μ = 1 ∧ optimal μ k H = 1 := by
  constructor
  · rintro ⟨hm,hv,hg⟩
    exact ⟨hm,hv,hg.csSup_eq.symm.trans (worst_case_supremum hk hH)⟩
  · rintro ⟨hm,hv,hj⟩
    refine ⟨hm,hv, ⟨⟨μ,hm,hv,rfl⟩, ?_⟩⟩
    rintro _ ⟨ν, hν, hV, rfl⟩
    let _ := hν
    exact (optimal_le_variance ν hk hH).trans_eq (hV.trans hj.symm)

/-- For finite k≥1 and H≥0 the argmax is empty exactly in the regime k≥2 and H≥1. -/
theorem argmax_empty_iff {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 ≤ H) :
    maximizers k H = ∅ ↔ 2 ≤ k ∧ 1 ≤ H := by
  constructor
  · intro empty
    by_contra h
    have member : fairSigns ∈ maximizers k H := by
      apply (mem_maximizers_iff hk hH _).mpr
      refine ⟨inferInstance, fair_variance, ?_⟩
      by_cases h2 : 2 ≤ k
      · exact fair_attains hk hH (lt_of_not_ge fun one => h ⟨h2,one⟩)
      · obtain rfl : k = 1 := by omega
        exact one_code_optimal _ fair_variance hH
    rw [empty] at member
    exact member
  · rintro ⟨h2, h1⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro μ hmem
    obtain ⟨prob,hv,he⟩ := (mem_maximizers_iff hk hH μ).mp hmem
    let _ := prob
    exact (optimal_lt_one μ hv h2 h1).ne he


end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal
namespace ScalarQuantization

def unaffordableCuts (μ : Measure ℝ) (H : ℝ) : Prop :=
  ∀ t : ℝ, μ {t} = 0 → 0 < μ.real (Iio t) → μ.real (Iio t) < 1 →
    H < binaryEntropyBits (μ.real (Iio t))

private theorem mass_pos_of_real_pos {μ : Measure ℝ} {A : Set ℝ} (h : 0 < μ.real A) :
    0 < μ A := by
  by_contra! hz
  have e := le_antisymm hz bot_le
  simp [Measure.real,e] at h

/-- A nontrivial atom-free cut within budget yields a strictly better two-level code,
even when its threshold differs from the mean. -/
theorem affordable_cut_improves (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hv : variance id μ = 1) {k : ℕ} (hk : 2 ≤ k) {H t : ℝ}
    (ht : μ {t} = 0) (hl : 0 < μ.real (Iio t)) (hr : μ.real (Iio t) < 1)
    (hH : binaryEntropyBits (μ.real (Iio t)) ≤ H) : optimal μ k H < 1 := by
  classical
  let Z := fun x : ℝ => x-t
  let Y := fun x : ℝ => |Z x|
  let m := ∫ x, Z x ∂μ
  let s := ∫ x, Y x ∂μ
  have hX := memLp_two_of_variance_ne_zero (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hZ : MemLp Z 2 μ := hX.sub (memLp_const t)
  have hY : MemLp Y 2 μ := by simpa only [Y, Real.norm_eq_abs] using hZ.norm
  have hZi := hZ.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hYi := hY.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have lmass := mass_pos_of_real_pos hl
  have rmass : 0 < μ (Ioi t) := by
    apply mass_pos_of_real_pos
    have e := probReal_compl_eq_one_sub (μ:=μ) (s:=Iio t) measurableSet_Iio
    rw [compl_Iio] at e
    change 0 < (μ (Ioi t)).toReal
    rw [measure_congr (Ioi_ae_eq_Ici' ht)]
    change 0 < μ.real (Ici t)
    linarith
  have h₁ : 0 < ∫ x, (Y x-Z x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (le_abs_self _)) (hYi.sub hZi)).mpr
    apply lt_of_lt_of_le lmass (measure_mono _)
    intro x hx
    have hneg : Z x < 0 := sub_neg.mpr hx
    change |Z x|-Z x ≠ 0
    rw [abs_of_neg hneg]; linarith
  have h₂ : 0 < ∫ x, (Y x+Z x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => by change 0 ≤ |Z x|+Z x; linarith [neg_le_abs (Z x)]) (hYi.add hZi)).mpr
    apply lt_of_lt_of_le rmass (measure_mono _)
    intro x hx
    have hpos : 0 < Z x := sub_pos.mpr hx
    change |Z x|+Z x ≠ 0
    rw [abs_of_pos hpos]; linarith
  rw [integral_sub hYi hZi] at h₁
  rw [integral_add hYi hZi] at h₂
  change 0 < s-m at h₁; change 0 < s+m at h₂
  have hs : 0 < s := by linarith
  have varZ : variance Z μ = 1 := (variance_sub_const (X:=id) (μ:=μ) measurable_id.aestronglyMeasurable t).trans hv
  rw [variance_eq_sub hZ] at varZ
  change (∫ x, (Z x)^2 ∂μ) - m^2 = 1 at varZ
  have err : (∫ x, (x-binaryCode t s x)^2 ∂μ) = 1+m^2-s^2 := by
    calc _ = ∫ x, (Y x-s)^2 ∂μ := by simp_rw [code_dist_sq]; rfl
         _ = variance Y μ := (variance_eq_integral hY.aemeasurable).symm
         _ = _ := by
           rw [variance_eq_sub hY]
           change (∫ x, (|Z x|)^2 ∂μ)-s^2 = _
           simp_rw [sq_abs]; linarith
  have had : admissible μ k H {t-s,t+s} (binaryCode t s) := by
    refine ⟨by simp, ?_, Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const,
      ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le ..).trans (by simpa using hk)
    · intro x; unfold binaryCode; split <;> simp
    · intro x u hu; rw [code_is_nearest hs.le]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact min_le_left ..
      · obtain rfl := Finset.mem_singleton.mp hu; exact min_le_right ..
    · rw [binary_entropy_eq μ t hs]
      have eqn : {x | binaryCode t s x = t-s} = Iio t := by ext x; exact lower_label_iff hs
      simpa only [eqn] using hH
  have contains : 1+m^2-s^2 ∈ errors μ k H := ⟨_, _, had, err.symm⟩
  apply lt_of_le_of_lt (csInf_le (errors_bounded μ k H) contains)
  nlinarith [mul_pos h₁ h₂]

/-- Necessary threshold condition for a maximizing law with at least two words. -/
theorem cuts_of_maximizer (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ = 1)
    {k : ℕ} (hk : 2 ≤ k) {H : ℝ} (opt : optimal μ k H = 1) : unaffordableCuts μ H := by
  intro t ht hl hr
  by_contra! h
  exact (affordable_cut_improves μ hv hk ht hl hr h).ne opt

end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Finset Set
namespace ScalarQuantization

theorem fiber_masses (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ → ℝ) (hr : Measurable r)
    (A : Finset ℝ) : μ.real {x | r x ∈ A} = ∑ u ∈ A, μ.real {x | r x = u} := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have s : {x | r x ∈ insert a A} = {x | r x = a} ∪ {x | r x ∈ A} := by ext; simp
    have dis : Disjoint {x | r x = a} {x | r x ∈ A} := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact ha (hx ▸ hy)
    rw [s,measureReal_union dis (hr A.measurableSet),ih,Finset.sum_insert ha]

private theorem entropy_merge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a+b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hb.eq_or_lt with rfl | hb
  · simp
  have l := Real.log_le_log ha (le_add_of_nonneg_right hb.le)
  have r := Real.log_le_log hb (le_add_of_nonneg_left ha.le)
  simp only [Real.negMulLog_eq_neg]
  nlinarith [mul_le_mul_of_nonneg_left l ha.le,mul_le_mul_of_nonneg_left r hb.le]

private theorem entropy_merge_many {ι : Type*} (A : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Real.negMulLog (∑ i ∈ A, w i) ≤ ∑ i ∈ A, Real.negMulLog (w i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (entropy_merge (hw a) (Finset.sum_nonneg (fun i _ => hw i))).trans (add_le_add (le_refl _) ih)

/-- Grouping any subset of the labels yields a binary law of at most the original entropy. -/
theorem entropy_grouping (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ → ℝ) (hr : Measurable r)
    (Q A : Finset ℝ) (hA : A ⊆ Q) (hQ : ∀ x, r x ∈ Q) :
    binaryEntropyBits (μ.real {x | r x ∈ A}) ≤ outputEntropy μ Q r := by
  classical
  let w (u : ℝ) := μ.real {x | r x = u}
  have hw (u : ℝ) : 0 ≤ w u := ENNReal.toReal_nonneg
  have whole : ∑ u ∈ Q, w u = 1 := by
    rw [show (∑ u ∈ Q, w u) = μ.real {x | r x ∈ Q} from (fiber_masses μ r hr Q).symm]
    simp [hQ]
  have splitMass : (∑ u ∈ Q \ A, w u) + ∑ u ∈ A, w u = 1 := (Finset.sum_sdiff hA).trans whole
  have splitEntropy := Finset.sum_sdiff (f:=fun u => Real.negMulLog (w u)) hA
  unfold binaryEntropyBits outputEntropy
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, fiber_masses μ r hr A]
  change Real.negMulLog (∑ u ∈ A, w u) + Real.negMulLog (1-∑ u ∈ A, w u) ≤ _
  rw [show 1-(∑ u ∈ A,w u) = ∑ u ∈ Q \ A,w u by linarith]
  linarith [entropy_merge_many A w hw,entropy_merge_many (Q\A) w hw]

/-- Binary entropy increases up to one half. -/
theorem entropy_small_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    binaryEntropyBits a ≤ binaryEntropyBits b := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ha, by linarith⟩ ⟨ha.trans hab, by linarith⟩ hab

end ScalarQuantization
end

section

open MeasureTheory Set

namespace ScalarQuantization

theorem atom_free_between (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a<b) :
    ∃ t ∈ Ioo a b, μ {t} = 0 := by
  have hc : Set.Countable {t : ℝ | 0<μ {t}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _) (by
      intro x y hxy
      simpa using hxy)
  have hd : Dense ({t : ℝ | 0<μ {t}}ᶜ) := hc.dense_compl ℝ
  obtain ⟨t,hc',ht⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hab)
  exact ⟨t,ht,by simpa using hc'⟩

theorem atom_free_left (μ : Measure ℝ) [IsFiniteMeasure μ] {b : ℝ}
    (h : 0 < μ (Iio b)) : ∃ t<b, μ {t} = 0 ∧ 0 < μ (Iio t) := by
  have lab : Iio b = ⋃ q : {q : ℚ // (q:ℝ)<b}, Iio (q.val:ℝ) := by
    ext x
    simp only [mem_Iio,mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q,hq,hqb⟩ := exists_rat_btwn hx
      exact ⟨⟨q,hqb⟩,hq⟩
    · rintro ⟨q,hq⟩
      exact hq.trans q.property
  have hh : ∃ q : {q : ℚ // (q:ℝ)<b}, 0<μ (Iio (q.val:ℝ)) := by
    by_contra! hn
    have hz : ∀ q : {q : ℚ // (q:ℝ)<b}, μ (Iio (q.val:ℝ)) = 0 :=
      fun q => le_antisymm (hn q) bot_le
    rw [lab,measure_iUnion_null hz] at h
    exact (lt_irrefl _) h
  obtain ⟨q,hq⟩ := hh
  obtain ⟨t,ht,ht0⟩ := atom_free_between μ q.property
  exact ⟨t,ht.2,ht0,lt_of_lt_of_le hq (measure_mono (Iio_subset_Iio ht.1.le))⟩

theorem atom_free_right (μ : Measure ℝ) [IsFiniteMeasure μ] {b : ℝ}
    (h : 0 < μ (Ioi b)) : ∃ t>b, μ {t} = 0 ∧ 0 < μ (Ioi t) := by
  have lab : Ioi b = ⋃ q : {q : ℚ // b<(q:ℝ)}, Ioi (q.val:ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q,hbq,hqx⟩ := exists_rat_btwn hx
      exact ⟨⟨q,hbq⟩,hqx⟩
    · rintro ⟨q,hq⟩
      exact q.property.trans hq
  have hh : ∃ q : {q : ℚ // b<(q:ℝ)}, 0<μ (Ioi (q.val:ℝ)) := by
    by_contra! hn
    have hz : ∀ q : {q : ℚ // b<(q:ℝ)}, μ (Ioi (q.val:ℝ)) = 0 :=
      fun q => le_antisymm (hn q) bot_le
    rw [lab,measure_iUnion_null hz] at h
    exact (lt_irrefl _) h
  obtain ⟨q,hq⟩ := hh
  obtain ⟨t,ht,ht0⟩ := atom_free_between μ q.property
  exact ⟨t,ht.1,ht0,lt_of_lt_of_le hq (measure_mono (Ioi_subset_Ioi ht.2.le))⟩

end ScalarQuantization
end

section
open MeasureTheory ProbabilityTheory Set Filter

namespace ScalarQuantization

/-- Positive mass above the mean cannot be balanced if there is no mass below. -/
theorem mass_left_of_mean_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (id : ℝ → ℝ) μ) {b : ℝ}
    (hc : (∫ x : ℝ, x ∂μ) ≤ b) (hp : 0<μ (Ioi b)) : 0<μ (Iio b) := by
  by_contra! hn
  have hge : ∀ᵐ x ∂μ, b≤x := by
    rw [ae_iff]
    simp only [not_le]
    convert le_antisymm hn bot_le using 2
    ext x; rfl
  have integ : Integrable (fun x : ℝ => x-b) μ := hi.sub (integrable_const b)
  have hpos : 0<(∫ x : ℝ, x-b ∂μ) := by
    apply (integral_pos_iff_support_of_nonneg_ae (hge.mono fun x hx => sub_nonneg.mpr hx) integ).2
    apply lt_of_lt_of_le hp (measure_mono ?_)
    intro x hx
    exact sub_ne_zero.mpr (ne_of_gt hx)
  have hfun : Integrable (fun x : ℝ => x) μ := hi
  rw [integral_sub hfun (integrable_const b),integral_const] at hpos
  simp at hpos
  linarith

theorem mass_right_of_le_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (id : ℝ → ℝ) μ) {b : ℝ}
    (hc : b ≤ (∫ x : ℝ, x ∂μ)) (hp : 0<μ (Iio b)) : 0<μ (Ioi b) := by
  by_contra! hn
  have hle : ∀ᵐ x ∂μ, x≤b := by
    rw [ae_iff]
    simp only [not_le]
    convert le_antisymm hn bot_le using 2
    ext x; rfl
  have integ : Integrable (fun x : ℝ => b-x) μ := (integrable_const b).sub hi
  have hpos : 0<(∫ x : ℝ, b-x ∂μ) := by
    apply (integral_pos_iff_support_of_nonneg_ae (hle.mono fun x hx => sub_nonneg.mpr hx) integ).2
    apply lt_of_lt_of_le hp (measure_mono ?_)
    intro x hx
    exact sub_ne_zero.mpr (ne_of_gt hx)
  have hfun : Integrable (fun x : ℝ => x) μ := hi
  rw [integral_sub (integrable_const b) hfun,integral_const] at hpos
  simp at hpos
  linarith

theorem positive_winner (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : variance id μ=1)
    {Q : Finset ℝ} {r : ℝ → ℝ} {v : ℝ} (vQ : v∈Q)
    (mem : ∀ x,r x∈Q) (near : ∀ x, ∀ w∈Q, (x-r x)^2 ≤ (x-w)^2)
    (err : (∫ x, (x-r x)^2 ∂μ)<1) :
    ∃ w∈Q, 0<μ {x : ℝ | (x-w)^2 < (x-v)^2} := by
  classical
  by_contra! hn
  have hall (w : Q) : ∀ᵐ x ∂μ, (x-v)^2 ≤ (x-w.val)^2 := by
    rw [ae_iff]
    simpa only [not_le] using (le_antisymm (hn w w.property) bot_le)
  have he : (fun x : ℝ => (x-r x)^2) =ᵐ[μ] fun x => (x-v)^2 := by
    filter_upwards [ae_all_iff.mpr hall] with x hx
    exact le_antisymm (near x v vQ) (hx ⟨r x,mem x⟩)
  rw [integral_congr_ae he] at err
  have mem2 := memLp_two_of_variance_ne_zero (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hy : MemLp (fun x : ℝ => x-v) 2 μ := mem2.sub (memLp_const v)
  have hh := variance_sub_const (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable v
  change variance (fun x : ℝ => x-v) μ = variance id μ at hh
  rw [hv,variance_eq_sub hy] at hh
  change (∫ x, (x-v)^2 ∂μ) - (∫ x, x-v ∂μ)^2 = 1 at hh
  nlinarith [sq_nonneg (∫ x, x-v ∂μ)]

end ScalarQuantization
end

section
open Finset

namespace ScalarQuantization

theorem sq_order_left {a b x : ℝ} (hab : a<b) :
    (x-a)^2 < (x-b)^2 ↔ x < (a+b)/2 := by
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (show 0≤2*x-a-b by linarith)]
  · intro h
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0<a+b-2*x by linarith)]

theorem sq_order_right {a b x : ℝ} (hab : a<b) :
    (x-b)^2 < (x-a)^2 ↔ (a+b)/2 < x := by
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (show 0≤a+b-2*x by linarith)]
  · intro h
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0<2*x-a-b by linarith)]

/-- Classification everywhere except the boundary itself is independent of tie resolution. -/
theorem adjacent_partition {Q : Finset ℝ} {u z : ℝ} (hu : u∈Q) (hz : z∈Q) (ord : u<z)
    (gap : ∀ a∈Q, u<a → z≤a) (r : ℝ → ℝ) (mem : ∀ x, r x∈Q)
    (nearest : ∀ x, ∀ a∈Q, (x-r x)^2≤(x-a)^2) :
    (∀ x, x<(u+z)/2 → r x≤u) ∧ (∀ x, (u+z)/2<x → u<r x) := by
  constructor
  · intro x hx
    by_contra! h
    have lo := gap _ (mem x) h
    have lt := (sq_order_left h).2 (by linarith : x < (u + r x)/2)
    linarith [nearest x u hu]
  · intro x hx
    by_contra! h
    have lt := (sq_order_right (lt_of_le_of_lt h ord)).2 (by linarith : (r x+z)/2<x)
    linarith [nearest x z hz]

/-- If w right of the codeword v used for the mean is strictly better for x, then x
lies to the right of the next adjacent boundary. The mean lies on its other side. -/
theorem next_boundary {Q : Finset ℝ} {v w c : ℝ} (hw : w∈Q) (hvw : v<w)
    (mean_nearest : ∀ a∈Q, (c-v)^2 ≤ (c-a)^2) :
    ∃ z∈Q, v<z ∧ (∀ a∈Q, v<a → z≤a) ∧ c≤(v+z)/2 ∧
      ∀ x, (x-w)^2 < (x-v)^2 → (v+z)/2<x := by
  classical
  let A := Q.filter (v < ·)
  have h : A.Nonempty := ⟨w,mem_filter.mpr ⟨hw,hvw⟩⟩
  let z := A.min' h
  obtain ⟨hz,hvz⟩ := mem_filter.mp (min'_mem A h)
  have gap : ∀ a∈Q, v<a → z≤a := fun a ha hv => min'_le A a (mem_filter.mpr ⟨ha,hv⟩)
  refine ⟨z,hz,hvz,gap,?_,?_⟩
  · exact le_of_not_gt (fun hh => (not_lt_of_ge (mean_nearest z hz)) ((sq_order_right hvz).2 hh))
  · intro x hx
    have hh := (sq_order_right hvw).mp hx
    have hh' := gap w hw hvw
    linarith

theorem prev_boundary {Q : Finset ℝ} {v w c : ℝ} (hw : w∈Q) (hwv : w<v)
    (mean_nearest : ∀ a∈Q, (c-v)^2 ≤ (c-a)^2) :
    ∃ u∈Q, u<v ∧ (∀ a∈Q, u<a → v≤a) ∧ (u+v)/2≤c ∧
      ∀ x, (x-w)^2 < (x-v)^2 → x<(u+v)/2 := by
  classical
  let A := Q.filter (· < v)
  have h : A.Nonempty := ⟨w,mem_filter.mpr ⟨hw,hwv⟩⟩
  let u := A.max' h
  obtain ⟨hu,huv⟩ := mem_filter.mp (max'_mem A h)
  have maxle : ∀ a∈Q, a<v → a≤u := fun a ha hav => le_max' A a (mem_filter.mpr ⟨ha,hav⟩)
  refine ⟨u,hu,huv,?_,?_,?_⟩
  · intro a ha hua
    exact le_of_not_gt fun hav => (not_lt_of_ge (maxle _ ha hav)) hua
  · exact le_of_not_gt (fun hh => (not_lt_of_ge (mean_nearest u hu)) ((sq_order_left huv).2 hh))
  · intro x hx
    have hh := (sq_order_left hwv).mp hx
    have hh' := maxle w hw hwv
    linarith

end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Set Filter
namespace ScalarQuantization

private theorem realPos {μ : Measure ℝ} [IsFiniteMeasure μ] {a : Set ℝ} (hp : 0<μ a) : 0<μ.real a :=
  ENNReal.toReal_pos hp.ne' (measure_ne_top μ a)

private theorem opposite_tails (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : μ {t}=0) : μ.real (Iio t) = 1-μ.real (Ioi t) := by
  have dis : Disjoint (Iio t) {t} := by
    apply Set.disjoint_left.mpr; intro x hx hs
    exact (ne_of_lt hx) (Set.mem_singleton_iff.mp hs)
  have eq : Iic t = Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
  have he : μ.real (Iic t) = μ.real (Iio t) := by
    rw [eq,measureReal_union dis (measurableSet_singleton t)]
    simp [Measure.real,ht]
  have hc := measureReal_compl (μ:=μ) measurableSet_Ioi (s:=Ioi t)
  simpa [compl_Ioi,he] using hc

/-- A boundary with positive mass on both sides yields a feasible non-atomic cut. -/
theorem affordable_boundary (μ : Measure ℝ) [IsProbabilityMeasure μ] {Q : Finset ℝ}
    {r : ℝ → ℝ} (hr : Measurable r) (hmem : ∀ x,r x∈Q) {H : ℝ}
    (hH : outputEntropy μ Q r ≤ H) {u b : ℝ}
    (left : ∀ x, x<b → r x≤u) (right : ∀ x, b<x → u<r x)
    (ml : 0<μ (Iio b)) (mr : 0<μ (Ioi b)) :
    ∃ t, μ {t}=0 ∧ 0<μ.real (Iio t) ∧ μ.real (Iio t)<1 ∧
      binaryEntropyBits (μ.real (Iio t))≤H := by
  classical
  let A := Q.filter (·≤u)
  let S := {x : ℝ | r x ∈ A}
  have mS : MeasurableSet S := hr A.measurableSet
  have leftS : Iio b ⊆ S := fun x hx => Finset.mem_filter.mpr ⟨hmem x,left x hx⟩
  have rightS : Ioi b ⊆ Sᶜ := by
    intro x hx hs
    exact (not_le_of_gt (right x hx)) (Finset.mem_filter.mp hs).2
  have ent := (entropy_grouping μ r hr Q A (Finset.filter_subset _ _) hmem).trans hH
  change binaryEntropyBits (μ.real S)≤H at ent
  by_cases hs : μ.real S ≤ 1/2
  · obtain ⟨t,ht,h0,hp⟩ := atom_free_left μ ml
    have cut : μ.real (Iio t) ≤ μ.real S := measureReal_mono ((Iio_subset_Iio ht.le).trans leftS)
    refine ⟨t,h0,realPos hp,by linarith,(entropy_small_mono (measureReal_nonneg) cut hs).trans ent⟩
  · obtain ⟨t,ht,h0,hp⟩ := atom_free_right μ mr
    have cut : μ.real (Ioi t) ≤ μ.real Sᶜ := measureReal_mono ((Ioi_subset_Ioi ht.le).trans rightS)
    have hcomp : μ.real Sᶜ = 1 - μ.real S := by simpa using (measureReal_compl (μ:=μ) mS)
    rw [hcomp] at cut
    have hft := opposite_tails μ h0
    have hpos := realPos hp
    have hB := entropy_small_mono (measureReal_nonneg) cut (by linarith : 1-μ.real S≤1/2)
    have sym (p : ℝ) : binaryEntropyBits (1-p) = binaryEntropyBits p := by
      simp [binaryEntropyBits,Real.binEntropy_one_sub]
    rw [sym] at hB
    exact ⟨t,h0,by linarith,by linarith,by rw [hft,sym]; exact hB.trans ent⟩

end ScalarQuantization
end

section

open MeasureTheory ProbabilityTheory Set

namespace ScalarQuantization

theorem cut_of_improving_quantizer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hv : variance id μ=1) {k : ℕ} {H : ℝ} {Q : Finset ℝ} {r : ℝ → ℝ}
    (adm : admissible μ k H Q r) (err : (∫ x, (x-r x)^2 ∂μ)<1) :
    ∃ t, μ {t}=0 ∧ 0<μ.real (Iio t) ∧ μ.real (Iio t)<1 ∧
        binaryEntropyBits (μ.real (Iio t))≤H := by
  obtain ⟨_,_,hr,mem,near,ent⟩ := adm
  let c : ℝ := ∫ x : ℝ, x ∂μ
  let v := r c
  have vQ := mem c
  have nearest : ∀ a∈Q, (c-v)^2≤(c-a)^2 := near c
  obtain ⟨w,hw,hp⟩ := positive_winner μ hv (v:=v) vQ mem near err
  have hX := memLp_two_of_variance_ne_zero (μ:=μ) (X:=id) measurable_id.aestronglyMeasurable (by rw [hv]; norm_num)
  have hint : Integrable (id : ℝ → ℝ) μ := hX.integrable (by norm_num)
  rcases lt_trichotomy w v with hwv | eq | hvw
  · obtain ⟨u,hu,huv,gap,cm,sub⟩ := prev_boundary hw hwv nearest
    have ml : 0<μ (Iio ((u+v)/2)) := lt_of_lt_of_le hp (measure_mono sub)
    have mr := mass_right_of_le_mean μ hint cm ml
    obtain ⟨left,right⟩ := adjacent_partition hu vQ huv gap r mem near
    exact affordable_boundary μ hr mem ent left right ml mr
  · rw [eq] at hp
    simp at hp
  · obtain ⟨z,hz,hvz,gap,cm,sub⟩ := next_boundary hw hvw nearest
    have mr : 0<μ (Ioi ((v+z)/2)) := lt_of_lt_of_le hp (measure_mono sub)
    have ml := mass_left_of_mean_le μ hint cm mr
    obtain ⟨left,right⟩ := adjacent_partition vQ hz hvz gap r mem near
    exact affordable_boundary μ hr mem ent left right ml mr

theorem optimal_eq_of_unaffordable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hv : variance id μ=1) {k : ℕ} (hk : 1≤k) {H : ℝ} (hH : 0≤H)
    (cuts : unaffordableCuts μ H) : optimal μ k H=1 := by
  apply le_antisymm ((optimal_le_variance μ hk hH).trans_eq hv)
  have nonempty : (errors μ k H).Nonempty := by
    classical
    let c : ℝ := ∫ x, id x ∂μ
    refine ⟨variance id μ,{c},fun _ => c,?_,variance_eq_integral aemeasurable_id⟩
    refine ⟨by simp,by simpa,measurable_const,by simp,?_,?_⟩
    · intro x u hu
      obtain rfl := Finset.mem_singleton.mp hu
      rfl
    · simpa [outputEntropy] using hH
  apply le_csInf nonempty
  rintro d ⟨Q,r,had,rfl⟩
  by_contra! h
  obtain ⟨t,h0,hl,hr,he⟩ := cut_of_improving_quantizer μ hv had h
  exact (not_lt_of_ge he) (cuts t h0 hl hr)

theorem complete_worst_sources {k : ℕ} (hk : 1≤k) {H : ℝ} (hH : 0≤H) :
    maximizers k H = {μ : Measure ℝ | IsProbabilityMeasure μ ∧ variance id μ=1 ∧
      (k=1 ∨ unaffordableCuts μ H)} := by
  ext μ
  rw [mem_maximizers_iff hk hH]
  constructor
  · rintro ⟨hprob,hv,ho⟩
    have := hprob
    refine ⟨hprob,hv,?_⟩
    by_cases one : k=1
    · exact Or.inl one
    · exact Or.inr (cuts_of_maximizer μ hv (by omega : 2≤k) ho)
  · rintro ⟨hprob,hv,one|cuts⟩
    · have := hprob
      subst k
      exact ⟨hprob,hv,one_code_optimal μ hv hH⟩
    · have := hprob
      exact ⟨hprob,hv,optimal_eq_of_unaffordable μ hv hk hH cuts⟩

end ScalarQuantization
end

namespace QuantizationLink

open MeasureTheory ProbabilityTheory

theorem unit_iff (μ : Measure ℝ) : OMA.S_mo_410457.unitSource μ ↔
    IsProbabilityMeasure μ ∧ variance id μ=1 := by
  constructor
  · rintro ⟨p,_,v⟩
    exact ⟨p,v⟩
  · rintro ⟨p,v⟩
    have := p
    exact ⟨p,memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable (by rw [v]; norm_num),v⟩

theorem worst_eq (k : ℕ) (H : ℝ) : OMA.S_mo_410457.worst k H =
    sSup (ScalarQuantization.performances k H) := by
  unfold OMA.S_mo_410457.worst
  congr 1
  ext d
  constructor
  · rintro ⟨μ,hu,h⟩
    obtain ⟨p,v⟩ := (unit_iff μ).mp hu
    exact ⟨μ,p,v,h⟩
  · rintro ⟨μ,p,v,h⟩
    exact ⟨μ,(unit_iff μ).mpr ⟨p,v⟩,h⟩

end QuantizationLink

theorem OMA.solution : type_of% @OMA.S_mo_410457.main := by
  intro k hk H hH
  have wr := (QuantizationLink.worst_eq k H).trans (ScalarQuantization.worst_case_supremum hk hH)
  refine ⟨wr,?_⟩
  ext μ
  change (OMA.S_mo_410457.unitSource μ ∧ OMA.S_mo_410457.distortion μ k H =
      OMA.S_mo_410457.worst k H) ↔ (OMA.S_mo_410457.unitSource μ ∧
      (k=1 ∨ OMA.S_mo_410457.noAffordableCut μ H))
  rw [wr,QuantizationLink.unit_iff]
  have sets := ScalarQuantization.complete_worst_sources hk hH
  have individual := Set.ext_iff.mp sets μ
  rw [ScalarQuantization.mem_maximizers_iff hk hH] at individual
  change (MeasureTheory.IsProbabilityMeasure μ ∧ ProbabilityTheory.variance id μ = 1 ∧
      ScalarQuantization.optimal μ k H=1) ↔ (MeasureTheory.IsProbabilityMeasure μ ∧
      ProbabilityTheory.variance id μ=1 ∧ (k=1 ∨ ScalarQuantization.unaffordableCuts μ H)) at individual
  change ((MeasureTheory.IsProbabilityMeasure μ ∧ ProbabilityTheory.variance id μ=1) ∧
      ScalarQuantization.optimal μ k H=1) ↔ ((MeasureTheory.IsProbabilityMeasure μ ∧
      ProbabilityTheory.variance id μ=1) ∧ (k=1 ∨ ScalarQuantization.unaffordableCuts μ H))
  simpa only [and_assoc] using individual
