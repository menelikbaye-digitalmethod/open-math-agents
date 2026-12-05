import OMAReductions.R_oeis_a351510_R1
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
For OEIS A351510, the list recurrence computes the coefficients of the formal binomial
iterates. Their normalised coefficients stabilise. A uniform quadratic error estimate gives
a holomorphic limit, and Cauchy's formula identifies its coefficients with the stable ones.

Source: https://oeis.org/A351510 (Paul D. Hanna). The reduction outline is by minimumnz.
Credit: AI agents by Baris Ari.
-/

namespace A351510Series

open OMA.S_oeis_a351510 PowerSeries Finset

/-- The binomial coefficients of `(1 + X)^(-1/2)`. -/
def binom (j : ℕ) : ℚ := (-1 : ℚ) ^ j * (Nat.choose (2 * j) j : ℚ) / 4 ^ j

/-- Finite lists represent the coefficients below the truncation degree. -/
def Rep (d : ℕ) (l : List ℚ) (f : PowerSeries ℚ) : Prop :=
  ∀ k < d, l.getD k 0 = coeff k f

/-- The list lookup after mapping a range returns its indexed term. -/
private lemma getD_range {d k : ℕ} (hk : k < d) (f : ℕ → ℚ) :
    ((List.range d).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- Truncating multiplication uses exactly the coefficient convolution. -/
private lemma Rep.mul {d : ℕ} {l m : List ℚ} {f g : PowerSeries ℚ}
    (hl : Rep d l f) (hm : Rep d m g) : Rep d (mulCoeffs d l m) (f * g) := by
  intro k hk
  rw [mulCoeffs, getD_range hk, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => coeff p.1 f * coeff p.2 g)]
  exact sum_congr rfl (fun i hi => by
    rw [hl i (by simp only [mem_range] at hi; omega), hm (k - i) (by omega)])

/-- The partial binomial sum and the next power are the fold invariants. -/
private lemma fold_rep (d : ℕ) (l : List ℚ) (f : PowerSeries ℚ) (hl : Rep d l f) (m : ℕ) :
    let result := (List.range m).foldl (fun (s : List ℚ × List ℚ) j =>
      ((List.range d).map (fun k => s.1.getD k 0 + binom j * s.2.getD k 0),
        mulCoeffs d s.2 l)) (List.replicate d 0, unitCoeffs d)
    Rep d result.1 (∑ j ∈ range m, C (binom j) * f ^ j) ∧ Rep d result.2 (f ^ m) := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    constructor
    · intro k hk
      simp
    · intro k hk
      rw [unitCoeffs, getD_range hk]
      simp [coeff_one]
  | succ j ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · intro k hk
      rw [getD_range hk, ih.1 k hk, ih.2 k hk, sum_range_succ, map_add, coeff_C_mul]
    · rw [pow_succ]
      exact ih.2.mul hl

/-- The formal binomial sum is finite in each degree. -/
noncomputable def formalSqrt (h : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => coeff k (∑ j ∈ range (k + 1), C (binom j) * h ^ j))

/-- A list reciprocal-square-root matches the formal binomial expansion. -/
private lemma reciprocal_rep {d : ℕ} {l : List ℚ} {f : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (hl : Rep d l f) :
    Rep d (reciprocalSqrt d l) (formalSqrt f) := by
  intro k hk
  change ((List.range d).foldl (fun (s : List ℚ × List ℚ) j =>
    ((List.range d).map (fun k => s.1.getD k 0 + binom j * s.2.getD k 0),
      mulCoeffs d s.2 l)) (List.replicate d 0, unitCoeffs d)).1.getD k 0 = _
  rw [(fold_rep d l f hl d).1 k hk, formalSqrt, coeff_mk]
  simp only [map_sum]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro j hj hjk
  have hj' : k < j := by simp only [mem_range] at hjk; omega
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hf
  simp [coeff_C_mul, mul_pow, coeff_X_pow_mul', hj'.not_ge]

/-- Formal versions of the iterates, with stage zero added before the first reciprocal root. -/
noncomputable def formalStage : ℕ → PowerSeries ℚ
  | 0 => 0
  | m + 1 => formalSqrt (X * (C 4 * (formalStage m - 1)))

/-- Each list stage retains the exact coefficients of the corresponding formal iterate. -/
theorem stage_rep (d m : ℕ) : Rep d (stage d m) (formalStage (m + 1)) := by
  induction m with
  | zero =>
    apply reciprocal_rep (by simp [formalStage])
    intro k hk
    rw [getD_range hk]
    simp [formalStage, ← map_neg, mul_comm (X : PowerSeries ℚ),
      coeff_C_mul, coeff_X]
  | succ m ih =>
    apply reciprocal_rep (by simp [formalStage])
    intro k hk
    rw [getD_range hk]
    rcases k with _ | k
    · simp [coeff_zero_eq_constantCoeff]
    · have shift (p : PowerSeries ℚ) : coeff (k + 1) (X * p) = coeff k p := by
        simpa only [pow_one] using coeff_X_pow_mul p 1 k
      rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, shift, coeff_C_mul, map_sub, coeff_one,
        ih k (by omega)]
      simp

/-- The source coefficient comes from the exact formal iterate at stage `n + 1`. -/
theorem a_coeff (n : ℕ) : a n =
    -coeff (2 * n + 1) (formalStage (n + 1)) / (-2 : ℚ) ^ (n + 1) := by
  rw [a, stage_rep (2*n+2) n (2*n+1) (by omega)]

/-- The quadratic tail of the formal binomial expansion. -/
private noncomputable def sqrtTail : PowerSeries ℚ := PowerSeries.mk fun n => binom (n + 2)

/-- The finite coefficient sums implement formal substitution of the binomial series. -/
theorem formalSqrt_eq_subst {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    formalSqrt f = (PowerSeries.mk binom : PowerSeries ℚ).subst f := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  ext k
  rw [formalSqrt, coeff_mk, coeff_subst' hsub,
    finsum_eq_sum_of_support_subset (s := range (k + 1)) _]
  · simp [coeff_C_mul]
  · intro j hj
    by_contra h
    have hjk : k < j := by simp only [mem_coe, mem_range] at h; omega
    have e : coeff k (f^j) = 0 := by
      obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hf
      simp [mul_pow, coeff_X_pow_mul', hjk.not_ge]
    exact hj (by simp [e])

/-- Formal substitution preserves the constant, linear and quadratic parts. -/
private theorem formalSqrt_factor {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    formalSqrt f = 1 + C (-1 / 2) * f + f^2 * sqrtTail.subst f := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hbase : PowerSeries.mk binom = 1 + C (-1 / 2) * (X : PowerSeries ℚ) + X^2 * sqrtTail := by
    ext k
    simp only [coeff_mk, map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow_mul']
    rcases k with _ | _ | k
    · norm_num [binom, Nat.choose]
    · norm_num [binom, Nat.choose]
    · simp [sqrtTail, show 2 ≤ k + 1 + 1 by omega]
  rw [formalSqrt_eq_subst hf, hbase, ← coe_substAlgHom hsub, map_add, map_add, map_one,
    map_mul, map_mul, map_pow,
    substAlgHom_X hsub, coe_substAlgHom hsub, subst_C]
  rfl

/-- The normalising monomial divides each iterate error, with an extra factor in its defect. -/
theorem formalStage_error (m : ℕ) :
    ∃ w : PowerSeries ℚ, 1 - formalStage (m + 1) =
      (C (-2) * X) * (1 - formalStage m) + (C (-2) * X)^2 * (1 - formalStage m)^2 * w := by
  let f : PowerSeries ℚ := X * (C 4 * (formalStage m - 1))
  refine ⟨C (-4) * sqrtTail.subst f, ?_⟩
  change 1 - formalSqrt f = _
  rw [formalSqrt_factor (by simp [f])]
  have hlinear : C (-1 / 2 : ℚ) * C 4 = C (-2) := by rw [← map_mul]; norm_num
  have hsquare : C (-2 : ℚ)^2 = C 4 := by rw [← map_pow]; norm_num
  have hneg : C (-4 : ℚ) = -C 4 := by rw [map_neg]
  dsimp only [f]
  calc _ = (C (-1 / 2) * C 4) * X * (1 - formalStage m) -
        C 4 ^ 2 * X^2 * (1 - formalStage m)^2 * sqrtTail.subst _ := by ring
    _ = _ := by
      rw [hlinear, hneg, mul_pow, hsquare]
      ring

/-- The catalogue gives each normalised coefficient once it has stabilised. -/
theorem normalised_coefficients : ∃ v : ℕ → PowerSeries ℚ,
    (∀ k, 1 - formalStage k = (C (-2) * X)^k * v k) ∧
    ∀ n k, n ≤ k → coeff n (v k) = a n := by
  choose w hw using formalStage_error
  obtain ⟨v, hv, hstable⟩ := OMA.R_oeis_a351510_R1.coefficient_stabilization
    (-2) (fun k => 1 - formalStage k) w hw
  refine ⟨v, hv, fun n k hnk => ?_⟩
  rw [hstable n k hnk, ← hstable n (n + 1) (by omega)]
  have h := congrArg (coeff (2*n+1)) (hv (n+1))
  simp only [map_sub, coeff_one, if_neg (show 2*n+1 ≠ 0 by omega), zero_sub] at h
  rw [mul_pow, mul_assoc, ← map_pow, coeff_C_mul,
    show 2*n+1 = n+(n+1) by omega, coeff_X_pow_mul] at h
  rw [a_coeff, show 2*n+1 = n+(n+1) by omega, h]
  field_simp

end A351510Series

namespace A351510Evaluation

open Filter PowerSeries FormalMultilinearSeries Finset
open scoped Topology

/-- Coefficient evaluation of a formal series by locally absolutely convergent sums. -/
def Represents (P : PowerSeries ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n P * z^n) (f z)

/-- Formal coefficient evaluation is an analytic power-series expansion. -/
theorem Represents.hasSeries {P : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents P f) :
    HasFPowerSeriesAt f (ofScalars ℂ (fun n => coeff n P)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  exact h.mono fun z hz => by simpa [smul_eq_mul, coeff_ofScalars, mul_comm] using hz

/-- An analytic power series represents a germ through its ordinary coefficients. -/
theorem of_series {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p 0) : Represents (PowerSeries.mk p.coeff) f := by
  obtain ⟨r, hrle, hr, hs⟩ := h
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr] with z hz
  simpa [PowerSeries.coeff_mk, apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using hs hz

/-- Every analytic germ is represented by a formal coefficient series. -/
theorem of_analytic {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) : ∃ P, Represents P f := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, of_series hp⟩

/-- A formal series representing a given germ is unique. -/
theorem Represents.unique {P Q : PowerSeries ℂ} {f : ℂ → ℂ}
    (hP : Represents P f) (hQ : Represents Q f) : P = Q := by
  ext n
  have h := hP.hasSeries.eq_formalMultilinearSeries hQ.hasSeries
  simpa only [coeff_ofScalars] using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h

/-- Agreement near the origin preserves the formal representation. -/
theorem Represents.congr {P : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hP : Represents P f) (h : f =ᶠ[𝓝 0] g) : Represents P g := by
  filter_upwards [hP, h] with z hz he
  simpa [← he] using hz

/-- The constant coefficient equals the value at zero. -/
theorem Represents.constant {P : PowerSeries ℂ} {f : ℂ → ℂ} (hP : Represents P f) :
    constantCoeff P = f 0 := by
  have e := hP.hasSeries.coeff_zero (fun _ => (1 : ℂ))
  change (ofScalars ℂ (fun n => coeff n P)).coeff 0 = f 0 at e
  simpa only [coeff_ofScalars, coeff_zero_eq_constantCoeff] using e

/-- A formal monomial represents the corresponding analytic monomial. -/
theorem monomial_rep (n : ℕ) (a : ℂ) :
    Represents (PowerSeries.monomial n a) (fun z => a * z^n) := by
  apply Eventually.of_forall
  intro z
  have e (k : ℕ) : coeff k (PowerSeries.monomial n a) * z^k =
      if k = n then a * z^n else 0 := by
    by_cases hk : k = n <;> simp [PowerSeries.coeff_monomial, hk]
  simp_rw [e]
  exact hasSum_ite_eq n _

/-- Constants are represented by constant series. -/
theorem const_rep (a : ℂ) : Represents (C a) (fun _ => a) := by
  simpa using monomial_rep 0 a

/-- The inductive variable represents the identity germ. -/
theorem X_rep : Represents (X : PowerSeries ℂ) (fun z => z) := by
  simpa only [← X_pow_eq, pow_one, one_mul] using monomial_rep 1 1

/-- Sums of representing series represent sums of germs. -/
theorem Represents.add {P Q : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hP : Represents P f) (hQ : Represents Q g) : Represents (P + Q) (fun z => f z + g z) := by
  filter_upwards [hP, hQ] with z hz hz'
  simpa only [map_add, add_mul] using hz.add hz' 

/-- Negation commutes with formal representation. -/
theorem Represents.neg {P : PowerSeries ℂ} {f : ℂ → ℂ} (hP : Represents P f) :
    Represents (-P) (fun z => -f z) := by
  filter_upwards [hP] with z hz
  simpa only [map_neg, neg_mul] using hz.neg

/-- Differences of representing series represent differences of germs. -/
theorem Represents.sub {P Q : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hP : Represents P f) (hQ : Represents Q g) : Represents (P - Q) (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg

/-- Formal multiplication represents multiplication by the absolutely convergent Cauchy product. -/
theorem Represents.mul {P Q : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hP : Represents P f) (hQ : Represents Q g) : Represents (P * Q) (fun z => f z * g z) := by
  filter_upwards [hP, hQ] with z hz hz'
  have e (n : ℕ) : coeff n (P * Q) * z^n =
      ∑ kl ∈ antidiagonal n, (coeff kl.1 P * z^kl.1) * (coeff kl.2 Q * z^kl.2) := by
    rw [coeff_mul, sum_mul]
    refine sum_congr rfl (fun kl hk => ?_)
    rw [← mem_antidiagonal.mp hk, pow_add]
    ring
  simp_rw [e]
  rw [← hz.tsum_eq, ← hz'.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hz.summable.norm hz'.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    hz.summable.norm hz'.summable.norm).of_norm.hasSum

/-- A natural power is represented by the same power of its formal series. -/
theorem Represents.pow {P : PowerSeries ℂ} {f : ℂ → ℂ} (hP : Represents P f) (k : ℕ) :
    Represents (P^k) (fun z => (f z)^k) := by
  induction k with
  | zero => simpa using const_rep 1
  | succ j ih => simpa only [pow_succ] using ih.mul hP

/-- Binomial coefficients in a field satisfy the descending-product recurrence. -/
private theorem choose_step (z : ℚ) (n : ℕ) :
    (n + 1 : ℚ) * Ring.choose z (n + 1) = (z - n) * Ring.choose z n := by
  simp only [Ring.choose_eq_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero]
  field_simp [show (n.factorial : ℚ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]
  ring

/-- The rational coefficients used in the catalogue are the analytic binomial coefficients. -/
theorem choose_neg_half (n : ℕ) : Ring.choose (-1 / 2 : ℚ) n =
    (-1 : ℚ)^n * (Nat.choose (2*n) n : ℚ) / 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show (n + 1 : ℚ) ≠ 0 by positivity)
    rw [choose_step, ih]
    have h := Nat.succ_mul_centralBinom_succ n
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    have e : (n+1 : ℚ) * (Nat.choose (2*(n+1)) (n+1) : ℚ) =
        2*(2*n+1)*(Nat.choose (2*n) n : ℚ) := by exact_mod_cast h
    rw [pow_succ (-1 : ℚ), pow_succ (4 : ℚ)]
    calc _ = ((-1 : ℚ)^n / 4^n) * (-1 / 4) *
          (2*(2*n+1)*(Nat.choose (2*n) n : ℚ)) := by ring
      _ = _ := by rw [← e]; field_simp

/-- The principal reciprocal square root solves its defining equation off zero. -/
theorem cpow_sq_mul {z : ℂ} (hz : z ≠ 0) : (z ^ (-(1 : ℂ) / 2))^2 * z = 1 := by
  rw [← Complex.cpow_mul_nat, show (-(1 : ℂ) / 2) * (2 : ℕ) = -1 by norm_num,
    Complex.cpow_neg_one, inv_mul_cancel₀ hz]

end A351510Evaluation

namespace A351510Normalised

open Complex Filter

/-- The positive-real-part square-root branch gives quadratic control of the error. -/
private theorem root_error (w : ℂ) (hw : ‖w‖ ≤ 1 / 8) :
    let c := (1 - w) ^ (-(1 : ℂ) / 2)
    ‖1 - c‖ ≤ (8 / 7) * ‖w‖ ∧ ‖1 - c + w / 2‖ ≤ 2 * ‖w‖ ^ 2 := by
  let z := (1 : ℂ) - w
  let c := z ^ (-(1 : ℂ) / 2)
  change ‖1 - c‖ ≤ (8 / 7) * ‖w‖ ∧ ‖1 - c + w / 2‖ ≤ 2 * ‖w‖ ^ 2
  have hzn : 7 / 8 ≤ ‖z‖ := by
    have h := norm_add_le z w
    rw [show z + w = 1 by dsimp [z]; ring, norm_one] at h
    linarith
  have hz : z ≠ 0 := norm_pos_iff.mp (by positivity)
  have hcn : 0 ≤ c.re := by
    rw [show c = (z ^ (2⁻¹ : ℂ))⁻¹ by simp [c, neg_div, Complex.cpow_neg],
      Complex.inv_re, Complex.cpow_inv_two_re]
    exact div_nonneg (Real.sqrt_nonneg _) (Complex.normSq_nonneg _)
  have hc1 : 1 ≤ ‖1 + c‖ := by
    have h := Complex.re_le_norm (1 + c)
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have hc2 : c ^ 2 * z = 1 := A351510Evaluation.cpow_sq_mul hz
  have hrel : (1 - c) * z * (1 + c) = -w := by
    calc (1 - c) * z * (1 + c) = z - c ^ 2 * z := by ring
      _ = -w := by rw [hc2]; dsimp [z]; ring
  have hop : ‖1 - c‖ * ‖z‖ * ‖1 + c‖ = ‖w‖ := by
    simpa [norm_mul] using congrArg norm hrel
  have hfirst : ‖1 - c‖ * ‖z‖ ≤ ‖w‖ := by
    rw [← hop]
    exact le_mul_of_one_le_right (by positivity) hc1
  constructor
  · have := mul_le_mul_of_nonneg_left hzn (norm_nonneg (1 - c))
    linarith
  · have hs : ‖z * (1 + c) - 2‖ ≤ 3 * ‖w‖ := calc
      ‖z * (1 + c) - 2‖ = ‖-(2 * w) - (1 - c) * z‖ := by
        congr 1
        dsimp [z]
        ring
      _ ≤ 3 * ‖w‖ := by
        calc _ ≤ ‖-(2 * w)‖ + ‖(1 - c) * z‖ := norm_sub_le _ _
          _ ≤ _ := by rw [norm_neg, norm_mul, Complex.norm_ofNat, norm_mul]; linarith
    have he : (1 - c + w / 2) * (2 * z * (1 + c)) = w * (z * (1 + c) - 2) := by
      calc _ = 2 * ((1 - c) * z * (1 + c)) + w * z * (1 + c) := by ring
        _ = _ := by rw [hrel]; ring
    have hd : 7 / 4 ≤ ‖2 * z * (1 + c)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      calc _ ≤ 2 * ‖z‖ := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hc1
    have h := calc
      ‖1 - c + w / 2‖ * (7 / 4) ≤ ‖1 - c + w / 2‖ * ‖2 * z * (1 + c)‖ :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = ‖w‖ * ‖z * (1 + c) - 2‖ := by rw [← norm_mul, he, norm_mul]
      _ ≤ ‖w‖ * (3 * ‖w‖) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    nlinarith [sq_nonneg ‖w‖]

/-- The reciprocal-square-root iterates in the rescaled source variable `t`. -/
noncomputable def stage (t : ℂ) : ℕ → ℂ :=
  Nat.rec 0 (fun _ v => (1 + t * (v - 1)) ^ (-(1 : ℂ) / 2))

/-- Consecutive normalised iterates differ by a uniformly summable geometric bound. -/
theorem normalised_diff {t : ℂ} (ht0 : 0 < ‖t‖) (ht : ‖t‖ ≤ 1 / 8) (k : ℕ) :
    ‖(1 - stage t (k + 1)) / (-t / 2)^ (k + 1) -
      (1 - stage t k) / (-t / 2)^k‖ ≤ (1 / 2) * (1 / 3)^k := by
  let s : ℕ → ℂ := fun n => 1 - stage t n
  let q : ℝ := (8 / 7) * ‖t‖
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have step (n : ℕ) (h : ‖s n‖ ≤ 1) : ‖s (n + 1)‖ ≤ q * ‖s n‖ ∧
      ‖s (n + 1) + t * s n / 2‖ ≤ 2 * ‖t * s n‖ ^ 2 := by
    have hw : ‖t * s n‖ ≤ 1 / 8 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h).trans ht
    have e := root_error (t * s n) hw
    have hs : s (n + 1) = 1 - (1 - t * s n) ^ (-(1 : ℂ) / 2) := by
      dsimp [s, stage]
      congr 3
      ring
    dsimp only at e
    rw [← hs, norm_mul, ← mul_assoc] at e
    simpa only [norm_mul, q] using e
  have hb (n : ℕ) : ‖s n‖ ≤ q ^ n := by
    induction n with
    | zero => simp [s, stage]
    | succ n ih =>
      have h := ih.trans (pow_le_one₀ hq hq1)
      rw [pow_succ']
      exact (step n h).1.trans (mul_le_mul_of_nonneg_left ih hq)
  have hn := (hb k).trans (pow_le_one₀ hq hq1)
  have hstep := (step k hn).2
  have hpow : ‖s k‖ ^ 2 ≤ q ^ (2 * k) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb k) _
  have htn : t ≠ 0 := norm_pos_iff.mp ht0
  have hd : (-t / 2 : ℂ) ≠ 0 := by exact div_ne_zero (neg_ne_zero.mpr htn) (by norm_num)
  change ‖s (k + 1) / (-t / 2)^ (k + 1) - s k / (-t / 2)^k‖ ≤ _
  rw [show s (k + 1) / (-t / 2)^ (k + 1) - s k / (-t / 2)^k =
    (s (k + 1) + t * s k / 2) / (-t / 2) ^ (k + 1) by
      rw [pow_succ]
      field_simp
      ring, norm_div, norm_pow, norm_div, norm_neg, Complex.norm_ofNat]
  have hnumer : ‖s (k + 1) + t * s k / 2‖ ≤ 2 * ‖t‖ ^ 2 * q ^ (2 * k) := by
    rw [norm_mul, mul_pow, ← mul_assoc] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  calc _ ≤ (2 * ‖t‖ ^ 2 * q ^ (2 * k)) / (‖t‖ / 2) ^ (k + 1) :=
      div_le_div_of_nonneg_right hnumer (by positivity)
    _ = (4 * ‖t‖) * ((128 / 49) * ‖t‖) ^ k := by
      have hqscale : q ^ (2 * k) = (((8 / 7 : ℝ) ^ 2) * ‖t‖ ^ 2)^k := by
        rw [pow_mul]
        dsimp [q]
        rw [mul_pow]
      rw [hqscale, pow_succ]
      calc _ = (2 * ‖t‖^2 / (‖t‖/2)) * ((((8/7:ℝ)^2)*‖t‖^2)^k / (‖t‖/2)^k) := by ring
        _ = _ := by
          rw [← div_pow]
          congr 2 <;> field_simp [ht0.ne'] <;> ring
    _ ≤ (1 / 2) * (1 / 3)^k := by
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity) (by norm_num)

/-- The normalised iterates converge uniformly on the punctured closed disk. -/
theorem normalised_uniform : ∃ S : ℂ → ℂ,
    TendstoUniformlyOn (fun k t => (1 - stage t k) / (-t / 2)^k) S atTop
      {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ ≤ 1 / 8} := by
  let F (k : ℕ) (t : ℂ) := (1 - stage t k) / (-t / 2)^k
  let D (k : ℕ) (t : ℂ) := F (k + 1) t - F k t
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) * (1 / 3 : ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 3 : ℝ)) (by norm_num)).mul_left _
  have hD := tendstoUniformlyOn_tsum_nat (f := D) hgeom
    (s := {t : ℂ | 0 < ‖t‖ ∧ ‖t‖ ≤ 1 / 8}) (fun k t ht => normalised_diff ht.1 ht.2 k)
  have hsum (n : ℕ) (t : ℂ) : 1 + ∑ k ∈ Finset.range n, D k t = F n t := by
    induction n with
    | zero => simp [F, stage]
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; dsimp [D]; abel
  refine ⟨fun t => 1 + ∑' k, D k t, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hD ⊢
  intro ε hε
  filter_upwards [hD ε hε] with n hn t ht
  change dist (1 + ∑' k, D k t) (F n t) < ε
  rw [← hsum, dist_add_left]
  exact hn t ht

end A351510Normalised

namespace A351510Normalised

open Filter Metric Set
open scoped Topology

/-- The analytic iterate after normalisation by its first-order factor. -/
private noncomputable def iter (n : ℕ) (t : ℂ) : ℂ :=
  (1 - stage t n) / (-t / 2)^n

/-- A geometric bound for the successive increments bounds every normalised iterate. -/
private theorem iter_bound {t : ℂ} (ht0 : 0 < ‖t‖) (ht : ‖t‖ ≤ 1 / 8) (n : ℕ) :
    ‖iter n t‖ ≤ 2 - (1 / 3 : ℝ)^n := by
  induction n with
  | zero => norm_num [iter, stage]
  | succ n ih =>
    have e := normalised_diff ht0 ht n
    have h := norm_add_le (iter (n + 1) t - iter n t) (iter n t)
    rw [sub_add_cancel] at h
    change ‖iter (n + 1) t - iter n t‖ ≤ (1 / 2) * (1 / 3)^n at e
    rw [pow_succ]
    linarith [pow_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ)) n]

/-- The unnormalised error cannot leave the neighbourhood permitting the principal branch. -/
private theorem stage_bound {t : ℂ} (ht0 : 0 < ‖t‖) (ht : ‖t‖ ≤ 1 / 8) (n : ℕ) :
    ‖1 - stage t n‖ ≤ 1 := by
  rcases n with _ | n
  · simp [stage]
  · have hz : -t / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (norm_pos_iff.mp ht0)) (by norm_num)
    have e : iter (n + 1) t * (-t / 2) ^ (n + 1) = 1 - stage t (n + 1) :=
      div_mul_cancel₀ _ (pow_ne_zero _ hz)
    have hn : ‖iter (n + 1) t‖ ≤ 2 := (iter_bound ht0 ht _).trans (sub_le_self _ (by positivity))
    rw [← e, norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_ofNat, pow_succ]
    have hn' : (‖t‖ / 2)^n ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    calc _ ≤ 2 * (1 * (‖t‖ / 2)) := by gcongr
      _ ≤ _ := by linarith

/-- Each iterate is holomorphic on the punctured disk, where all radicands avoid the cut. -/
private theorem iter_differentiable {t : ℂ} (ht0 : 0 < ‖t‖) (ht : ‖t‖ ≤ 1 / 8) (n : ℕ) :
    DifferentiableAt ℂ (iter n) t := by
  have p (n : ℕ) : DifferentiableAt ℂ (fun z => stage z n) t := by
    induction n with
    | zero => exact differentiableAt_const _
    | succ n ih =>
      change DifferentiableAt ℂ (fun z => (1 + z * (stage z n - 1)) ^ (-(1 : ℂ) / 2)) t
      apply ((differentiableAt_id.mul (ih.sub_const 1)).const_add 1).cpow_const
      apply Complex.mem_slitPlane_of_norm_lt_one
      change ‖t * (stage t n - 1)‖ < 1
      rw [norm_mul, norm_sub_rev]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (stage_bound ht0 ht n)).trans ht).trans_lt
        (by norm_num)
  have hz : -t / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (norm_pos_iff.mp ht0)) (by norm_num)
  exact ((p n).const_sub 1).div ((differentiableAt_id.neg.div_const 2).pow n) (pow_ne_zero n hz)

/-- A normalised finite iterate extends holomorphically across its removable origin. -/
theorem analytic_iterate (n : ℕ) : ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F (ball 0 (1 / 8)) ∧
    EqOn F (iter n) (ball 0 (1 / 8) \ {0}) := by
  let U : Set ℂ := ball 0 (1 / 8) \ {0}
  have ht (t : ℂ) (h : t ∈ U) : 0 < ‖t‖ ∧ ‖t‖ ≤ 1 / 8 :=
    ⟨norm_pos_iff.mpr h.2, (mem_ball_zero_iff.mp h.1).le⟩
  have hd : DifferentiableOn ℂ (iter n) U := fun t h =>
    (iter_differentiable (ht t h).1 (ht t h).2 n).differentiableWithinAt
  have hb : BddAbove (norm ∘ iter n '' U) := ⟨2, Set.forall_mem_image.mpr (fun t h =>
    (iter_bound (ht t h).1 (ht t h).2 n).trans (sub_le_self _ (by positivity)))⟩
  refine ⟨Function.update (iter n) 0 (limUnder (𝓝[≠] 0) (iter n)),
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ (by norm_num)) hd hb, ?_⟩
  exact fun t h => Function.update_of_ne h.2 _ _

/-- The uniform punctured-disk limit extends holomorphically to the full open disk. -/
theorem analytic_limit : ∃ S : ℂ → ℂ,
    DifferentiableOn ℂ S (ball 0 (1 / 8)) ∧
    TendstoUniformlyOn (fun n t => (1 - stage t n) / (-t / 2)^n) S atTop
      (ball 0 (1 / 8) \ {0}) := by
  let U : Set ℂ := ball 0 (1 / 8) \ {0}
  have ht (t : ℂ) (h : t ∈ U) : 0 < ‖t‖ ∧ ‖t‖ ≤ 1 / 8 :=
    ⟨norm_pos_iff.mpr h.2, (mem_ball_zero_iff.mp h.1).le⟩
  obtain ⟨S, hS⟩ := normalised_uniform
  have hS' : TendstoUniformlyOn iter S atTop U := hS.mono (fun t h => ht t h)
  have hol := hS'.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n t h =>
      (iter_differentiable (ht t h).1 (ht t h).2 n).differentiableWithinAt))
    (isOpen_ball.sdiff isClosed_singleton)
  have bounded : BddAbove (norm ∘ S '' U) := by
    refine ⟨2, Set.forall_mem_image.mpr (fun t h => ?_)⟩
    apply le_of_tendsto ((hS'.tendsto_at h).norm)
    exact Eventually.of_forall (fun n =>
      (iter_bound (ht t h).1 (ht t h).2 n).trans (sub_le_self _ (by positivity)))
  refine ⟨Function.update S 0 (limUnder (𝓝[≠] 0) S), ?_, ?_⟩
  · exact Complex.differentiableOn_update_limUnder_of_bddAbove
      (ball_mem_nhds _ (by norm_num)) hol bounded
  · exact hS'.congr_right (fun t h => (Function.update_of_ne h.2 _ _).symm)

end A351510Normalised

namespace A351510Match

open Filter PowerSeries A351510Series A351510Normalised A351510Evaluation
open scoped Topology

private noncomputable def rat : ℚ →+* ℂ := Rat.castHom ℂ

/-- Formal substitution transfers the binomial identity to the reciprocal-root iterates. -/
private theorem formal_square (W : PowerSeries ℚ) (hW : constantCoeff W = 0) :
    ((formalSqrt W).map rat)^2 * (1 + W.map rat) = 1 := by
  let B := PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ)
  have hB : PowerSeries.mk binom = B := by
    ext n
    simp [B, binom, choose_neg_half]
  have h₁ : PowerSeries.binomialSeries ℚ (1 : ℚ) = 1 + X := by
    simpa using (PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1)
  have hs : B^2 * (1 + X) = 1 := by
    rw [pow_two, ← h₁, ← PowerSeries.binomialSeries_add, ← PowerSeries.binomialSeries_add]
    norm_num
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hW
  have e := congrArg (PowerSeries.substAlgHom (R := ℚ) hsub) hs
  rw [formalSqrt_eq_subst hW, hB]
  simp only [map_mul, map_add, map_pow, map_one, PowerSeries.substAlgHom_X] at e
  simpa only [map_mul, map_add, map_pow, map_one, PowerSeries.coe_substAlgHom] using
    congrArg (PowerSeries.map rat) e

/-- Two square roots with the same constant term and right-hand side coincide formally. -/
private theorem eq_of_square {P Q W : PowerSeries ℂ}
    (hW : constantCoeff W = 0) (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1)
    (hp : P^2 * (1 + W) = 1) (hq : Q^2 * (1 + W) = 1) : P = Q := by
  have hw0 : 1 + W ≠ 0 := by
    intro he
    simpa [hW] using congrArg constantCoeff he
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hw0 (hp.trans hq.symm))).resolve_right
  intro he
  have e := congrArg constantCoeff he
  norm_num [hP, hQ] at e

/-- The perturbation in the analytic reciprocal-root recurrence at the next stage. -/
private noncomputable def perturbation (n : ℕ) (z : ℂ) : ℂ :=
  4 * z * (stage (4 * z) n - 1)

/-- The finite analytic iterates are analytic near the origin. -/
private theorem stage_analytic (n : ℕ) : AnalyticAt ℂ (fun z => stage (4 * z) n) 0 := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    have p : AnalyticAt ℂ (perturbation n) 0 :=
      (analyticAt_const.mul analyticAt_id).mul (ih.sub analyticAt_const)
    have q : AnalyticAt ℂ (fun z => (1 + z) ^ (-(1 : ℂ) / 2)) (perturbation n 0) := by
      simpa [perturbation, neg_div] using
        (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := (-1 / 2 : ℂ))).analyticAt
    exact q.comp p

/-- The formal iterate represents the germ of the corresponding analytic iterate. -/
theorem stage_rep (n : ℕ) :
    Represents ((formalStage n).map rat) (fun z => stage (4 * z) n) := by
  have one : Represents (1 : PowerSeries ℂ) (fun _ => 1) := by simpa using const_rep 1
  induction n with
  | zero => simpa [formalStage, stage] using const_rep 0
  | succ n ih =>
    let W : PowerSeries ℚ := X * (C 4 * (formalStage n - 1))
    have hw0 : constantCoeff W = 0 := by simp [W]
    have hQ0 : constantCoeff ((formalSqrt W).map rat) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, formalSqrt, coeff_mk]
      simp [binom]
    have hW : Represents (W.map rat) (perturbation n) := by
      have h := X_rep.mul ((const_rep 4).mul (ih.sub one))
      convert h using 1
      · simp [W, rat]
      · funext z
        simp only [perturbation]
        ring
    obtain ⟨P, hP⟩ := of_analytic (stage_analytic (n + 1))
    have hP0 : constantCoeff P = 1 := by simpa [stage] using hP.constant
    have hp : P^2 * (1 + W.map rat) = 1 := by
      have h := (hP.pow 2).mul (one.add hW)
      apply (h.congr ?_).unique one
      have h0 := ((one.add hW).hasSeries.analyticAt.continuousAt).eventually_ne
        (y := 0) (by simp [perturbation])
      filter_upwards [h0] with z hz using cpow_sq_mul hz
    have hw₁ : constantCoeff (W.map rat) = 0 := by
      simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_map, map_zero] using
        congrArg rat hw0
    have h_eq := eq_of_square hw₁ hP0 hQ0 hp (formal_square W hw0)
    change Represents ((formalSqrt W).map rat) (fun z => stage (4 * z) (n + 1))
    exact h_eq ▸ hP

end A351510Match

namespace A351510Finish

open Filter PowerSeries A351510Series A351510Normalised A351510Evaluation Metric Set
open scoped Topology ENNReal

private noncomputable def rat : ℚ →+* ℂ := Rat.castHom ℂ

/-- Multiplying the argument by four maps the source disk into the iteration disk. -/
private theorem scaled_mem {z : ℂ} (hz : z ∈ ball 0 (1 / 32)) :
    4 * z ∈ ball 0 (1 / 8) := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_ofNat]
  linarith

/-- Holomorphic functions on the iteration disk restrict to the smaller source disk. -/
private theorem scaled_diff {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 (1 / 8))) :
    DifferentiableOn ℂ (fun z => F (4 * z)) (ball 0 (1 / 32)) := by
  intro z hz
  exact (((hF.differentiableAt (isOpen_ball.mem_nhds (scaled_mem hz))).comp z
    (differentiableAt_id.const_mul 4))).differentiableWithinAt

/-- The removable extension of a normalised iterate has its normalised formal series. -/
private theorem normalised_rep (V : ℕ → PowerSeries ℚ)
    (hV : ∀ k, 1 - formalStage k = (C (-2) * X)^k * V k) {n : ℕ} (hn : n ≠ 0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 (1 / 8)))
    (hEq : ∀ z ∈ ball 0 (1 / 8) \ {0},
      F z = (1 - stage z n) / (-z / 2)^n) :
    Represents ((V n).map rat) (fun z => F (4 * z)) := by
  have hAnalytic : AnalyticAt ℂ (fun z => F (4 * z)) 0 :=
    (scaled_diff hF).analyticAt (ball_mem_nhds _ (by norm_num))
  obtain ⟨P, hP⟩ := of_analytic hAnalytic
  have hL : Represents (C (-2) * X : PowerSeries ℂ) (fun z => -2 * z) :=
    (const_rep (-2)).mul X_rep
  have one : Represents (1 : PowerSeries ℂ) (fun _ => 1) := by simpa using const_rep 1
  have hU := one.sub (A351510Match.stage_rep n)
  have he : (fun z => (-2 * z)^n * F (4 * z)) =ᶠ[𝓝 0] fun z => 1 - stage (4 * z) n := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : 0 < (1 / 32 : ℝ))] with z hz
    by_cases h : z = 0
    · subst z
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [stage]
    · have hz' : 4 * z ≠ 0 := mul_ne_zero (by norm_num) h
      rw [hEq _ ⟨scaled_mem hz, hz'⟩, show -(4*z) / 2 = -2*z by ring]
      have hden : (-2 * z)^n ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) h)
      rw [mul_div_cancel₀ _ hden]
  have e := ((((hL.pow n).mul hP).congr he).unique hU)
  have hmap : 1 - (formalStage n).map rat = (C (-2) * X)^n * (V n).map rat := by
    have h := congrArg (PowerSeries.map rat) (hV n)
    simpa [rat] using h
  have hL0 : (C (-2) * X : PowerSeries ℂ) ≠ 0 := mul_ne_zero (by simp) X_ne_zero
  exact mul_left_cancel₀ (pow_ne_zero n hL0) (e.trans hmap) ▸ hP

/-- The Cauchy coefficient is continuous under uniform convergence on the contour. -/
private theorem cauchy_coeff_tendsto {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {R : NNReal}
    (hR : 0 < R) (hF : ∀ n, ContinuousOn (F n) (sphere 0 R))
    (hU : TendstoUniformlyOn F G atTop (sphere 0 R)) (k : ℕ) :
    Tendsto (fun n => (cauchyPowerSeries (F n) 0 R).coeff k) atTop
      (𝓝 ((cauchyPowerSeries G 0 R).coeff k)) := by
  let W (z : ℂ) := (z^(k+1))⁻¹
  have hR' : 0 < (R : ℝ) := hR
  have hcont : ContinuousOn W (sphere 0 R) := by
    apply (continuous_id.pow (k+1)).continuousOn.inv₀
    intro z hz
    have hn : ‖z‖ = (R : ℝ) := mem_sphere_zero_iff_norm.mp hz
    exact pow_ne_zero _ (norm_pos_iff.mp (hn.symm ▸ hR'))
  let M := ((R : ℝ)^(k+1))⁻¹
  have hM : 0 < M := by dsimp [M]; positivity
  have hW z (hz : z ∈ sphere (0 : ℂ) R) : ‖W z‖ = M := by
    simp [W, M, norm_pow, mem_sphere_zero_iff_norm.mp hz]
  have hU' : TendstoUniformlyOn (fun n z => W z * F n z) (fun z => W z * G z)
      atTop (sphere 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU (ε/M) (div_pos hε hM)] with n hn z hz
    rw [dist_eq_norm, ← mul_sub, norm_mul, hW _ hz, ← dist_eq_norm, mul_comm M]
    exact (lt_div_iff₀ hM).mp (hn z hz)
  have h := hU'.tendsto_circleIntegral_of_continuousOn hR'.le
    (Eventually.of_forall (fun n => hcont.mul (hF n)))
  have h' := (tendsto_const_nhds (x := ((2 * Real.pi * Complex.I : ℂ)⁻¹))).smul h
  have hc (f : ℂ → ℂ) : (cauchyPowerSeries f 0 R).coeff k =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (fun z => W z * f z) 0 R := by
    change (cauchyPowerSeries f 0 R k) (fun _ => (1 : ℂ)) = _
    rw [cauchyPowerSeries_apply]
    simp only [sub_zero, one_div, inv_pow, W, smul_eq_mul]
    congr 1
    apply circleIntegral.integral_congr hR'.le
    intro z _
    change (z^k)⁻¹ * (z⁻¹ * f z) = (z^(k+1))⁻¹ * f z
    rw [pow_succ, mul_inv_rev]
    ring
  simpa only [hc, Pi.mul_apply] using h'

/-- The analytic normalised limit has exactly the catalogue coefficients. -/
theorem checked_bridge : OMA.R_oeis_a351510_R1.H1 := by
  intro t ht0 ht
  let x := t / 4
  have hx : ‖x‖ < 1 / 32 := by
    dsimp [x]
    rw [norm_div, Complex.norm_ofNat]
    linarith
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  let R : NNReal := ⟨r, (norm_nonneg _).trans hxr.le⟩
  have hR : 0 < R := (norm_nonneg _).trans_lt hxr
  have hxR : ‖x‖ < (R : ℝ) := hxr
  have hsmall : closedBall (0 : ℂ) R ⊆ ball 0 (1 / 32) := closedBall_subset_ball hr
  obtain ⟨S, hsDiff, hsU⟩ := analytic_limit
  choose F hF hFe using analytic_iterate
  let Fx (k : ℕ) (z : ℂ) := F k (4 * z)
  let Sx (z : ℂ) := S (4 * z)
  have hcF (k : ℕ) := ((scaled_diff (hF k)).mono hsmall).hasFPowerSeriesOnBall (R := R) hR
  have hcS := ((scaled_diff hsDiff).mono hsmall).hasFPowerSeriesOnBall (R := R) hR
  have hU : TendstoUniformlyOn Fx Sx atTop (sphere 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hsU ⊢
    intro ε hε
    filter_upwards [hsU ε hε] with n hn z hz
    have hzin := scaled_mem (hsmall (sphere_subset_closedBall hz))
    have hzne : z ≠ 0 := by
      apply norm_pos_iff.mp
      rwa [mem_sphere_zero_iff_norm.mp hz]
    have hz' : 4*z ∈ ball (0 : ℂ) (1 / 8) \ {0} :=
      ⟨hzin, mul_ne_zero (by norm_num) hzne⟩
    have he := hFe n hz'
    change F n (4*z) = (1-stage (4*z) n) / (-(4*z)/2)^n at he
    simpa [Fx, Sx, he] using hn (4*z) hz'
  obtain ⟨V, hV, hcoeff⟩ := normalised_coefficients
  have hS (j : ℕ) : (cauchyPowerSeries Sx 0 R).coeff j =
      (OMA.S_oeis_a351510.a j : ℂ) := by
    have hl := cauchy_coeff_tendsto hR
      (fun n => (scaled_diff (hF n)).continuousOn.mono
        (sphere_subset_closedBall.trans hsmall)) hU j
    have he : (fun n => (cauchyPowerSeries (Fx n) 0 R).coeff j) =ᶠ[atTop]
        fun _ : ℕ => (OMA.S_oeis_a351510.a j : ℂ) := by
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      have hP := normalised_rep V hV (show n ≠ 0 by omega) (hF n) (fun z hz => hFe n hz)
      have e := (hcF n).hasFPowerSeriesAt.eq_formalMultilinearSeries hP.hasSeries
      rw [e, FormalMultilinearSeries.coeff_ofScalars, coeff_map, hcoeff j n (by omega)]
      rfl
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' he.symm)
  have hxt : 4 * x = t := by dsimp [x]; ring
  refine ⟨S t, ?_, ?_⟩
  · have hx' : x ∈ eball (0 : ℂ) (R : ℝ≥0∞) := by
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
      exact_mod_cast hxR
    have hs := hcS.hasSum hx'
    rw [zero_add, hxt] at hs
    have e (j : ℕ) : (cauchyPowerSeries Sx 0 R j) (fun _ => x) =
        (OMA.S_oeis_a351510.a j : ℂ) / 4^j * t^j := by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hS, smul_eq_mul]
      dsimp [x]
      rw [div_pow, mul_comm]
      ring
    change HasSum (fun j => (cauchyPowerSeries Sx 0 R j) (fun _ => x)) (S t) at hs
    simpa only [e] using hs
  · exact hsU.tendsto_at ⟨mem_ball_zero_iff.mpr ht, norm_pos_iff.mp ht0⟩

end A351510Finish

/-- The normalised analytic iterates have the registered A351510 coefficient series. -/
theorem OMA.solution : OMA.R_oeis_a351510_R1.H1 := A351510Finish.checked_bridge
