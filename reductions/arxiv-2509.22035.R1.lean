import OMAStatements.S_arxiv_2509_22035

/-!
Rotate the evaluation point to 1 and replace each linear factor by its
conjugate-reflection mean after a scalar phase adjustment. The two
coefficients of each replacement have the same absolute value, so its
root lies on the unit circle. Multiplying the replacement factors gives
a polynomial of the same degree with conjugate-reciprocal symmetry and
all roots on the unit circle. It preserves the absolute value at 1 and
has no larger modulus at any point of the unit circle, independently
of the exponent used in the integral.

Instanes, arXiv:2509.22035, Lemma 4, derives these two restrictions and
real coefficients for the unique extremizer. The pointwise replacement
here applies to every input with nonzero value at the evaluation point
and needs no existence, uniqueness, or perturbation of an extremizer.
-/

namespace OMA.R_arxiv_2509_22035_R1

open OMA.S_arxiv_2509_22035
open Polynomial MeasureTheory Complex
open scoped BigOperators

private noncomputable def reflection (d : ℕ) (P : Polynomial ℂ) :
    Polynomial ℂ :=
  ∑ i ∈ Finset.range (d + 1), monomial (d - i) ((starRingEnd ℂ) (P.coeff i))

private theorem reflection_degree (d : ℕ) (P : Polynomial ℂ) :
    (reflection d P).natDegree ≤ d := by
  unfold reflection
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.sub_le _ _)

private theorem reflection_eval {d : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ d)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (reflection d P).eval z = z ^ d * (starRingEnd ℂ) (P.eval z) := by
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj', hz]
    norm_num
  have heval : P.eval z = ∑ i ∈ Finset.range (d + 1), P.coeff i * z ^ i := by
    exact eval₂_eq_sum_range' (RingHom.id ℂ) (by omega) z
  unfold reflection
  rw [heval, map_sum, Finset.mul_sum]
  simp only [eval_finsetSum, eval_monomial, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : d - i + i = d := by have := Finset.mem_range.mp hi; omega
  conv_rhs => rw [← hd, pow_add]
  calc
    (starRingEnd ℂ) (P.coeff i) * z ^ (d - i) =
        (z ^ (d - i) * z ^ i) *
          ((starRingEnd ℂ) (P.coeff i) * ((starRingEnd ℂ) z) ^ i) := by
      rw [show (z ^ (d - i) * z ^ i) *
          ((starRingEnd ℂ) (P.coeff i) * ((starRingEnd ℂ) z) ^ i) =
          ((starRingEnd ℂ) (P.coeff i) * z ^ (d - i)) *
            (z * (starRingEnd ℂ) z) ^ i by rw [mul_pow]; ring]
      simp [hzz]

private theorem can_symmetrize {d : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ d) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧ (∀ z : ℂ, ‖z‖ = 1 → Q.eval z = z ^ d * (starRingEnd ℂ) (Q.eval z)) ∧
      ‖Q.eval 1‖ = ‖P.eval 1‖ ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ ‖P.eval z‖ := by
  let u := if P.eval 1 = 0 then (1 : ℂ)
    else (starRingEnd ℂ) (P.eval 1) / (‖P.eval 1‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    by_cases h : P.eval 1 = 0
    · simp [u, h]
    · simp [u, h]
  let R := C u * P
  have hR : R.natDegree ≤ d := (natDegree_C_mul_le _ _).trans hP
  have evalR (z : ℂ) : R.eval z = u * P.eval z := by simp [R]
  have hR1 : R.eval 1 = (‖P.eval 1‖ : ℂ) := by
    rw [evalR]
    by_cases hz : P.eval 1 = 0
    · simp [u, hz]
    · have hn : (‖P.eval 1‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hz
      rw [show u = (starRingEnd ℂ) (P.eval 1) / (‖P.eval 1‖ : ℂ) by simp [u,hz]]
      field_simp
      rw [mul_comm, Complex.mul_conj']
  let Q := C (2⁻¹ : ℂ) * (R + reflection d R)
  have qval (z : ℂ) (hz : ‖z‖ = 1) :
      Q.eval z = 2⁻¹ * (R.eval z + z ^ d * (starRingEnd ℂ) (R.eval z)) := by
    simp [Q, reflection_eval hR hz]
  refine ⟨Q, (natDegree_C_mul_le _ _).trans
    (by simpa using natDegree_add_le_of_le hR (reflection_degree d R)), ?_, ?_, ?_⟩
  · intro z hz
    rw [qval z hz]
    have hzz : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj', hz]; norm_num
    simp only [map_mul, map_inv₀, map_ofNat, map_add, map_pow, starRingEnd_apply,
      star_star]
    rw [show z ^ d * (2⁻¹ * (star (R.eval z) + star z ^ d * R.eval z)) =
        2⁻¹ * ((z * star z) ^ d * R.eval z + z ^ d * star (R.eval z)) by
      rw [mul_pow]; ring]
    change z * star z = 1 at hzz
    rw [hzz, one_pow, one_mul]
  · rw [qval 1 (by simp), hR1]
    simp only [one_pow, one_mul]
    rw [show (starRingEnd ℂ) (‖P.eval 1‖ : ℂ) = (‖P.eval 1‖ : ℂ) from Complex.conj_ofReal _]
    rw [show (2⁻¹ : ℂ) * ((‖P.eval 1‖ : ℂ) + (‖P.eval 1‖ : ℂ)) = (‖P.eval 1‖ : ℂ) by ring]
    simp
  · intro z hz
    rw [qval z hz, norm_mul, norm_inv]
    norm_num only [Complex.norm_ofNat]
    have hnorm : ‖z ^ d * (starRingEnd ℂ) (R.eval z)‖ = ‖R.eval z‖ := by
      simp [norm_pow, hz]
    have hbound := norm_add_le (R.eval z) (z ^ d * (starRingEnd ℂ) (R.eval z))
    rw [hnorm] at hbound
    have hRnorm : ‖R.eval z‖ = ‖P.eval z‖ := by rw [evalR, norm_mul, hu, one_mul]
    rw [hRnorm] at hbound
    linarith

private theorem linear_replacement {F : Polynomial ℂ} (hF : F.natDegree ≤ 1)
    (hF1 : F.eval 1 ≠ 0) :
    ∃ G : Polynomial ℂ, G.natDegree = 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 → G.eval z = z * (starRingEnd ℂ) (G.eval z)) ∧
      (∀ z : ℂ, G.eval z = 0 → ‖z‖ = 1) ∧
      ‖G.eval 1‖ = ‖F.eval 1‖ ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖G.eval z‖ ≤ ‖F.eval z‖ := by
  obtain ⟨G, hG, hsym, h1, hdom⟩ := can_symmetrize hF
  have hlin (z : ℂ) : G.eval z = G.coeff 0 + G.coeff 1 * z := by
    have h := eval₂_eq_sum_range' (RingHom.id ℂ) (show G.natDegree < 2 by omega) z
    simpa [Finset.sum_range_succ] using h
  have hplus := hsym 1 (by simp)
  have hminus := hsym (-1) (by simp)
  rw [hlin] at hplus hminus
  simp only [pow_one, mul_one, one_mul, mul_neg, neg_mul, map_add, map_neg] at hplus hminus
  have ha : G.coeff 0 = (starRingEnd ℂ) (G.coeff 1) := by
    linear_combination (1/2 : ℂ) * hplus + (1/2 : ℂ) * hminus
  have hb : G.coeff 1 ≠ 0 := by
    intro he
    have hz : G.eval 1 = 0 := by simp [hlin, ha, he]
    exact hF1 (norm_eq_zero.mp (by simpa [hz] using h1.symm))
  refine ⟨G, le_antisymm hG (le_natDegree_of_ne_zero hb), ?_, ?_, h1, hdom⟩
  · intro z hz
    simpa using hsym z hz
  · intro z hz
    rw [hlin] at hz
    have e : G.coeff 1 * z = -G.coeff 0 := by linear_combination hz
    have hn := congrArg (fun x : ℂ => ‖x‖) e
    rw [norm_mul, norm_neg, ha, starRingEnd_apply, norm_star] at hn
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hb) (hn.trans (mul_one _).symm)

/-- A replacement at the same degree that eliminates all off-circle roots. -/
theorem can_move_roots (P : Polynomial ℂ) (hP : P.eval 1 ≠ 0) :
    ∃ Q : Polynomial ℂ, Q.natDegree = P.natDegree ∧
      (∀ z : ℂ, ‖z‖ = 1 → Q.eval z = z ^ P.natDegree * (starRingEnd ℂ) (Q.eval z)) ∧
      (∀ z : ℂ, Q.eval z = 0 → ‖z‖ = 1) ∧
      ‖Q.eval 1‖ = ‖P.eval 1‖ ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ ‖P.eval z‖ := by
  by_cases hdeg : P.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero hdeg
    refine ⟨C (‖P.eval 1‖ : ℂ), by simp [hdeg], ?_, ?_, by simp, ?_⟩
    · intro z _
      simp only [eval_C, hdeg, pow_zero, one_mul]
      exact (Complex.conj_ofReal _).symm
    · intro z hz
      simp only [eval_C, ofReal_eq_zero, norm_eq_zero] at hz
      exact (hP hz).elim
    · intro z _
      rw [eval_C]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hval (w : ℂ) : P.eval w = P.coeff 0 :=
        (congrArg (fun Q : Polynomial ℂ => Q.eval w) e).trans eval_C
      simp only [hval, le_refl]
  have hP0 : P ≠ 0 := fun h => hP (by simp [h])
  have hd : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hP0]
    exact_mod_cast hdeg
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hd
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr ha
  let F : Polynomial ℂ := X - C a
  change P = F * R at hR
  have hFdeg : F.natDegree = 1 := natDegree_X_sub_C a
  have hR0 : R ≠ 0 := by
    intro hr
    apply hP0
    simpa [hr] using hR
  have hF0 : F ≠ 0 := by
    intro hf
    apply hP0
    simpa [hf] using hR
  have hdeg' : P.natDegree = 1 + R.natDegree := by
    rw [hR, natDegree_mul hF0 hR0, hFdeg]
  have hprod : F.eval 1 * R.eval 1 ≠ 0 := by simpa [hR] using hP
  obtain ⟨G, hGdeg, hGsym, hGroot, hG1, hGdom⟩ :=
    linear_replacement hFdeg.le (left_ne_zero_of_mul hprod)
  obtain ⟨S, hSdeg, hSsym, hSroot, hS1, hSdom⟩ :=
    can_move_roots R (right_ne_zero_of_mul hprod)
  have hG0 : G ≠ 0 := by
    intro he
    simp [he] at hGdeg
  have hS0 : S ≠ 0 := by
    intro he
    exact (right_ne_zero_of_mul hprod) (norm_eq_zero.mp (by simpa [he] using hS1.symm))
  refine ⟨G * S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_mul hG0 hS0, hGdeg, hSdeg, hdeg']
  · intro z hz
    rw [eval_mul, hdeg', pow_add, pow_one, map_mul]
    conv_lhs => rw [hGsym z hz, hSsym z hz]
    ring
  · intro z hz
    rw [eval_mul, mul_eq_zero] at hz
    exact hz.elim (hGroot z) (hSroot z)
  · rw [eval_mul, hR, eval_mul, norm_mul, norm_mul, hG1, hS1]
  · intro z hz
    rw [eval_mul, hR, eval_mul, norm_mul, norm_mul]
    gcongr
    · exact hGdom z hz
    · exact hSdom z hz
termination_by P.natDegree
decreasing_by omega

private theorem lpPow_mono {P Q : Polynomial ℂ} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ ‖P.eval z‖) :
    lpPow Q p ≤ lpPow P p := by
  unfold lpPow
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity)
  · apply Continuous.intervalIntegrable
    apply Continuous.rpow_const _ (fun _ => Or.inr hp)
    fun_prop
  · apply Continuous.intervalIntegrable
    apply Continuous.rpow_const _ (fun _ => Or.inr hp)
    fun_prop
  · intro x _
    exact Real.rpow_le_rpow (norm_nonneg _) (h _ (Complex.norm_exp_ofReal_mul_I x)) hp

private noncomputable def rotate (P : Polynomial ℂ) (θ : ℝ) : Polynomial ℂ :=
  P.comp (C (Complex.exp (θ * Complex.I)) * X)

private theorem rotate_degree (P : Polynomial ℂ) (θ : ℝ) :
    (rotate P θ).natDegree ≤ P.natDegree := by
  unfold rotate
  have hc : (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans_eq natDegree_X
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hc).trans_eq (mul_one _))

private theorem rotate_eval (P : Polynomial ℂ) (θ x : ℝ) :
    (rotate P θ).eval (Complex.exp (x * Complex.I)) =
      P.eval (Complex.exp ((x + θ : ℝ) * Complex.I)) := by
  rw [rotate, eval_comp, eval_mul, eval_C, eval_X, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_comm (Complex.exp _)]

private theorem lpPow_rotate (P : Polynomial ℂ) (p θ : ℝ) :
    lpPow (rotate P θ) p = lpPow P p := by
  let f (x : ℝ) : ℝ := ‖P.eval (Complex.exp (x * Complex.I))‖ ^ p
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro x
    dsimp [f]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have hex : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [hex, mul_one]
  unfold lpPow
  simp_rw [rotate_eval]
  change (1 / (2 * Real.pi)) * (∫ x in (0 : ℝ)..2 * Real.pi, f (x + θ)) =
    (1 / (2 * Real.pi)) * (∫ x in (0 : ℝ)..2 * Real.pi, f x)
  rw [intervalIntegral.integral_comp_add_right]
  congr 1
  simpa only [zero_add, add_comm (2 * Real.pi) θ] using hf.intervalIntegral_add_eq θ 0

private theorem lpPow_nonneg (P : Polynomial ℂ) (p : ℝ) :
    0 ≤ lpPow P p := by
  unfold lpPow
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity)
  intro t _
  positivity

/-- Even-degree case after symmetrization at the evaluation point 1. -/
def H1 : Prop := ∀ (d : ℕ) (p : ℝ), Even d → 2 ≤ p → ∀ P : Polynomial ℂ,
  P.natDegree = d → (∀ z : ℂ, ‖z‖ = 1 → P.eval z = z ^ d * (starRingEnd ℂ) (P.eval z)) →
    (∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1) →
    ‖P.eval 1‖ ^ p ≤ ((d : ℝ) * p / 2 + 1) * lpPow P p

/-- Odd-degree case after symmetrization at the evaluation point 1. -/
def H2 : Prop := ∀ (d : ℕ) (p : ℝ), Odd d → 2 ≤ p → ∀ P : Polynomial ℂ,
  P.natDegree = d → (∀ z : ℂ, ‖z‖ = 1 → P.eval z = z ^ d * (starRingEnd ℂ) (P.eval z)) →
    (∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1) →
    ‖P.eval 1‖ ^ p ≤ ((d : ℝ) * p / 2 + 1) * lpPow P p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_22035.main := by
  intro hEven hOdd d p hp P hd θ
  let R := rotate P θ
  have hr : R.eval 1 = P.eval (Complex.exp (θ * Complex.I)) := by
    simpa [R] using rotate_eval P θ 0
  by_cases hR : R.eval 1 = 0
  · rw [← hr, hR, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    exact mul_nonneg (by positivity) (lpPow_nonneg P p)
  obtain ⟨Q, hQ, hSym, hRoots, heq, hnorm⟩ := can_move_roots R hR
  have hbound := (Nat.even_or_odd R.natDegree).elim
    (fun h => hEven R.natDegree p h hp Q hQ hSym hRoots)
    (fun h => hOdd R.natDegree p h hp Q hQ hSym hRoots)
  have hcmp := lpPow_mono (show 0 ≤ p by linarith) hnorm
  have hdeg : (R.natDegree : ℝ) ≤ d := by exact_mod_cast (rotate_degree P θ).trans hd
  rw [heq, hr] at hbound
  refine hbound.trans ?_
  have hnorm' : lpPow Q p ≤ lpPow P p := hcmp.trans_eq (lpPow_rotate P p θ)
  apply mul_le_mul _ hnorm' (lpPow_nonneg Q p) (by positivity)
  gcongr

theorem remaining_necessary (h : type_of% @OMA.S_arxiv_2509_22035.main) : H1 ∧ H2 := by
  constructor <;> intro d p _ hp P hd _ _ <;> simpa using h d p hp P hd.le 0

end OMA.R_arxiv_2509_22035_R1
