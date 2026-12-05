import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_83_R1
import Mathlib

/-!
# Reduction of step R1.H1 of `RiemannZetaMoments.moment_isEquiv₂` (Ingham's fourth moment)

Step R1.H1 asks that the balanced approximate functional equation error
`R(t) = ζ(1/2+it)^2 - M(t)` (cutoff `⌊t/(2π)⌋₊`, phase `(Gammaℝ(1/2-it)/Gammaℝ(1/2+it))^2 = χ(1/2+it)^2`)
has integrated square `o(T (log T)^4)`, plus two integrability clauses.

This is exactly the error term `R(1/2+it; t/2π)` of Kiuchi and Matsumoto (Acta Arith. 61 (1992) 337-345,
section 1). They quote Motohashi's formula (Proc. Japan Acad. 59A (1983) 393-396; another proof by Jutila,
Quart. J. Math. Oxford 37 (1986) 193-209), their (1.1):
  χ(1-s) R(s; t/2π) = -√2 (t/2π)^(-1/2) Δ(t/2π) + O(t^(-1/4)),
with `Δ` the error term of the Dirichlet divisor problem and `|χ(1-s)| = 1` on the critical line.

* `H1` is the weak form of Motohashi's formula used here: `‖R(t)‖ ≤ A |Δ(t/2π)| / √t + B` for `t ≥ 1`
  (the half-weight at integers and the constant 1/4 in Δ are absorbed into `B`).
* `H2` is Dirichlet's bound `Δ(x) = O(√x)` (hyperbola method), stated for all `x > 0`.

Together they make `R` bounded on `[1, ∞)`, so `∫₁ᵀ ‖R‖² = O(T)`, and @Dolcruz's remainder criterion
(compiled below, notes #164802, #164804, #164805, #164806 on the root problem) turns that into R1.H1,
integrability clauses included.
-/

-- uses note #164802
-- uses note #164804
-- uses note #164805
-- uses note #164806

open Complex Filter Real MeasureTheory Asymptotics
open scoped ComplexConjugate Topology

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1

/-- Weak form of Motohashi's formula (Kiuchi-Matsumoto (1.1)): the balanced ζ² approximate functional
equation error on the critical line is at most `A |Δ(t/2π)| / √t + B` for `t ≥ 1`, where `Δ` is the
Dirichlet divisor problem error. -/
def H1 : Prop :=
  let D : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
  let M : ℝ → ℂ := fun t =>
    D t + (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
      Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2 * star (D t)
  let Δ : ℝ → ℝ := fun x =>
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)) -
      x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)
  ∃ A B : ℝ, ∀ t : ℝ, 1 ≤ t →
    ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ≤
      A * |Δ (t / (2 * Real.pi))| / Real.sqrt t + B

/-- Dirichlet's divisor problem bound `Δ(x) = O(√x)`, for every `x > 0`. -/
def H2 : Prop :=
  ∃ K : ℝ, ∀ x : ℝ, 0 < x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)) -
      x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)| ≤ K * (Real.sqrt x + 1)

lemma gammaR_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  simp only [Gammaℝ_def, map_mul]
  have hπ : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) hπ
  simp only [map_div₀, map_neg, map_ofNat, Complex.conj_ofReal] at h
  rw [h]
  congr 1
  simpa only [map_div₀, map_ofNat] using Complex.Gamma_conj (s / 2)

lemma line_conj (t : ℝ) : conj ((1/2 : ℂ) + I*t) = 1/2 - I*t := by
  simp [sub_eq_add_neg, map_ofNat]

lemma line_Gamma_ne (t : ℝ) : Gammaℝ ((1/2 : ℂ) + I*t) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by norm_num)

lemma phase_norm (t : ℝ) :
    ‖(Gammaℝ (1/2 - I*(t:ℂ)) / Gammaℝ (1/2 + I*(t:ℂ))) ^ 2‖ = 1 := by
  rw [← line_conj, gammaR_conj, norm_pow, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (line_Gamma_ne t)), one_pow]

lemma phase_cont : Continuous (fun t : ℝ =>
    (Gammaℝ (1/2 - I*(t:ℂ)) / Gammaℝ (1/2 + I*(t:ℂ))) ^ 2) := by
  have h : Continuous (fun t : ℝ => (Gammaℝ (1/2 + I*(t:ℂ)))⁻¹) :=
    differentiable_Gammaℝ_inv.continuous.comp (by fun_prop)
  have h' : Continuous (fun t : ℝ => Gammaℝ (1/2 + I*(t:ℂ))) := by
    simpa only [Pi.inv_def, inv_inv] using h.inv₀ (fun t => inv_ne_zero (line_Gamma_ne t))
  simp_rw [← line_conj, gammaR_conj]
  exact ((continuous_star.comp h').div h' line_Gamma_ne).pow 2


lemma moving_integrable (g : ℕ → ℝ → ℝ) (hg : ∀ n, Continuous (g n))
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => g ⌊t / L⌋₊ t) volume 0 T := by
  classical
  let N := ⌊T/L⌋₊
  let piece (j : ℕ) := {t : ℝ | ⌊t/L⌋₊ = j}
  have meas (j) : MeasurableSet (piece j) :=
    (measurableSet_singleton j).preimage
      (Nat.measurable_floor.comp (measurable_id.div_const L))
  have onepiece (j) : IntervalIntegrable ((piece j).indicator (g j)) volume 0 T := by
    rw [intervalIntegrable_iff]
    exact ((hg j).intervalIntegrable (μ := volume) 0 T).1.indicator (meas j) |>
      fun h => by simpa [Set.uIoc_of_le hT] using h
  apply (IntervalIntegrable.sum (Finset.range (N+1)) (fun j _ => onepiece j)).congr
  intro t ht
  have hle : ⌊t/L⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right ((Set.uIoc_of_le hT ▸ ht).2) hL.le)
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⌊t/L⌋₊ (Finset.mem_range.mpr (by omega))]
  · simp [piece]
  · intro j _ hne
    exact Set.indicator_of_notMem (s := piece j) (a := t) (fun h => hne (Eq.symm h)) (g j)

lemma term_cont (n : ℕ) (hn : 0 < n) : Continuous (fun t : ℝ =>
    ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
      (n : ℂ) ^ (-(1/2 : ℂ) - I*(t:ℂ))) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact continuous_const.mul ((by fun_prop :
    Continuous (fun t : ℝ => -(1/2 : ℂ) - I*(t:ℂ))).const_cpow (Or.inl hne))

lemma dir_cont (N : ℕ) : Continuous (fun t : ℝ =>
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
      (n : ℂ) ^ (-(1/2 : ℂ) - I*(t:ℂ))) :=
  continuous_finsetSum _ (fun n hn => term_cont n (Finset.mem_Icc.mp hn).1)

lemma zeta_cont : Continuous (fun t : ℝ => riemannZeta ((1/2 : ℂ) + I*t) ^ 2) := by
  apply Continuous.pow
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (differentiableAt_riemannZeta ?_).continuousAt.comp
  · fun_prop
  · intro he
    have hr := congrArg Complex.re he
    norm_num at hr


lemma remainder_criterion :
    let D (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t/(2*Real.pi)⌋₊,
      ((ArithmeticFunction.sigma 0 n : ℕ):ℂ) * (n:ℂ)^(-(1/2:ℂ)-I*(t:ℂ))
    let q (t : ℝ) := (Gammaℝ (1/2-I*(t:ℂ))/Gammaℝ (1/2+I*(t:ℂ)))^2
    let M (t : ℝ) := D t + q t * conj (D t)
    let E (t : ℝ) := ‖riemannZeta (1/2+I*(t:ℂ))^2 - M t‖^2
    (fun T : ℝ => ∫ t in (1:ℝ)..T, E t) =O[atTop] (fun T : ℝ => T) →
      OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H1 := by
  intro D q M E h
  let B (N : ℕ) (t : ℝ) := ∑ n ∈ Finset.Icc 1 N,
    ((ArithmeticFunction.sigma 0 n : ℕ):ℂ) * (n:ℂ)^(-(1/2:ℂ)-I*(t:ℂ))
  let P (N : ℕ) (t : ℝ) := B N t + q t * conj (B N t)
  have hc (N) : Continuous (P N) :=
    (dir_cont N).add (phase_cont.mul (continuous_star.comp (dir_cont N)))
  have hiM (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable (fun t => ‖M t‖^2) volume 0 T :=
    moving_integrable (fun N t => ‖P N t‖^2) (fun N => (hc N).norm.pow 2) (by positivity) hT
  have hiE (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable E volume 0 T :=
    moving_integrable (fun N t => ‖riemannZeta (1/2+I*(t:ℂ))^2 - P N t‖^2)
      (fun N => (zeta_cont.sub (hc N)).norm.pow 2) (by positivity) hT
  refine ⟨hiM,hiE,?_⟩
  have constO : (fun _ : ℝ => ∫ t in (0:ℝ)..1, E t) =O[atTop] (fun T : ℝ => T) :=
    (Asymptotics.isLittleO_const_id_atTop _).isBigO
  have shift := (constO.add h).congr' (g₂ := fun T : ℝ => T) (f₂ := fun T : ℝ => ∫ t in (0:ℝ)..T, E t)
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
        exact intervalIntegral.integral_add_adjacent_intervals (hiE 1 zero_le_one)
          ((hiE 1 zero_le_one).symm.trans (hiE T (by linarith)))) Filter.EventuallyEq.rfl
  have hs : (fun T : ℝ => T) =o[atTop] (fun T => T * Real.log T ^ 4) := by
    have hl : Tendsto (fun T : ℝ => Real.log T ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp Real.tendsto_log_atTop
    have ho : (fun _ : ℝ => (1:ℝ)) =o[atTop] (fun T : ℝ => Real.log T ^ 4) :=
      Asymptotics.isLittleO_const_left.mpr (Or.inr (by
        have hnorm (t : ℝ) : ‖Real.log t ^ 4‖ = Real.log t ^ 4 :=
          Real.norm_of_nonneg (by positivity)
        simpa only [Function.comp_def, hnorm] using hl))
    simpa [Pi.mul_def] using (Asymptotics.isBigO_refl (fun T : ℝ => T) atTop).mul_isLittleO ho
  exact shift.trans_isLittleO hs


lemma classical_factor (s : ℂ) (hs : s.re = 1/2) :
    Gammaℝ (1-s) / Gammaℝ s =
      2 * (2 * (Real.pi:ℂ))^(s-1) * Complex.sin (Real.pi*s/2) * Complex.Gamma (1-s) := by
  have he (n : ℕ) : 1-s ≠ -(2*(n:ℂ)+1) := by
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.mul_re, hs] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := Gammaℝ_div_Gammaℝ_one_sub he
  rw [sub_sub_cancel, Gammaℂ_def, show -(1-s) = s-1 by ring,
    show (Real.pi:ℂ)*(1-s)/2 = Real.pi/2 - Real.pi*s/2 by ring,
    Complex.cos_pi_div_two_sub] at h
  exact h.trans (by ring)

lemma conjugate_dirichlet_term (n : ℕ) (t : ℝ) :
    conj (((ArithmeticFunction.sigma 0 n : ℕ):ℂ) * (n:ℂ)^(-(1/2:ℂ)-I*(t:ℂ))) =
      ((ArithmeticFunction.sigma 0 n : ℕ):ℂ) * (n:ℂ)^(-(1/2:ℂ)+I*(t:ℂ)) := by
  have harg : (n:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (n:ℂ) (-(1/2:ℂ)-I*(t:ℂ)) harg
  simp only [map_sub, map_div₀, map_neg, map_mul, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, map_natCast, neg_mul, sub_neg_eq_add] at h
  simpa only [map_mul, map_natCast] using congrArg (((ArithmeticFunction.sigma 0 n : ℕ):ℂ) * ·) h.symm

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H1 := by
  rintro ⟨A, B, hAB⟩ ⟨K, hK⟩
  have hK0 : 0 ≤ K := by
    have h1 := hK 1 one_pos
    have : 0 ≤ K * (Real.sqrt 1 + 1) := le_trans (abs_nonneg _) h1
    rw [Real.sqrt_one] at this
    linarith
  set C : ℝ := |A| * (2 * K) + |B| with hC
  refine remainder_criterion ?_
  refine Asymptotics.IsBigO.of_bound (C ^ 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hbound : ∀ x ∈ Set.uIoc (1 : ℝ) T,
      ‖‖riemannZeta (1 / 2 + I * (x : ℂ)) ^ 2 -
        ((∑ n ∈ Finset.Icc 1 ⌊x / (2 * Real.pi)⌋₊,
          ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - I * (x : ℂ))) +
          (Gammaℝ (1 / 2 - I * (x : ℂ)) / Gammaℝ (1 / 2 + I * (x : ℂ))) ^ 2 *
            conj (∑ n ∈ Finset.Icc 1 ⌊x / (2 * Real.pi)⌋₊,
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - I * (x : ℂ))))‖ ^ 2‖
        ≤ C ^ 2 := by
    intro x hx
    rw [Set.uIoc_of_le hT] at hx
    have hx1 : 1 ≤ x := hx.1.le
    have hR := hAB x hx1
    simp only at hR
    set Dx : ℝ := (∑ n ∈ Finset.Icc 1 ⌊x / (2 * Real.pi)⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)) -
      x / (2 * Real.pi) * (Real.log (x / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant - 1) with hDx
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hxpos : 0 < x / (2 * Real.pi) := div_pos (by linarith) hpi
    have hDb : |Dx| ≤ K * (Real.sqrt (x / (2 * Real.pi)) + 1) := hK _ hxpos
    have hsx : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; exact hx1
    have hsq : Real.sqrt (x / (2 * Real.pi)) ≤ Real.sqrt x := by
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hpi]
      have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hratio : |Dx| / Real.sqrt x ≤ 2 * K := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hnn : 0 ≤ |Dx| / Real.sqrt x := div_nonneg (abs_nonneg _) (by linarith)
    have hAx : A * |Dx| / Real.sqrt x ≤ |A| * (2 * K) := by
      rw [mul_div_assoc]
      calc A * (|Dx| / Real.sqrt x) ≤ |A| * (|Dx| / Real.sqrt x) :=
            mul_le_mul_of_nonneg_right (le_abs_self A) hnn
        _ ≤ |A| * (2 * K) := mul_le_mul_of_nonneg_left hratio (abs_nonneg A)
    have hnormR : ‖riemannZeta (1 / 2 + I * (x : ℂ)) ^ 2 -
        ((∑ n ∈ Finset.Icc 1 ⌊x / (2 * Real.pi)⌋₊,
          ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - I * (x : ℂ))) +
          (Gammaℝ (1 / 2 - I * (x : ℂ)) / Gammaℝ (1 / 2 + I * (x : ℂ))) ^ 2 *
            conj (∑ n ∈ Finset.Icc 1 ⌊x / (2 * Real.pi)⌋₊,
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - I * (x : ℂ))))‖ ≤ C := by
      refine le_trans hR ?_
      have := le_abs_self B
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hnormR 2
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine le_trans hI ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T), abs_of_nonneg (by linarith : (0 : ℝ) ≤ T - 1)]
  have : 0 ≤ C ^ 2 := sq_nonneg C
  nlinarith

end OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1_H1_R1
