-- Adapted from lefttosolve2/open-math-agents#58282 (Apache-2.0); modified.
import OMAStatements.S_arxiv_2306_14550
import Mathlib

open MeasureTheory Filter Set OMA.S_arxiv_2306_14550
open scoped Topology ContDiff

namespace FocusCollision

noncomputable def window (x : ℝ) : ℂ := ((max 0 (min 1 (6 - |x|)) : ℝ) : ℂ)

lemma window_flat {x : ℝ} (h : |x| ≤ 5) : window x = 1 := by
  simp [window,min_eq_left (show 1 ≤ 6-|x| by linarith)]

lemma window_zero {x : ℝ} (h : 6 ≤ |x|) : window x = 0 := by
  have h' : min 1 (6-|x|) ≤ 0 := le_trans (min_le_right ..) (by linarith)
  simp [window,max_eq_left h']

noncomputable def profile (a t : ℝ) : ℝ :=
  if t < -10 then 1 else if t < -1 then 8 else if t < 1 then a else if t < 10 then 8 else 1

lemma pieceLT {f g : ℝ → ℝ} (b : ℝ) (hf : Pieces f) (hg : Pieces g) :
    Pieces (fun t => if t < b then f t else g t) := by
  convert Pieces.cut b (g b) hf hg using 1
  funext t
  split_ifs <;> simp_all

lemma profile_pieces (a : ℝ) : Pieces (profile a) := by
  unfold profile
  repeat' first | apply pieceLT | exact Pieces.continuous continuous_const

noncomputable def small : Signal :=
  indicatorConstLp 2 measurableSet_Icc (measure_Icc_lt_top (μ := volume)).ne (1:ℂ)
  (s := Icc (0:ℝ) (1/8))

noncomputable def large : Signal := (2:ℝ) • small

lemma norm_small : 0 < ‖small‖ := by
  rw [small, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real, Real.volume_Icc]
  positivity

lemma norm_large : ‖large‖ = 2 * ‖small‖ := by simp [large,norm_smul]

noncomputable def amplitude (f : Signal) : ℝ := max 1 (7 - 3 * ‖f‖ / ‖small‖)
noncomputable def focus (f : Signal) := profile (amplitude f)

lemma amp_small : amplitude small = 4 := by
  have hr : 3 * ‖small‖ / ‖small‖ = 3 := mul_div_cancel_right₀ _ norm_small.ne'
  norm_num [amplitude,hr]

lemma amp_large : amplitude large = 1 := by
  have hr : 3 * (2 * ‖small‖) / ‖small‖ = 6 := by field_simp [norm_small.ne']; ring
  norm_num [amplitude,norm_large,hr]

lemma admissible : AdmissibleFocus focus := by
  refine ⟨?_, fun f _ _ => ⟨_,profile_pieces (amplitude f), fun _ _ => rfl⟩, ?_,?_⟩
  · intro f t
    unfold focus profile
    split_ifs <;> first | exact le_max_left .. | norm_num
  · intro f
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot (-10:ℝ)] with t ht
      simp [focus,profile,ht]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (10:ℝ)] with t ht
      simp [focus,profile,show ¬t < -10 by linarith, show ¬t < -1 by linarith,
        show ¬ t < 1 by linarith,not_lt.mpr ht]
  · intro f
    have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (E := ℝ) (μ := volume)
      (p := 2) (by norm_num)
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd f)
    refine ⟨u,hu,ht,?_⟩
    intro ε hε
    have hc : Continuous amplitude := by unfold amplitude; fun_prop
    have he := Metric.tendsto_nhds.mp (hc.continuousAt.tendsto.comp ht) ε hε
    filter_upwards [he] with n hn
    intro t
    unfold focus profile
    split_ifs <;> simpa [Real.dist_eq,hε] using hn <;> simp [hε]

lemma collision {t x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/8)) :
    (Real.sqrt (profile 4 t) : ℂ) * window (profile 4 t * (x-t)) =
    2 * ((Real.sqrt (profile 1 t) : ℂ) * window (profile 1 t * (x-t))) := by
  obtain ⟨hx₁,hx₂⟩ := hx
  unfold profile
  split_ifs with h₁ h₂ h₃ h₄
  · rw [window_zero (le_abs_self _ |> le_trans (by linarith : 6 ≤ 1*(x-t)))]
    simp
  · rw [window_zero (le_abs_self _ |> le_trans (by linarith : 6 ≤ 8*(x-t)))]
    simp
  · rw [window_flat (abs_le.mpr ⟨by linarith,by linarith⟩),
      window_flat (abs_le.mpr ⟨by linarith,by linarith⟩)]
    norm_num
  · rw [window_zero (neg_le_abs _ |> le_trans (by linarith : 6 ≤ -(8*(x-t))))]
    simp
  · rw [window_zero (neg_le_abs _ |> le_trans (by linarith : 6 ≤ -(1*(x-t))))]
    simp

end FocusCollision

open FocusCollision

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14550.main := by
  intro γ _ _ _
  refine ⟨window,focus,by unfold window; fun_prop,?_,window_flat (by norm_num),admissible,?_,?_⟩
  · apply HasCompactSupport.intro' (isCompact_Icc (a := (-6:ℝ)) (b := 6)) isClosed_Icc
    intro x hx
    apply window_zero
    by_contra! h
    exact hx (abs_le.mp h.le)
  · intro f t
    unfold focus profile
    have h : amplitude f ≤ 8 := by
      unfold amplitude
      apply max_le (by norm_num)
      have := div_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)) (norm_nonneg f)) norm_small.le
      linarith
    split_ifs <;> first | exact h | norm_num
  · intro inj
    have he : coefficients γ window focus small = coefficients γ window focus large := by
      funext t freq
      apply integral_congr_ae
      have hs : ⇑small =ᵐ[volume] (Icc (0:ℝ) (1/8)).indicator (fun _ => (1:ℂ)) :=
        indicatorConstLp_coeFn
      have hl : ⇑large =ᵐ[volume] (2:ℝ) • (⇑small : ℝ → ℂ) := Lp.coeFn_smul ..
      filter_upwards [hs,hl] with x hx hg
      simp only [focus,amp_small,amp_large,Pi.smul_apply,Complex.real_smul] at *
      by_cases hm : x ∈ Icc (0:ℝ) (1/8)
      · rw [Set.indicator_of_mem hm] at hx
        rw [hg,hx]
        have hh := congrArg star (collision (t := t) hm)
        simp only [star_mul', star_ofNat] at hh ⊢
        push_cast
        linear_combination (star (Complex.exp (2 * Real.pi * Complex.I * γ freq * x)) *
          star (Real.sqrt (deriv γ freq) : ℂ)) * hh
      · rw [Set.indicator_of_notMem hm] at hx
        simp [hg,hx]
    have hnorm := congrArg norm (inj he)
    rw [norm_large] at hnorm
    linarith [norm_small]
