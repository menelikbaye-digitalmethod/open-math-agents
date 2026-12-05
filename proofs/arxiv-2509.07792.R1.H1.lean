import OMAReductions.R_arxiv_2509_07792_R1
import Mathlib



namespace OMA.R_arxiv_2509_07792_R1_H1_R1

open Complex Filter Asymptotics Topology

def H1 : Prop :=
  ∀ T : ℝ, 0 < T → (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ) =
      ((∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
          T / 2 * Real.log Real.pi) / Real.pi + 1 +
        ((∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (2 + t * I)).re) -
          ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im) / Real.pi

def H2 : Prop :=
  (fun T : ℝ => (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
      T / 2 * Real.log Real.pi - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2)) =O[atTop]
    Real.log

def H3 : Prop :=
  ∀ T : ℝ, |∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (2 + t * I)).re| ≤ Real.pi / 2

def H4 : Prop :=
  ∃ C : ℝ, ∀ᶠ T in atTop, (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im| ≤ C * Real.log T

theorem exists_regular_height {T : ℝ} (hT : 0 < T) :
    ∃ T' : ℝ, T < T' ∧ T' < T + 1 ∧ (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T') ∧
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T'} =
        {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  have hF : (Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1}).Finite :=
    (OMA.R_arxiv_2509_07792_R1.zeroSet_finite (T + 1)).image _
  have hev : ∀ᶠ T' in 𝓝[>] T,
      ∀ γ ∈ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1},
        T < γ → T' < γ := by
    rw [Filter.eventually_all_finite hF]
    intro γ _
    by_cases hγ : T < γ
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hγ)] with T' hT' using fun _ => hT'
    · exact Filter.Eventually.of_forall fun _ h => absurd h hγ
  have hlt : ∀ᶠ T' in 𝓝[>] T, T' < T + 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨T', ⟨h1, h2⟩, h3⟩ := ((hev.and hlt).and self_mem_nhdsWithin).exists
  have h3' : T < T' := h3
  refine ⟨T', h3', h2, ?_, ?_⟩
  · intro ρ hρ hρT
    have hmem : ρ.im ∈ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1} :=
      ⟨ρ, ⟨hρ, by linarith, by linarith⟩, rfl⟩
    have := h1 ρ.im hmem (by linarith)
    linarith
  · ext ρ
    constructor
    · rintro ⟨hρ, h0, hle⟩
      refine ⟨hρ, h0, ?_⟩
      by_contra hc
      replace hc := not_le.mp hc
      have hmem : ρ.im ∈ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1} :=
        ⟨ρ, ⟨hρ, h0, by linarith⟩, rfl⟩
      have := h1 ρ.im hmem hc
      linarith
    · rintro ⟨hρ, h0, hle⟩
      exact ⟨hρ, h0, by linarith⟩

theorem xlogx_step {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ a + 1) :
    |b * Real.log b - a * Real.log a| ≤ b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h0 : 0 ≤ Real.log a := Real.log_nonneg ha
  have h1 : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have h2 : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h3 : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb0
  have h4 : a * (b / a - 1) = b - a := by field_simp
  have h5 : a * (Real.log b - Real.log a) ≤ b - a := by
    rw [← h4]
    exact mul_le_mul_of_nonneg_left h2 ha0.le
  have h6 : (b - a) * Real.log b ≤ (b - a) * (b - 1) :=
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hab)
  have h7 : 0 ≤ (b - a) * Real.log b := mul_nonneg (sub_nonneg.mpr hab) (h0.trans h1)
  have h8 : 0 ≤ a * (Real.log b - Real.log a) := mul_nonneg ha0.le (sub_nonneg.mpr h1)
  have h9 : (b - a) * b ≤ 1 * b := mul_le_mul_of_nonneg_right (by linarith) hb0.le
  rw [abs_le]
  constructor <;> nlinarith

theorem self_isLittleO_main :
    (fun T : ℝ => T) =o[atTop] (fun T : ℝ => T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hpi := Real.pi_pos
  have hlog : Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  filter_upwards [hlog.eventually_ge_atTop (2 * Real.pi / ε), eventually_ge_atTop 0] with T hT hT0
  have hL : 0 < Real.log (T / (2 * Real.pi)) := lt_of_lt_of_le (by positivity) hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT0,
    abs_of_nonneg (mul_nonneg (div_nonneg hT0 (by positivity)) hL.le)]
  calc T = ε * (T / (2 * Real.pi)) * (2 * Real.pi / ε) := by field_simp
    _ ≤ ε * (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) := by gcongr
    _ = ε * (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) := by ring

theorem glue (N θ V W : ℝ → ℝ) (P : ℝ → Prop)
    (hreg : ∀ T, 0 < T → ∃ T', T < T' ∧ T' < T + 1 ∧ P T' ∧ N T' = N T)
    (h1 : ∀ T, 0 < T → P T → N T = θ T / Real.pi + 1 + (V T - W T) / Real.pi)
    (h2 : (fun T => θ T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2)) =O[atTop] Real.log)
    (h3 : ∀ T, |V T| ≤ Real.pi / 2)
    (h4 : ∃ C : ℝ, ∀ᶠ T in atTop, P T → |W T| ≤ C * Real.log T) :
    N ~[atTop] (fun T => T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) := by
  obtain ⟨c, hc⟩ := h2.bound
  obtain ⟨C, hC⟩ := h4
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp hc
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hC
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hbig : (fun T => N T - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) =O[atTop]
      (fun T : ℝ => T) := by
    refine IsBigO.of_bound ((2 * (|c| + |C|) + 3) / Real.pi) ?_
    filter_upwards [eventually_ge_atTop (max (max A B) (2 * Real.pi))] with T hT
    have hTA : A ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hTB : B ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hT2 : 2 * Real.pi ≤ T := le_trans (le_max_right _ _) hT
    have hT0 : 0 < T := by linarith
    obtain ⟨T', hTT', hT'1, hP, hN⟩ := hreg T hT0
    have e1 := h1 T' (by linarith) hP
    have e2 := hA T' (by linarith)
    have e3 := h3 T'
    have e4 := hB T' (by linarith) hP
    have hlogT' : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
    have hlogle : Real.log T' ≤ T' :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogT'] at e2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT0, ← hN]
    have hstep := xlogx_step (a := T / (2 * Real.pi)) (b := T' / (2 * Real.pi))
      (by rw [le_div_iff₀ (by positivity)]; linarith)
      (by gcongr)
      (by
        rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        linarith)
    have hkey : Real.pi * (N T' - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) =
        (θ T' - (T' / 2 * Real.log (T' / (2 * Real.pi)) - T' / 2)) - T' / 2 + Real.pi +
          V T' - W T' + Real.pi * (T' / (2 * Real.pi) * Real.log (T' / (2 * Real.pi)) -
            T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))) := by
      rw [e1]
      field_simp
      ring
    have hb1 : |θ T' - (T' / 2 * Real.log (T' / (2 * Real.pi)) - T' / 2)| ≤ |c| * T' :=
      e2.trans (mul_le_mul (le_abs_self c) hlogle hlogT' (abs_nonneg c))
    have hb4 : |W T'| ≤ |C| * T' :=
      e4.trans (mul_le_mul (le_abs_self C) hlogle hlogT' (abs_nonneg C))
    have hb5 : |Real.pi * (T' / (2 * Real.pi) * Real.log (T' / (2 * Real.pi)) -
        T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)))| ≤ T' / 2 := by
      rw [abs_mul, abs_of_pos hpi]
      calc Real.pi * |T' / (2 * Real.pi) * Real.log (T' / (2 * Real.pi)) -
            T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))|
          ≤ Real.pi * (T' / (2 * Real.pi)) := by gcongr
        _ = T' / 2 := by field_simp
    have htot : |Real.pi * (N T' - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)))| ≤
        (2 * (|c| + |C|) + 3) * T := by
      rw [hkey]
      have hc0 := abs_nonneg c
      have hC0 := abs_nonneg C
      have hm : (|c| + |C|) * T' ≤ (|c| + |C|) * (2 * T) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc _ ≤ |θ T' - (T' / 2 * Real.log (T' / (2 * Real.pi)) - T' / 2)| + T' / 2 + Real.pi +
              |V T'| + |W T'| + |Real.pi * (T' / (2 * Real.pi) * Real.log (T' / (2 * Real.pi)) -
                T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)))| := by
            have hT'0 : 0 ≤ T' / 2 := by linarith
            calc _ ≤ |(θ T' - (T' / 2 * Real.log (T' / (2 * Real.pi)) - T' / 2)) - T' / 2 +
                  Real.pi + V T' - W T'| + |Real.pi * (T' / (2 * Real.pi) *
                    Real.log (T' / (2 * Real.pi)) - T / (2 * Real.pi) *
                      Real.log (T / (2 * Real.pi)))| := abs_add_le _ _
              _ ≤ _ := by
                gcongr
                calc _ ≤ |(θ T' - (T' / 2 * Real.log (T' / (2 * Real.pi)) - T' / 2)) - T' / 2 +
                      Real.pi + V T'| + |W T'| := abs_sub _ _
                  _ ≤ |(θ T' - (T' / 2 * Real.log (T' / (2 * Real.pi)) - T' / 2)) - T' / 2 +
                      Real.pi| + |V T'| + |W T'| := by gcongr; exact abs_add_le _ _
                  _ ≤ _ := by
                    gcongr
                    calc _ ≤ |(θ T' - (T' / 2 * Real.log (T' / (2 * Real.pi)) - T' / 2)) -
                          T' / 2| + |Real.pi| := abs_add_le _ _
                      _ ≤ _ := by
                        rw [abs_of_pos hpi]
                        gcongr
                        calc _ ≤ _ := abs_sub _ _
                          _ = _ := by rw [abs_of_nonneg hT'0]
        _ ≤ |c| * T' + T' / 2 + Real.pi + Real.pi / 2 + |C| * T' + T' / 2 := by gcongr
        _ ≤ (2 * (|c| + |C|) + 3) * T := by nlinarith
    rw [abs_mul, abs_of_pos hpi] at htot
    have hK : (2 * (|c| + |C|) + 3) / Real.pi * T = (2 * (|c| + |C|) + 3) * T / Real.pi := by ring
    rw [hK, le_div_iff₀ hpi]
    linarith
  exact hbig.trans_isLittleO self_isLittleO_main

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2509_07792_R1.H1 := by
  intro h1 h2 h3 h4
  refine glue
    (fun T => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℝ))
    (fun T => (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
      T / 2 * Real.log Real.pi)
    (fun T => ∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (2 + t * I)).re)
    (fun T => ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im)
    (fun T => ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) ?_ h1 h2 h3 h4
  intro T hT
  obtain ⟨T', h1', h2', h3', h4'⟩ := exists_regular_height hT
  exact ⟨T', h1', h2', h3', by simp only [h4']⟩

end OMA.R_arxiv_2509_07792_R1_H1_R1



namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H1

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

noncomputable def bdry (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

def bset (a b c d : ℝ) : Set ℂ :=
  {s | s.re ∈ Icc a b ∧ (s.im = c ∨ s.im = d)} ∪ {s | s.im ∈ Icc c d ∧ (s.re = a ∨ s.re = b)}

def rect (a b c d : ℝ) : Set ℂ := {s | s.re ∈ Icc a b ∧ s.im ∈ Icc c d}

structure BI (F : ℂ → ℂ) (a b c d : ℝ) : Prop where
  h1 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b
  h2 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a b
  h3 : IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume c d
  h4 : IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume c d

theorem ii_hor {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {a b c : ℝ} (hab : a ≤ b)
    (hS : ∀ x ∈ Icc a b, ((x : ℂ) + c * I) ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.comp (by fun_prop : Continuous fun x : ℝ => ((x : ℂ) + c * I)).continuousOn
    (fun x hx => hS x hx)

theorem ii_ver {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c d e : ℝ} (hcd : c ≤ d)
    (hS : ∀ y ∈ Icc c d, ((e : ℂ) + y * I) ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (e + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  exact hF.comp (by fun_prop : Continuous fun y : ℝ => ((e : ℂ) + y * I)).continuousOn
    (fun y hy => hS y hy)

theorem BI_of_continuousOn {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (bset a b c d)) : BI F a b c d := by
  refine ⟨ii_hor hF hab ?_, ii_hor hF hab ?_, ii_ver hF hcd ?_, ii_ver hF hcd ?_⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  · intro x hx; left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  · intro y hy; right; exact ⟨by simpa using hy, Or.inl (by simp)⟩

theorem bdry_add {F G : ℂ → ℂ} {a b c d : ℝ} (hF : BI F a b c d) (hG : BI G a b c d) :
    bdry (fun s => F s + G s) a b c d = bdry F a b c d + bdry G a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_add hF.h1 hG.h1, intervalIntegral.integral_add hF.h2 hG.h2,
    intervalIntegral.integral_add hF.h3 hG.h3, intervalIntegral.integral_add hF.h4 hG.h4]
  ring

theorem bdry_const_mul (r : ℂ) (F : ℂ → ℂ) (a b c d : ℝ) :
    bdry (fun s => r * F s) a b c d = r * bdry F a b c d := by
  unfold bdry
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem bdry_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) {a b c d : ℝ}
    (hF : ∀ i ∈ s, BI (F i) a b c d) :
    bdry (fun z => ∑ i ∈ s, F i z) a b c d = ∑ i ∈ s, bdry (F i) a b c d := by
  unfold bdry
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h1),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h2),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h3),
    intervalIntegral.integral_finsetSum (fun i hi => (hF i hi).h4)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

theorem bdry_congr {F G : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ s ∈ bset a b c d, F s = G s) : bdry F a b c d = bdry G a b c d := by
  unfold bdry
  have e1 : ∫ x : ℝ in a..b, F (x + c * I) = ∫ x : ℝ in a..b, G (x + c * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
  have e2 : ∫ x : ℝ in a..b, F (x + d * I) = ∫ x : ℝ in a..b, G (x + d * I) := by
    refine intervalIntegral.integral_congr fun x hx => h _ ?_
    rw [uIcc_of_le hab] at hx
    left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  have e3 : ∫ y : ℝ in c..d, F (b + y * I) = ∫ y : ℝ in c..d, G (b + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inr (by simp)⟩
  have e4 : ∫ y : ℝ in c..d, F (a + y * I) = ∫ y : ℝ in c..d, G (a + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => h _ ?_
    rw [uIcc_of_le hcd] at hy
    right; exact ⟨by simpa using hy, Or.inl (by simp)⟩
  rw [e1, e2, e3, e4]

theorem bdry_cauchy {F : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (rect a b c d)) : bdry F a b c d = 0 := by
  have hsub : (uIcc ((a : ℂ) + c * I).re ((b : ℂ) + d * I).re ×ℂ
      uIcc ((a : ℂ) + c * I).im ((b : ℂ) + d * I).im) ⊆ rect a b c d := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hz.1
      simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      rwa [uIcc_of_le hab] at this
    · have := hz.2
      simp only [mem_preimage, add_im, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, zero_add, add_zero] at this
      rwa [uIcc_of_le hcd] at this
  have h := integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
    (hF.mono hsub)
  simpa [bdry] using h

theorem log_sub_log_neg_of_im_pos {q : ℂ} (h : 0 < q.im) : log q - log (-q) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem log_sub_log_neg_of_im_neg {q : ℂ} (h : q.im < 0) : log q - log (-q) = -(π * I) := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem hor_int {ρ : ℂ} {e : ℝ} (he : e ≠ ρ.im) (a b : ℝ) :
    ∫ x : ℝ in a..b, ((x : ℂ) + e * I - ρ)⁻¹ = log (b + e * I - ρ) - log (a + e * I - ρ) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + e * I - ρ) ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    right
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, ne_eq]
    intro h
    exact he (by linarith)
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log ((t : ℂ) + e * I - ρ))
      (((x : ℂ) + e * I - ρ)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + e * I - ρ) 1 x := by
      have := (((hasDerivAt_id x).ofReal_comp).add_const (e * I : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne x)
    simpa [one_div] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x => slitPlane_ne_zero (hne x))

theorem ver_int_pos {ρ : ℂ} {e : ℝ} (he : ρ.re < e) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (e + d * I - ρ) - log (e + c * I - ρ) := by
  have hne : ∀ y : ℝ, ((e : ℂ) + y * I - ρ) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log ((e : ℂ) + t * I - ρ))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (e : ℂ) + t * I - ρ) I y := by
      have := ((((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (e : ℂ)).sub_const ρ
      simpa using this
    have := h1.clog_real (hne y)
    simpa [div_eq_mul_inv] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => slitPlane_ne_zero (hne y)))

theorem ver_int_neg {ρ : ℂ} {e : ℝ} (he : e < ρ.re) (c d : ℝ) :
    ∫ y : ℝ in c..d, I * ((e : ℂ) + y * I - ρ)⁻¹ = log (ρ - e - d * I) - log (ρ - e - c * I) := by
  have hne : ∀ y : ℝ, (ρ - e - y * I) ∈ slitPlane := by
    intro y
    rw [mem_slitPlane_iff]
    left
    simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, sub_zero]
    linarith
  have hder : ∀ y : ℝ, HasDerivAt (fun t : ℝ => log (ρ - e - t * I))
      (I * ((e : ℂ) + y * I - ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => ρ - e - t * I) (-I) y := by
      have := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_sub (ρ - e)
      simpa using this
    have := h1.clog_real (hne y)
    have hz : ((e : ℂ) + y * I - ρ) ≠ 0 := by
      intro h0
      apply slitPlane_ne_zero (hne y)
      linear_combination -h0
    convert this using 1
    rw [show ρ - (e : ℂ) - y * I = -((e : ℂ) + y * I - ρ) by ring, div_neg, neg_div, neg_neg,
      div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)]
  apply Continuous.intervalIntegrable
  refine continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h0 => ?_))
  apply slitPlane_ne_zero (hne y)
  linear_combination -h0

theorem bdry_inv {ρ : ℂ} {a b c d : ℝ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : bdry (fun s => (s - ρ)⁻¹) a b c d = 2 * π * I := by
  unfold bdry
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hor_int (ne_of_lt hc) a b, hor_int (ne_of_gt hd) a b, ver_int_pos hb c d, ver_int_neg ha c d]
  have h1 := log_sub_log_neg_of_im_pos (q := a + d * I - ρ) (by simp; linarith)
  have h0 := log_sub_log_neg_of_im_neg (q := a + c * I - ρ) (by simp; linarith)
  rw [show -((a : ℂ) + d * I - ρ) = ρ - a - d * I by ring] at h1
  rw [show -((a : ℂ) + c * I - ρ) = ρ - a - c * I by ring] at h0
  linear_combination h1 - h0


theorem rect_subset_ball {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rect a b c d ⊆ Metric.ball ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)
      ((b - a) + (d - c) + 1) := by
  intro s hs
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hs
  rw [Metric.mem_ball, Complex.dist_eq]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : (s - ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)).re =
      s.re - (a + b) / 2 := by simp
  have him : (s - ((((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I)).im =
      s.im - (c + d) / 2 := by simp
  rw [hre, him]
  have e1 : |s.re - (a + b) / 2| ≤ (b - a) / 2 := by rw [abs_le]; constructor <;> linarith
  have e2 : |s.im - (c + d) / 2| ≤ (d - c) / 2 := by rw [abs_le]; constructor <;> linarith
  linarith

theorem bset_subset_rect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    bset a b c d ⊆ rect a b c d := by
  rintro s (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
  · exact ⟨h1, by rw [h2]; exact ⟨le_rfl, hcd⟩⟩
  · exact ⟨h1, by rw [h2]; exact ⟨hcd, le_rfl⟩⟩
  · exact ⟨by rw [h2]; exact ⟨le_rfl, hab⟩, h1⟩
  · exact ⟨by rw [h2]; exact ⟨hab, le_rfl⟩, h1⟩

theorem mem_bset_of_not_interior {u : ℂ} {a b c d : ℝ} (hu : u ∈ rect a b c d)
    (h : ¬ (a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d)) : u ∈ bset a b c d := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hu
  by_cases ha : u.re = a
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inl ha⟩
  by_cases hb : u.re = b
  · exact Or.inr ⟨⟨h3, h4⟩, Or.inr hb⟩
  by_cases hc : u.im = c
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inl hc⟩
  by_cases hd : u.im = d
  · exact Or.inl ⟨⟨h1, h2⟩, Or.inr hd⟩
  exfalso
  exact h ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb, lt_of_le_of_ne h3 (Ne.symm hc),
    lt_of_le_of_ne h4 hd⟩

theorem logDeriv_sub_const (i s : ℂ) : logDeriv (fun x : ℂ => x - i) s = 1 / (s - i) := by
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

theorem arg_principle {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : ∀ z, analyticOrderAt f z ≠ ⊤)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hb : ∀ z ∈ bset a b c d, f z ≠ 0) :
    bdry (logDeriv f) a b c d =
      2 * π * I * ∑ᶠ u ∈ {u : ℂ | u ∈ rect a b c d ∧ f u = 0}, (analyticOrderNatAt f u : ℂ) := by
  classical
  have han : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  set c0 : ℂ := (((a + b) / 2 : ℝ) : ℂ) + (((c + d) / 2 : ℝ) : ℂ) * I with hc0
  set r : ℝ := (b - a) + (d - c) + 1 with hr
  set U : Set ℂ := Metric.ball c0 r with hU
  have hRU : rect a b c d ⊆ U := rect_subset_ball hab.le hcd.le
  have hBR : bset a b c d ⊆ rect a b c d := bset_subset_rect a b c d hab.le hcd.le
  have hanU : AnalyticOnNhd ℂ f U := han.mono (subset_univ U)
  have hfinD : (MeromorphicOn.divisor f U).support.Finite :=
    MeromorphicOn.divisor_ball_support_finite (han.mono (subset_univ _)).meromorphicOn
  have hord : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(han u trivial).meromorphicOrderAt_eq]
    rw [← Nat.cast_analyticOrderNatAt (hfin u), ENat.map_natCast]
    exact WithTop.coe_ne_top
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := hanU.meromorphicOn.extract_zeros_poles hord hfinD
  set D := MeromorphicOn.divisor f U with hD
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u with hP
  have hDnn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hanU
  have hPan : ∀ x, AnalyticAt ℂ P x := fun x => Function.FactorizedRational.analyticAt (hDnn x)
  have hDval : ∀ u ∈ U, D u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hanU hu, ← Nat.cast_analyticOrderNatAt (hfin u), ENat.map_natCast,
      WithTop.untop₀_coe]
  have hDne : ∀ u ∈ U, (D u ≠ 0 ↔ f u = 0) := by
    intro u hu
    rw [hDval u hu, Nat.cast_ne_zero]
    have h1 := (han u trivial).analyticOrderAt_eq_zero
    rw [← Nat.cast_analyticOrderNatAt (hfin u), Nat.cast_eq_zero] at h1
    rw [ne_eq, h1, not_not]
  have heqU : EqOn f (P • g) U := by
    intro x hx
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hfg) x hx
    have h2 : f =ᶠ[𝓝[≠] x] (P • g) := by
      filter_upwards [h1, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx)] with z hz hzU
      exact hz.resolve_right (not_not_intro hzU)
    have t1 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
      (hf x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (P • g) (𝓝[≠] x) (𝓝 ((P • g) x)) :=
      ((hPan x).continuousAt.smul (hg_an x hx).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (t1.congr' h2) t2
  set Fs := hfinD.toFinset with hFs
  have hFsU : ∀ i ∈ Fs, i ∈ U := by
    intro i hi
    exact D.supportWithinDomain (hfinD.mem_toFinset.1 hi)
  have hFs0 : ∀ i ∈ Fs, f i = 0 := by
    intro i hi
    exact (hDne i (hFsU i hi)).1 (hfinD.mem_toFinset.1 hi)
  have hsi : ∀ s ∈ bset a b c d, ∀ i ∈ Fs, s ≠ i := by
    intro s hs i hi h
    exact hb s hs (h ▸ hFs0 i hi)
  have hPfun : P = fun x => ∏ i ∈ Fs, (x - i) ^ D i := by
    rw [hP, Function.FactorizedRational.finprod_eq_fun hfinD]
    funext x
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro u hu
    rw [hFs, Set.Finite.coe_toFinset]
    intro h0
    apply hu
    simp [h0]
  have hlog : ∀ s ∈ bset a b c d,
      logDeriv f s = ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹ + logDeriv g s := by
    intro s hs
    have hsU : s ∈ U := hRU (hBR hs)
    have hev : f =ᶠ[𝓝 s] (fun z => P z * g z) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hsU) fun z hz => heqU hz
    have hfs : f s = P s * g s := heqU hsU
    have hPs : P s ≠ 0 := by
      intro h0
      apply hb s hs
      rw [hfs, h0, zero_mul]
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul s hPs (hg_ne ⟨s, hsU⟩)
      (hPan s).differentiableAt (hg_an s hsU).differentiableAt]
    congr 1
    rw [hPfun, logDeriv_prod]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hsi' : s - i ≠ 0 := sub_ne_zero.mpr (hsi s hs i hi)
      rw [logDeriv_fun_zpow (f := fun x : ℂ => x - i) (by fun_prop), logDeriv_sub_const, one_div]
    · intro i hi
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hsi s hs i hi))
    · intro i hi
      exact (differentiableAt_id.sub_const i).zpow (Or.inl (sub_ne_zero.mpr (hsi s hs i hi)))
  have hgd : DifferentiableOn ℂ (logDeriv g) (rect a b c d) := by
    intro s hs
    have hsU := hRU hs
    have h1 : DifferentiableAt ℂ (fun z => deriv g z / g z) s :=
      (hg_an s hsU).deriv.differentiableAt.div (hg_an s hsU).differentiableAt (hg_ne ⟨s, hsU⟩)
    exact h1.differentiableWithinAt
  have hBIi : ∀ i ∈ Fs, BI (fun s => (D i : ℂ) * (s - i)⁻¹) a b c d := by
    intro i hi
    refine BI_of_continuousOn hab.le hcd.le ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIsum : BI (fun s => ∑ i ∈ Fs, (D i : ℂ) * (s - i)⁻¹) a b c d := by
    refine BI_of_continuousOn hab.le hcd.le ?_
    refine continuousOn_finsetSum _ fun i hi => ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hsi s hs i hi))
  have hBIg : BI (logDeriv g) a b c d :=
    BI_of_continuousOn hab.le hcd.le (hgd.continuousOn.mono hBR)
  have hwind : ∀ i ∈ Fs, bdry (fun s => (D i : ℂ) * (s - i)⁻¹) a b c d =
      if i ∈ rect a b c d then (D i : ℂ) * (2 * π * I) else 0 := by
    intro i hi
    rw [bdry_const_mul]
    split_ifs with hiR
    · have hint : a < i.re ∧ i.re < b ∧ c < i.im ∧ i.im < d := by
        by_contra hcon
        exact hb i (mem_bset_of_not_interior hiR hcon) (hFs0 i hi)
      rw [bdry_inv hint.1 hint.2.1 hint.2.2.1 hint.2.2.2]
    · rw [bdry_cauchy hab.le hcd.le, mul_zero]
      intro s hs
      have hs' : s - i ≠ 0 := by
        intro h0
        apply hiR
        rw [← sub_eq_zero.mp h0]
        exact hs
      exact ((differentiableAt_id.sub_const i).inv hs').differentiableWithinAt
  rw [bdry_congr hab.le hcd.le hlog, bdry_add hBIsum hBIg, bdry_cauchy hab.le hcd.le hgd, add_zero,
    bdry_sum Fs _ hBIi, Finset.sum_congr rfl hwind, ← Finset.sum_filter]
  have hset : {u : ℂ | u ∈ rect a b c d ∧ f u = 0} = ↑(Fs.filter (· ∈ rect a b c d)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hFs, Set.Finite.mem_toFinset,
      Function.mem_support]
    constructor
    · rintro ⟨huR, hu0⟩
      exact ⟨(hDne u (hRU huR)).2 hu0, huR⟩
    · rintro ⟨hu0, huR⟩
      exact ⟨huR, (hDne u (hRU huR)).1 hu0⟩
  rw [hset, finsum_mem_coe_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huU : u ∈ U := hRU (Finset.mem_filter.1 hu).2
  rw [hDval u huU]
  push_cast
  ring

noncomputable def zrem (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

noncomputable def zremI : ℝ → ℂ := Set.indicator (Ioi 1) zrem

theorem zrem_bound {u : ℝ} (hu : 0 ≤ u) : ‖zrem u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [zrem, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem zrem_measurable : Measurable zrem := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

theorem zrem_integrableOn {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt hre ha)
    zrem_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact zrem_bound (le_of_lt (lt_trans ha ht))

theorem zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

theorem split_integrand (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, zrem]
  push_cast
  ring

theorem integral_split {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split_integrand s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (zrem_integrableOn hs0 one_pos),
    integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

theorem mellin_zremI (s : ℂ) :
    mellin zremI (-s) = ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • zremI t =
      Set.indicator (Ioi 1) (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [zremI, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [zremI, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem zremI_bound (t : ℝ) : ‖zremI t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [zremI, Set.indicator_of_mem ht]
    exact zrem_bound (le_of_lt (lt_trans one_pos ht))
  · rw [zremI, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

theorem mellin_zremI_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin zremI (-z)) s := by
  have hmeas : Measurable zremI := zrem_measurable.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn zremI (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun t => zremI_bound t)
  have h1 : zremI =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact zremI_bound t
  have h2 : zremI =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zremI, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem zeta_eq_on {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z)) with hF
  have hLd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (mellin_zremI_differentiableAt hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hF]
    simp only
    rw [zeta_eq_integral hz, integral_split hz, mellin_zremI]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  have := heq ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [mellin_zremI]


noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem xi_differentiable : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_one : xi 1 = 1 := by
  simp [xi]

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [xi, completedRiemannZeta_eq]
  field_simp
  ring

theorem re_pos_ne_zero {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl
  simp at hs

theorem xi_eq_zeta {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have h0 := re_pos_ne_zero hs
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp

theorem xi_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    xi s ≠ 0 := by
  rw [xi_eq_zeta hs h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (re_pos_ne_zero hs) (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos hs)) hz

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) : xi s ≠ 0 :=
  xi_ne_zero_of_re_pos (by linarith) h1 (riemannZeta_ne_zero_of_one_le_re hs)

theorem xi_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) (h0 : s ≠ 0) : xi s ≠ 0 := by
  rw [← xi_one_sub]
  refine xi_ne_zero_of_one_le_re (by simp; linarith) ?_
  intro h
  apply h0
  linear_combination -h

theorem Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have harg : (π : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e1 : -(conj s) / 2 = conj (-s / 2) := by rw [map_div₀, map_neg, h2]
  have e2 : conj s / 2 = conj (s / 2) := by rw [map_div₀, h2]
  rw [Gammaℝ_def, Gammaℝ_def, e1, e2, cpow_conj _ _ harg, conj_ofReal, Gamma_conj, map_mul]

theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have hA : AnalyticOnNhd ℂ xi univ := fun z _ => xi_differentiable.analyticAt z
  have hB : AnalyticOnNhd ℂ (fun z => conj (xi (conj z))) univ := by
    intro z _
    have hd : Differentiable ℂ (fun z => conj (xi (conj z))) := by
      intro w
      have := (xi_differentiable (conj w)).conj_conj
      rw [conj_conj] at this
      exact this
    exact hd.analyticAt z
  have hev : xi =ᶠ[𝓝 2] (fun z => conj (xi (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz' : (1 : ℝ) < z.re := hz
    have hc : 1 < (conj z).re := by simpa using hz'
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
    have hc1 : conj z ≠ 1 := by
      intro h
      apply hz1
      rw [← conj_conj z, h, map_one]
    rw [xi_eq_zeta (by linarith) hz1, xi_eq_zeta (by linarith) hc1, riemannZeta_conj,
      Gammaℝ_conj]
    simp only [map_mul, map_sub, map_one, conj_conj]
  have := hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (mem_univ _) hev
    (mem_univ s)
  rw [this]
  simp

theorem xi_order_ne_top (z : ℂ) : analyticOrderAt xi z ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ xi univ := fun z _ => xi_differentiable.analyticAt z
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1)
    (mem_univ z) ?_
  rw [(hA 1 trivial).analyticOrderAt_eq_zero.2 (by rw [xi_one]; exact one_ne_zero)]
  exact ENat.zero_ne_top

theorem deriv_conj_symm {f : ℂ → ℂ} (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  have hf : (conj ∘ f ∘ conj) = f := by
    funext w
    simp [Function.comp, h]
  by_cases hd : DifferentiableAt ℂ f z
  · have := hd.hasDerivAt.conj_conj
    rw [hf] at this
    exact this.deriv
  · have hd' : ¬ DifferentiableAt ℂ f (conj z) := by
      intro h'
      apply hd
      have := h'.conj_conj
      rw [hf, conj_conj] at this
      exact this
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', map_zero]

theorem logDeriv_conj_symm {f : ℂ → ℂ} (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    logDeriv f (conj z) = conj (logDeriv f z) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_conj_symm h, h, map_div₀]

theorem logDeriv_one_sub_symm {f : ℂ → ℂ} (h : ∀ z, f (1 - z) = f z) (z : ℂ) :
    logDeriv f (1 - z) = -logDeriv f z := by
  have hd := deriv_comp_const_sub f 1 z
  simp only [h] at hd
  rw [logDeriv_apply, logDeriv_apply, h]
  have hd' : deriv f (1 - z) = -deriv f z := by linear_combination hd
  rw [hd', neg_div]

theorem zeta_eq_on_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta σ = σ * (1 / (σ - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1))) := by
  have hσ1 : (σ : ℂ) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hσne : (σ : ℂ) ≠ 1 := fun h => hσ1 (by rw [h, sub_self])
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z)) with hF
  have hFc : ContinuousAt F σ := by
    refine (differentiableAt_id.mul (DifferentiableAt.add ?_
      (mellin_zremI_differentiableAt (by simpa using h0)))).continuousAt
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const 1) hσ1
  have hζ : ContinuousAt riemannZeta σ := (differentiableAt_riemannZeta hσne).continuousAt
  have hseq : Tendsto (fun n : ℕ => (σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
      (𝓝 (σ : ℂ)) := by
    have h2 := (((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
      I).const_add (σ : ℂ)
    simpa using h2
  have heq : ∀ n : ℕ, riemannZeta ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) =
      F ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) := by
    intro n
    have hre : 0 < ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).re := by simpa using h0
    have him : 0 < ((σ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I).im := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      positivity
    rw [zeta_eq_on hre him, hF]
    simp only
    rw [mellin_zremI]
  have hlim := tendsto_nhds_unique (hζ.tendsto.comp hseq)
    ((hFc.tendsto.comp hseq).congr fun n => (heq n).symm)
  rw [hlim, hF]
  simp only
  rw [mellin_zremI]

theorem zeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
  have hint := zrem_integrableOn (s := (σ : ℂ)) (by simpa using h0) one_pos
  set J := ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-((σ : ℂ) + 1)) with hJ
  have hJre : J.re ≤ 0 := by
    have e := integral_re hint
    simp only [RCLike.re_to_complex] at e
    rw [hJ, ← e]
    refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have hc : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]
      push_cast
      ring_nf
    rw [hc, zrem, ← ofReal_mul, ofReal_re]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
  have hre : (riemannZeta σ).re = σ * (1 / (σ - 1) + J.re) := by
    rw [zeta_eq_on_real h0 h1, ← hJ, re_ofReal_mul, add_re]
    congr 2
    rw [show (1 : ℂ) / ((σ : ℂ) - 1) = ((1 / (σ - 1) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have hneg : 1 / (σ - 1) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  intro h
  rw [h, zero_re] at hre
  nlinarith

theorem xi_real_ne_zero_aux {x : ℝ} (hx1 : 1 / 2 ≤ x) : xi x ≠ 0 := by
  have hre : 0 < (x : ℂ).re := by simp; linarith
  rcases lt_trichotomy x 1 with h | h | h
  · refine xi_ne_zero_of_re_pos hre ?_ (zeta_ne_zero_of_real (by linarith) h)
    intro h'
    have := congrArg Complex.re h'
    simp at this
    linarith
  · rw [h, ofReal_one, xi_one]
    exact one_ne_zero
  · refine xi_ne_zero_of_one_le_re (by simp; linarith) ?_
    intro h'
    have := congrArg Complex.re h'
    simp at this
    linarith

theorem xi_real_ne_zero (x : ℝ) : xi x ≠ 0 := by
  by_cases hx : 1 / 2 ≤ x
  · exact xi_real_ne_zero_aux hx
  · have := xi_real_ne_zero_aux (x := 1 - x) (by linarith)
    rwa [ofReal_sub, ofReal_one, xi_one_sub] at this

theorem Gammaℝ_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    refine (differentiableAt_Gamma (s / 2) ?_).comp s (differentiableAt_id.div_const 2)
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Gamma (z / 2) := by
    funext z
    rw [Gammaℝ_def]
  rw [this]
  exact h1.mul h2

theorem xi_eventually_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi =ᶠ[𝓝 s] (fun z => z * (z - 1) * Gammaℝ z * riemannZeta z) := by
  have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {1}ᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  filter_upwards [hopen.mem_nhds ⟨hs, h1⟩] with z hz
  exact xi_eq_zeta hz.1 hz.2

theorem order_xi_eq {ρ : ℂ} (hs : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderNatAt xi ρ = analyticOrderNatAt riemannZeta ρ := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hh : AnalyticAt ℂ (fun z => z * (z - 1) * Gammaℝ z) ρ := by
    have hd : DifferentiableOn ℂ (fun z => z * (z - 1) * Gammaℝ z) {z : ℂ | 0 < z.re} := by
      intro z hz
      exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (Gammaℝ_differentiableAt hz)).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hs)
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ h1
  have hh0 : analyticOrderAt (fun z => z * (z - 1) * Gammaℝ z) ρ = 0 :=
    hh.analyticOrderAt_eq_zero.2 (mul_ne_zero (mul_ne_zero (re_pos_ne_zero hs)
      (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos hs))
  have hev := xi_eventually_eq hs h1
  have e : analyticOrderAt xi ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hev]
    have := analyticOrderAt_mul hh hζ
    simp only [Pi.mul_def] at this
    rw [this, hh0, zero_add]
  unfold analyticOrderNatAt
  rw [e]

theorem xi_ne_zero_bset {T : ℝ} (hT : 0 < T) (hzT : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    ∀ z ∈ bset (-1) 2 0 T, xi z ≠ 0 := by
  rintro z (⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩)
  · have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h3])
    rw [this]
    exact xi_real_ne_zero _
  · have hz1 : z ≠ 1 := by
      intro h
      rw [h, one_im] at h3
      linarith
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_im] at h3
      linarith
    by_cases hre : 0 < z.re
    · exact xi_ne_zero_of_re_pos hre hz1 (fun h => hzT z h h3)
    · exact xi_ne_zero_of_re_nonpos (not_lt.mp hre) hz0
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_re] at h3
      norm_num at h3
    exact xi_ne_zero_of_re_nonpos (by rw [h3]; norm_num) hz0
  · have hz1 : z ≠ 1 := by
      intro h
      rw [h, one_re] at h3
      norm_num at h3
    exact xi_ne_zero_of_one_le_re (by rw [h3]; norm_num) hz1

theorem zero_set_eq {T : ℝ} :
    {u : ℂ | u ∈ rect (-1) 2 0 T ∧ xi u = 0} =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  ext u
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hx⟩
    have him : u.im ≠ 0 := by
      intro h0
      apply xi_real_ne_zero u.re
      have : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [h0])
      rw [← this]
      exact hx
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_im] at him
      exact him rfl
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, one_im] at him
      exact him rfl
    have hre : 0 < u.re := by
      by_contra hc
      exact xi_ne_zero_of_re_nonpos (not_lt.mp hc) hu0 hx
    refine ⟨?_, lt_of_le_of_ne h3 (Ne.symm him), h4⟩
    by_contra hz
    exact xi_ne_zero_of_re_pos hre hu1 hz hx
  · rintro ⟨hz, h0, hT'⟩
    have hre0 := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz h0.ne'
    have hre1 : u.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, one_im] at h0
      exact lt_irrefl _ h0
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨h0.le, hT'⟩⟩, ?_⟩
    rw [xi_eq_zeta hre0 hu1, hz, mul_zero]

theorem count_eq (T : ℝ) :
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ) : ℝ) : ℂ) =
      ∑ᶠ u ∈ {u : ℂ | u ∈ rect (-1) 2 0 T ∧ xi u = 0}, (analyticOrderNatAt xi u : ℂ) := by
  rw [OMA.R_arxiv_2509_07792_R1.ofReal_finsum_mem, zero_set_eq]
  refine finsum_mem_congr rfl fun ρ hρ => ?_
  obtain ⟨hz, h0, _⟩ := hρ
  have hre0 := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz h0.ne'
  have hu1 : ρ ≠ 1 := by
    intro h
    rw [h, one_im] at h0
    exact lt_irrefl _ h0
  rw [order_xi_eq hre0 hu1]
  push_cast
  rfl

theorem continuous_deriv_xi : Continuous (deriv xi) :=
  continuous_iff_continuousAt.2 fun z => (xi_differentiable.analyticAt z).deriv.continuousAt

theorem L_contAt {z : ℂ} (hz : xi z ≠ 0) : ContinuousAt (logDeriv xi) z :=
  continuous_deriv_xi.continuousAt.div (xi_differentiable z).continuousAt hz

theorem ii_of_cont {F : ℂ → ℂ} {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, ContinuousAt F (γ t)) :
    IntervalIntegrable (fun t => F (γ t)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  exact ((hF t ht).comp hγ.continuousAt).continuousWithinAt

theorem ii_im {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have := ContinuousLinearMap.intervalIntegral_comp_comm imCLM hf
  simpa using this.symm

theorem ii_re {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  have := ContinuousLinearMap.intervalIntegral_comp_comm reCLM hf
  simpa using this.symm

theorem L_real (x : ℝ) : (logDeriv xi (x : ℂ)).im = 0 := by
  have h := logDeriv_conj_symm xi_conj (x : ℂ)
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem L_left (y : ℝ) :
    (logDeriv xi (((-1 : ℝ) : ℂ) + y * I)).re = -(logDeriv xi (((2 : ℝ) : ℂ) + y * I)).re := by
  have e : ((-1 : ℝ) : ℂ) + y * I = 1 - conj (((2 : ℝ) : ℂ) + y * I) := by
    apply Complex.ext <;> norm_num
  rw [e, logDeriv_one_sub_symm xi_one_sub, logDeriv_conj_symm xi_conj, neg_re, conj_re]

theorem L_top (T x : ℝ) :
    (logDeriv xi ((x : ℂ) + T * I)).im = (logDeriv xi (((1 - x : ℝ) : ℂ) + T * I)).im := by
  have e : (x : ℂ) + T * I = 1 - conj (((1 - x : ℝ) : ℂ) + T * I) := by
    apply Complex.ext <;> simp
  rw [e, logDeriv_one_sub_symm xi_one_sub, logDeriv_conj_symm xi_conj, neg_im, conj_im, neg_neg]

theorem main_identity {T : ℝ} (hT : 0 < T) (hzT : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    π * (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      (∫ y in (0 : ℝ)..T, (logDeriv xi (((2 : ℝ) : ℂ) + y * I)).re) -
        ∫ x in (1 / 2 : ℝ)..2, (logDeriv xi ((x : ℂ) + T * I)).im := by
  set N := ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℝ) with hN
  have hne := xi_ne_zero_bset hT hzT
  have hB := arg_principle xi_differentiable xi_order_ne_top (a := -1) (b := 2) (c := 0) (d := T)
    (by norm_num) hT hne
  rw [← count_eq T, ← hN] at hB
  have hcont : ContinuousOn (logDeriv xi) (bset (-1) 2 0 T) := fun z hz =>
    (L_contAt (hne z hz)).continuousWithinAt
  have hBI := BI_of_continuousOn (a := -1) (b := 2) (c := 0) (d := T) (by norm_num) hT.le hcont
  have him := congrArg Complex.im hB
  unfold bdry at him
  rw [sub_im, add_im, sub_im, I_mul_im, I_mul_im, ii_im hBI.h1, ii_im hBI.h2, ii_re hBI.h3,
    ii_re hBI.h4] at him
  have e1 : ∀ x : ℝ, (logDeriv xi ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    intro x
    rw [ofReal_zero, zero_mul, add_zero]
    exact L_real x
  simp only [e1, L_left, intervalIntegral.integral_zero, intervalIntegral.integral_neg] at him
  have htopc : ContinuousOn (fun x : ℝ => (logDeriv xi ((x : ℂ) + T * I)).im) (Icc (-1) 2) := by
    intro x hx
    have hz : xi ((x : ℂ) + T * I) ≠ 0 := hne _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
    have hγ : ContinuousAt (fun x : ℝ => (x : ℂ) + T * I) x := by fun_prop
    exact (Complex.continuous_im.continuousAt.comp
      ((L_contAt hz).comp_of_eq hγ rfl)).continuousWithinAt
  have hi1 : IntervalIntegrable (fun x : ℝ => (logDeriv xi ((x : ℂ) + T * I)).im) volume (-1)
      (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact htopc.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (fun x : ℝ => (logDeriv xi ((x : ℂ) + T * I)).im) volume (1 / 2)
      2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact htopc.mono (Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at him
  have hrefl : ∫ x in (-1 : ℝ)..(1 / 2), (logDeriv xi ((x : ℂ) + T * I)).im =
      ∫ x in (1 / 2 : ℝ)..2, (logDeriv xi ((x : ℂ) + T * I)).im := by
    have hc : ∫ x in (-1 : ℝ)..(1 / 2), (logDeriv xi ((x : ℂ) + T * I)).im =
        ∫ x in (-1 : ℝ)..(1 / 2), (fun u : ℝ => (logDeriv xi ((u : ℂ) + T * I)).im) (1 - x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      exact L_top T x
    rw [hc, intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (logDeriv xi ((u : ℂ) + T * I)).im) 1]
    norm_num
  rw [hrefl] at him
  have hr : (2 * (π : ℂ) * I * (N : ℂ)).im = 2 * π * N := by simp
  rw [hr] at him
  linarith

noncomputable def GG (s : ℂ) : ℂ := -((Real.log π : ℝ) : ℂ) / 2 + digamma (s / 2) / 2

noncomputable def AA (s : ℂ) : ℂ := (s - 0)⁻¹ + (s - 1)⁻¹

theorem half_re_pos {s : ℂ} (hs : 0 < s.re) : 0 < (s / 2).re := by
  rw [div_ofNat_re]
  linarith

theorem Gamma_diffAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gamma w := by
  refine differentiableAt_Gamma w fun m hm => ?_
  have := congrArg Complex.re hm
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem digamma_diffAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ digamma w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Gamma_diffAt hz).differentiableWithinAt
  have hdd : DifferentiableAt ℂ (deriv Gamma) w :=
    (hd.deriv hopen).differentiableAt (hopen.mem_nhds hw)
  rw [digamma_def]
  show DifferentiableAt ℂ (fun z => deriv Gamma z / Gamma z) w
  exact hdd.div (Gamma_diffAt hw) (Gamma_ne_zero_of_re_pos hw)

theorem GG_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ GG s := by
  have h : DifferentiableAt ℂ (fun z : ℂ => digamma (z / 2)) s :=
    (digamma_diffAt (half_re_pos hs)).comp s (differentiableAt_id.div_const 2)
  show DifferentiableAt ℂ (fun z : ℂ => -((Real.log π : ℝ) : ℂ) / 2 + digamma (z / 2) / 2) s
  exact (differentiableAt_const _).add (h.div_const 2)

theorem digamma_conj (w : ℂ) : digamma (conj w) = conj (digamma w) := by
  rw [digamma_def]
  exact logDeriv_conj_symm Gamma_conj w

theorem GG_conj (s : ℂ) : GG (conj s) = conj (GG s) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e : conj s / 2 = conj (s / 2) := by rw [map_div₀, h2]
  rw [GG, GG, e, digamma_conj, map_add, map_div₀, map_div₀, map_neg, conj_ofReal, h2]

theorem GG_real (x : ℝ) : (GG (x : ℂ)).im = 0 := by
  have h := GG_conj (x : ℂ)
  rw [conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) : logDeriv Gammaℝ s = GG s := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfun : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Gamma (z / 2) := funext Gammaℝ_def
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [Gammaℝ_def] at hG
  have hc : (π : ℂ) ^ (-s / 2) ≠ 0 := left_ne_zero_of_mul hG
  have hg : Gamma (s / 2) ≠ 0 := right_ne_zero_of_mul hG
  have h1 : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2))
      ((π : ℂ) ^ (-s / 2) * log π * (-1 / 2)) s :=
    ((hasDerivAt_id' s).neg.div_const 2).const_cpow (c := (π : ℂ)) (Or.inl hpi)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    (Gamma_diffAt (half_re_pos hs)).comp s (differentiableAt_id.div_const 2)
  rw [hfun, logDeriv_mul s hc hg h1.differentiableAt h2]
  have e1 : logDeriv (fun z : ℂ => (π : ℂ) ^ (-z / 2)) s = -((Real.log π : ℝ) : ℂ) / 2 := by
    rw [logDeriv_apply, h1.deriv, ofReal_log Real.pi_pos.le]
    field_simp
  have e2 : logDeriv (fun z : ℂ => Gamma (z / 2)) s = digamma (s / 2) / 2 := by
    have hc2 := logDeriv_comp (f := Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (Gamma_diffAt (half_re_pos hs)) (differentiableAt_id.div_const 2)
    have hd : deriv (fun z : ℂ => z / 2) s = 1 / 2 := by
      rw [deriv_div_const, deriv_id'']
    rw [show (fun z : ℂ => Gamma (z / 2)) = Gamma ∘ fun z : ℂ => z / 2 from rfl, hc2, hd,
      digamma_def]
    ring
  rw [e1, e2, GG]

theorem logDeriv_xi_decomp {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv xi s = AA s + GG s + logDeriv riemannZeta s := by
  have h0 := re_pos_ne_zero hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  have hdG := Gammaℝ_differentiableAt hs
  have hdζ := differentiableAt_riemannZeta h1
  rw [(logDeriv_congr_nhds (xi_eventually_eq hs h1)).eq_of_nhds]
  rw [logDeriv_mul (f := fun z => z * (z - 1) * Gammaℝ z) (g := riemannZeta) s
    (mul_ne_zero (mul_ne_zero h0 hs1) hG) hz (by fun_prop) hdζ]
  rw [logDeriv_mul (f := fun z => z * (z - 1)) (g := Gammaℝ) s (mul_ne_zero h0 hs1) hG
    (by fun_prop) hdG]
  rw [logDeriv_mul (f := fun z => z) (g := fun z => z - 1) s h0 hs1 (by fun_prop) (by fun_prop)]
  rw [logDeriv_id', logDeriv_sub_const, logDeriv_Gammaℝ hs, AA, sub_zero]
  ring

theorem Z_contAt {s : ℂ} (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have hd : ContinuousAt (deriv riemannZeta) s :=
    (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds h1)
  exact hd.div (differentiableAt_riemannZeta h1).continuousAt hz

theorem AA_contAt {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : ContinuousAt AA s := by
  show ContinuousAt (fun z : ℂ => (z - 0)⁻¹ + (z - 1)⁻¹) s
  exact ((continuousAt_id.sub continuousAt_const).inv₀ (by simpa using h0)).add
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr h1))

theorem arg_half_sum {T : ℝ} (hT : 0 < T) :
    (((1 / 2 : ℝ) : ℂ) + T * I - 0).arg + (((1 / 2 : ℝ) : ℂ) + T * I - 1).arg = π := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + T * I with hzdef
  have hz : z.im = T := by simp [z]
  have e : z - 1 = -(conj z) := by
    apply Complex.ext <;> norm_num [z]
  have hci : (conj z).im < 0 := by
    rw [conj_im, hz]
    linarith
  rw [sub_zero, e, arg_neg_eq_arg_add_pi_of_im_neg hci, arg_conj]
  have : z.arg ≠ π := by
    intro h
    rw [arg_eq_pi_iff, hz] at h
    linarith [h.2]
  rw [if_neg this]
  ring

theorem A_right (T : ℝ) :
    (∫ y in (0 : ℝ)..T, AA (((2 : ℝ) : ℂ) + y * I)).re =
      (((2 : ℝ) : ℂ) + T * I - 0).arg + (((2 : ℝ) : ℂ) + T * I - 1).arg := by
  have i1 : IntervalIntegrable (fun y : ℝ => (((2 : ℝ) : ℂ) + y * I - 0)⁻¹) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.re h
    simp at this
  have i2 : IntervalIntegrable (fun y : ℝ => (((2 : ℝ) : ℂ) + y * I - 1)⁻¹) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.re h
    simp at this
    norm_num at this
  have h1 := ver_int_pos (ρ := 0) (e := 2) (by simp) 0 T
  have h2 := ver_int_pos (ρ := 1) (e := 2) (by norm_num) 0 T
  rw [intervalIntegral.integral_const_mul] at h1 h2
  have hre : ∀ w : ℂ, w.re = (I * w).im := fun w => by simp
  simp only [AA]
  rw [intervalIntegral.integral_add i1 i2, hre, mul_add, h1, h2]
  have e0 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 0 = ((2 : ℝ) : ℂ) := by simp
  have e1 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 1 = ((1 : ℝ) : ℂ) := by push_cast; ring
  rw [e0, e1, add_im, sub_im, sub_im, log_im, log_im, log_im, log_im,
    arg_ofReal_of_nonneg (by norm_num), arg_ofReal_of_nonneg (by norm_num)]
  ring

theorem A_top {T : ℝ} (hT : 0 < T) :
    (∫ x in (1 / 2 : ℝ)..2, AA ((x : ℂ) + T * I)).im =
      ((((2 : ℝ) : ℂ) + T * I - 0).arg - (((1 / 2 : ℝ) : ℂ) + T * I - 0).arg) +
        ((((2 : ℝ) : ℂ) + T * I - 1).arg - (((1 / 2 : ℝ) : ℂ) + T * I - 1).arg) := by
  have i1 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + T * I - 0)⁻¹) volume (1 / 2) 2 := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  have i2 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + T * I - 1)⁻¹) volume (1 / 2) 2 := by
    apply Continuous.intervalIntegrable
    refine Continuous.inv₀ (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  simp only [AA]
  rw [intervalIntegral.integral_add i1 i2,
    hor_int (ρ := 0) (e := T) (by simp; linarith) (1 / 2) 2,
    hor_int (ρ := 1) (e := T) (by simp; linarith) (1 / 2) 2]
  simp only [add_im, sub_im, log_im]

theorem A_part {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, AA (((2 : ℝ) : ℂ) + y * I)).re -
      (∫ x in (1 / 2 : ℝ)..2, AA ((x : ℂ) + T * I)).im = π := by
  rw [A_right, A_top hT]
  linarith [arg_half_sum hT]

theorem G_part {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, GG (((2 : ℝ) : ℂ) + y * I)).re -
      (∫ x in (1 / 2 : ℝ)..2, GG ((x : ℂ) + T * I)).im =
      (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
        T / 2 * Real.log Real.pi := by
  have hpos : ∀ z ∈ rect (1 / 2) 2 0 T, 0 < z.re := fun z hz => by
    have := hz.1.1
    linarith
  have hcont : ContinuousOn GG (bset (1 / 2) 2 0 T) := fun z hz =>
    (GG_diffAt (hpos z (bset_subset_rect _ _ _ _ (by norm_num) hT.le hz))).continuousAt.continuousWithinAt
  have hBI := BI_of_continuousOn (by norm_num) hT.le hcont
  have hC := bdry_cauchy (F := GG) (a := 1 / 2) (b := 2) (c := 0) (d := T) (by norm_num) hT.le
    (fun z hz => (GG_diffAt (hpos z hz)).differentiableWithinAt)
  have him := congrArg Complex.im hC
  unfold bdry at him
  rw [sub_im, add_im, sub_im, I_mul_im, I_mul_im, ii_im hBI.h1, ii_im hBI.h2, ii_re hBI.h3,
    ii_re hBI.h4, zero_im] at him
  have e1 : ∀ x : ℝ, (GG ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    intro x
    rw [ofReal_zero, zero_mul, add_zero]
    exact GG_real x
  simp only [e1, intervalIntegral.integral_zero] at him
  have e4 : ∀ y : ℝ, (GG (((1 / 2 : ℝ) : ℂ) + y * I)).re =
      -Real.log π / 2 + (digamma (1 / 4 + y / 2 * I)).re / 2 := by
    intro y
    have ha : (((1 / 2 : ℝ) : ℂ) + y * I) / 2 = 1 / 4 + y / 2 * I := by push_cast; ring
    rw [GG, ha, add_re, div_ofNat_re, div_ofNat_re, neg_re, ofReal_re]
  simp only [e4] at him
  have hdi : IntervalIntegrable (fun y : ℝ => (digamma (1 / 4 + y / 2 * I)).re / 2) volume 0 T := by
    apply Continuous.intervalIntegrable
    refine (Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun y => ?_)).div_const 2
    have hγ : ContinuousAt (fun y : ℝ => (1 / 4 : ℂ) + y / 2 * I) y := by fun_prop
    exact (digamma_diffAt (by norm_num)).continuousAt.comp_of_eq hγ rfl
  rw [intervalIntegral.integral_add intervalIntegrable_const hdi, intervalIntegral.integral_const,
    intervalIntegral.integral_div, smul_eq_mul] at him
  simp only [ofReal_ofNat] at *
  have hT2 : (T - 0) * (-Real.log π / 2) = -(T / 2 * Real.log π) := by ring
  rw [hT2] at him
  have hfin : (∫ x in (1 / 2 : ℝ)..2, (GG ((x : ℂ) + T * I)).im) =
      (∫ x in (1 / 2 : ℝ)..2, GG ((x : ℂ) + T * I)).im := (ii_im hBI.h2).symm
  have hfin2 : (∫ y in (0 : ℝ)..T, (GG (2 + y * I)).re) =
      (∫ y in (0 : ℝ)..T, GG (2 + y * I)).re := by
    have := (ii_re hBI.h3).symm
    simpa using this
  linarith

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H1_R1.H1 := by
  intro T hT hzT
  have hmain := main_identity hT hzT
  have hR2 : ∀ y : ℝ, 0 < (((2 : ℝ) : ℂ) + y * I).re ∧ (((2 : ℝ) : ℂ) + y * I) ≠ 1 ∧
      (((2 : ℝ) : ℂ) + y * I) ≠ 0 ∧ riemannZeta (((2 : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro y
    have hre : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
    refine ⟨by rw [hre]; norm_num, ?_, ?_,
      riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; norm_num)⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre, one_re] at this
      norm_num at this
    · intro h
      have := congrArg Complex.re h
      rw [hre, zero_re] at this
      norm_num at this
  have hTp : ∀ x ∈ Icc (1 / 2 : ℝ) 2, 0 < ((x : ℂ) + T * I).re ∧ ((x : ℂ) + T * I) ≠ 1 ∧
      ((x : ℂ) + T * I) ≠ 0 ∧ riemannZeta ((x : ℂ) + T * I) ≠ 0 := by
    intro x hx
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have him : ((x : ℂ) + T * I).im = T := by simp
    refine ⟨by rw [hre]; linarith [hx.1], ?_, ?_, fun h => hzT _ h him⟩
    · intro h
      have := congrArg Complex.im h
      rw [him, one_im] at this
      linarith
    · intro h
      have := congrArg Complex.im h
      rw [him, zero_im] at this
      linarith
  have cR : Continuous fun y : ℝ => ((2 : ℝ) : ℂ) + y * I := by fun_prop
  have cT : Continuous fun x : ℝ => (x : ℂ) + T * I := by fun_prop
  have h12 : (1 / 2 : ℝ) ≤ 2 := by norm_num
  have iLR : IntervalIntegrable (fun y : ℝ => logDeriv xi (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ =>
      L_contAt (xi_ne_zero_of_re_pos (hR2 y).1 (hR2 y).2.1 (hR2 y).2.2.2)
  have iAR : IntervalIntegrable (fun y : ℝ => AA (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ => AA_contAt (hR2 y).2.2.1 (hR2 y).2.1
  have iGR : IntervalIntegrable (fun y : ℝ => GG (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ => (GG_diffAt (hR2 y).1).continuousAt
  have iZR : IntervalIntegrable
      (fun y : ℝ => logDeriv riemannZeta (((2 : ℝ) : ℂ) + y * I)) volume 0 T :=
    ii_of_cont cR hT.le fun y _ => Z_contAt (hR2 y).2.1 (hR2 y).2.2.2
  have iLT : IntervalIntegrable (fun x : ℝ => logDeriv xi ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx =>
      L_contAt (xi_ne_zero_of_re_pos (hTp x hx).1 (hTp x hx).2.1 (hTp x hx).2.2.2)
  have iAT : IntervalIntegrable (fun x : ℝ => AA ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx => AA_contAt (hTp x hx).2.2.1 (hTp x hx).2.1
  have iGT : IntervalIntegrable (fun x : ℝ => GG ((x : ℂ) + T * I)) volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx => (GG_diffAt (hTp x hx).1).continuousAt
  have iZT : IntervalIntegrable (fun x : ℝ => logDeriv riemannZeta ((x : ℂ) + T * I))
      volume (1 / 2) 2 :=
    ii_of_cont cT h12 fun x hx => Z_contAt (hTp x hx).2.1 (hTp x hx).2.2.2
  have hRdec : ∫ y in (0 : ℝ)..T, logDeriv xi (((2 : ℝ) : ℂ) + y * I) =
      (∫ y in (0 : ℝ)..T, AA (((2 : ℝ) : ℂ) + y * I)) +
        (∫ y in (0 : ℝ)..T, GG (((2 : ℝ) : ℂ) + y * I)) +
          ∫ y in (0 : ℝ)..T, logDeriv riemannZeta (((2 : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_add iAR iGR,
      ← intervalIntegral.integral_add (iAR.add iGR) iZR]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact logDeriv_xi_decomp (hR2 y).1 (hR2 y).2.1 (hR2 y).2.2.2
  have hTdec : ∫ x in (1 / 2 : ℝ)..2, logDeriv xi ((x : ℂ) + T * I) =
      (∫ x in (1 / 2 : ℝ)..2, AA ((x : ℂ) + T * I)) +
        (∫ x in (1 / 2 : ℝ)..2, GG ((x : ℂ) + T * I)) +
          ∫ x in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((x : ℂ) + T * I) := by
    rw [← intervalIntegral.integral_add iAT iGT,
      ← intervalIntegral.integral_add (iAT.add iGT) iZT]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h12] at hx
    exact logDeriv_xi_decomp (hTp x hx).1 (hTp x hx).2.1 (hTp x hx).2.2.2
  rw [← ii_re iLR, ← ii_im iLT, hRdec, hTdec, add_re, add_re, add_im, add_im, ii_re iZR,
    ii_im iZT] at hmain
  have hA := A_part hT
  have hG := G_part hT
  simp only [ofReal_ofNat] at hmain hA hG
  have hpi0 : π ≠ 0 := Real.pi_ne_zero
  set N := ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℝ) with hN
  set X := (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
    T / 2 * Real.log Real.pi with hX
  set V := ∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (2 + t * I)).re with hV
  set W := ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im with hW
  have key : π * N = X + π + (V - W) := by linarith
  have e : X / π + 1 + (V - W) / π = (X + π + (V - W)) / π := by
    rw [add_div, add_div, div_self hpi0]
  rw [e, eq_div_iff hpi0]
  linear_combination key

end OMA.P_arxiv_2509_07792_R1_H1_R1_H1

theorem stepH1 : OMA.R_arxiv_2509_07792_R1_H1_R1.H1 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H1.solution_core



namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H2

open Complex Filter Topology Asymptotics

noncomputable def term (w : ℂ) : ℂ := Complex.log (w + 1) - Complex.log w - 1 / w

noncomputable def R (s : ℂ) : ℂ := ∑' j : ℕ, term (s + j)

noncomputable def D (s : ℂ) : ℂ := Complex.digamma s - Complex.log s - R s

theorem re_add_nat {s : ℂ} (j : ℕ) : (s + j).re = s.re + j := by simp

theorem re_pos_add_nat {s : ℂ} (hs : 0 < s.re) (j : ℕ) : 0 < (s + j).re := by
  rw [re_add_nat]
  positivity

theorem ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := by
  intro h
  have := congrArg Complex.re h
  simp only [neg_re, natCast_re] at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem log_add_one_sub_log {w : ℂ} (hw : 0 < w.re) :
    Complex.log (w + 1) - Complex.log w = Complex.log (1 + 1 / w) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : 0 < (w + 1).re := by simp; linarith
  have hw10 : w + 1 ≠ 0 := fun h => by simp [h] at hw1
  have h1 : |arg (w + 1)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1)
  have h2 : |arg w| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have key : Complex.exp (Complex.log (w + 1) - Complex.log w) = 1 + 1 / w := by
    rw [Complex.exp_sub, Complex.exp_log hw10, Complex.exp_log hw0]
    field_simp
  rw [← key, Complex.log_exp]
  · rw [sub_im, log_im, log_im]
    have := abs_lt.mp h1
    have := abs_lt.mp h2
    linarith
  · rw [sub_im, log_im, log_im]
    have := abs_lt.mp h1
    have := abs_lt.mp h2
    linarith

theorem norm_term_le {w : ℂ} (hw : 0 < w.re) (h2 : 2 ≤ ‖w‖) : ‖term w‖ ≤ 1 / ‖w‖ ^ 2 := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hz : ‖1 / w‖ = 1 / ‖w‖ := by rw [norm_div, norm_one]
  have hz2 : ‖1 / w‖ ≤ 1 / 2 := by
    rw [hz]
    rw [div_le_div_iff₀ hw0 (by norm_num)]
    linarith
  have hlt : ‖1 / w‖ < 1 := by linarith
  have hb := Complex.norm_log_one_add_sub_self_le hlt
  have hinv : (1 - ‖1 / w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have ht : term w = Complex.log (1 + 1 / w) - 1 / w := by
    unfold term
    rw [log_add_one_sub_log hw]
  rw [ht]
  calc ‖Complex.log (1 + 1 / w) - 1 / w‖ ≤ ‖1 / w‖ ^ 2 * (1 - ‖1 / w‖)⁻¹ / 2 := hb
    _ ≤ ‖1 / w‖ ^ 2 * 2 / 2 := by gcongr
    _ = 1 / ‖w‖ ^ 2 := by rw [hz]; ring

theorem differentiableAt_term {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ term w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : 0 < (w + 1).re := by simp; linarith
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z + 1)) w :=
    (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hw1))).comp w
      (differentiableAt_id.add_const 1)
  have h2 : DifferentiableAt ℂ Complex.log w :=
    differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hw))
  have h3 : DifferentiableAt ℂ (fun z : ℂ => 1 / z) w :=
    (differentiableAt_const _).div differentiableAt_id hw0
  exact (h1.sub h2).sub h3

theorem norm_add_nat_sq {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ‖s‖ ^ 2 + (j : ℝ) ^ 2 ≤ ‖s + j‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem nat_le_norm_add {s : ℂ} (hs : 0 < s.re) (j : ℕ) : (j : ℝ) ≤ ‖s + j‖ := by
  have h := re_le_norm (s + j)
  rw [re_add_nat] at h
  linarith

theorem summable_term {s : ℂ} (hs : 0 < s.re) : Summable fun j : ℕ => term (s + j) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => 1 / (j : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hn := nat_le_norm_add hs j
  have hb := norm_term_le (re_pos_add_nat hs j) (hj2.trans hn)
  refine hb.trans ?_
  gcongr

theorem R_eq {s : ℂ} (hs : 0 < s.re) : R s = term s + R (s + 1) := by
  unfold R
  rw [(summable_term hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  refine tsum_congr fun j => ?_
  ring_nf

theorem summable_inv_sq_add_two : Summable fun j : ℕ => 1 / ((j : ℝ) + 2) ^ 2 := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow (p := 2) |>.mpr (by norm_num))
  refine h.congr fun j => ?_
  push_cast
  ring

theorem differentiableOn_R : DifferentiableOn ℂ R {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have htail : DifferentiableOn ℂ (fun s => ∑' j : ℕ, term (s + ((j + 2 : ℕ) : ℂ)))
      {s : ℂ | 0 < s.re} := by
    refine differentiableOn_tsum_of_summable_norm summable_inv_sq_add_two ?_ hU ?_
    · intro j s hs
      exact (differentiableAt_term (re_pos_add_nat hs (j + 2))).comp s
        (differentiableAt_id.add_const _) |>.differentiableWithinAt
    · intro j s hs
      have hs' : 0 < s.re := hs
      have hn := nat_le_norm_add hs' (j + 2)
      push_cast at hn
      have h2 : (2 : ℝ) ≤ ‖s + ((j + 2 : ℕ) : ℂ)‖ := by
        push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have hb := norm_term_le (re_pos_add_nat hs' (j + 2)) h2
      refine hb.trans ?_
      have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      push_cast at hb ⊢
      gcongr
  have heq : Set.EqOn R (fun s => term s + term (s + 1) + ∑' j : ℕ, term (s + ((j + 2 : ℕ) : ℂ)))
      {s : ℂ | 0 < s.re} := by
    intro s hs
    unfold R
    rw [← (summable_term hs).sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  refine DifferentiableOn.congr ?_ heq
  refine DifferentiableOn.add (DifferentiableOn.add ?_ ?_) htail
  · intro s hs
    exact (differentiableAt_term hs).differentiableWithinAt
  · intro s hs
    have hs' : 0 < (s + 1).re := by simp; linarith [show 0 < s.re from hs]
    exact ((differentiableAt_term hs').comp s (differentiableAt_id.add_const _)).differentiableWithinAt

theorem differentiableOn_digamma : DifferentiableOn ℂ Complex.digamma {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (ne_neg_nat_of_re_pos hs)).differentiableWithinAt
  have hdG := hG.deriv hU
  rw [Complex.digamma_def]
  intro s hs
  have : logDeriv Complex.Gamma = fun s => deriv Complex.Gamma s / Complex.Gamma s := by
    funext s
    rw [logDeriv_apply]
  rw [this]
  exact (hdG s hs).div (hG s hs) (Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hs))

theorem differentiableOn_D : DifferentiableOn ℂ D {s : ℂ | 0 < s.re} := by
  refine (differentiableOn_digamma.sub ?_).sub differentiableOn_R
  intro s hs
  exact (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hs))).differentiableWithinAt

theorem D_add_one {s : ℂ} (hs : 0 < s.re) : D (s + 1) = D s := by
  have hR := R_eq hs
  have hψ := Complex.digamma_apply_add_one s (ne_neg_nat_of_re_pos hs)
  unfold D
  rw [hψ, hR]
  unfold term
  rw [one_div]
  ring

theorem D_add_nat {s : ℂ} (hs : 0 < s.re) (n : ℕ) : D (s + n) = D s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (s + n).re := re_pos_add_nat hs n
    rw [Nat.cast_succ, ← add_assoc, D_add_one h, ih]

theorem digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  have hxc : ∀ m : ℕ, (x : ℂ) ≠ -m := ne_neg_nat_of_re_pos (by simpa using hx)
  have hxr : ∀ m : ℕ, x ≠ -m := by
    intro m h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ hxc).hasDerivAt
  have h1 := hd.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (Real.Gamma y : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    (Real.differentiableAt_Gamma hxr).hasDerivAt.ofReal_comp
  have h3 : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [h3] at h1
  have h4 := h1.unique h2
  rw [Complex.digamma_def, logDeriv_apply, h4, Complex.Gamma_ofReal]
  push_cast
  rfl

theorem real_digamma_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ deriv Real.Gamma x / Real.Gamma x ∧
      deriv Real.Gamma x / Real.Gamma x ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hxr : ∀ m : ℕ, x ≠ -m := by
    intro m h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hΓ := (Real.differentiableAt_Gamma hxr).hasDerivAt
  have hΓpos := Real.Gamma_pos_of_pos hx0
  have hΓ1 := Real.Gamma_pos_of_pos hx1
  have hf : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
    hΓ.log hΓpos.ne'
  have hconv := Real.convexOn_log_Gamma
  have hup := hconv.deriv_le_slope (x := x) (y := x + 1) hx0 (show (0 : ℝ) < x + 1 by linarith)
    (by linarith) hf.differentiableAt
  have hlo := hconv.slope_le_deriv (x := x - 1) (y := x) hx1 hx0 (by linarith)
    hf.differentiableAt
  have e1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
  have e2 : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
    have := Real.Gamma_add_one (s := x - 1) hx1.ne'
    rwa [sub_add_cancel] at this
  have hs1 : slope (Real.log ∘ Real.Gamma) x (x + 1) = Real.log x := by
    rw [slope_def_field]
    simp only [Function.comp_apply]
    rw [e1, Real.log_mul hx0.ne' hΓpos.ne']
    ring
  have hs2 : slope (Real.log ∘ Real.Gamma) (x - 1) x = Real.log (x - 1) := by
    rw [slope_def_field]
    simp only [Function.comp_apply]
    rw [e2, Real.log_mul hx1.ne' hΓ1.ne']
    ring
  rw [hs1, hf.deriv] at hup
  rw [hs2, hf.deriv] at hlo
  exact ⟨hlo, hup⟩

theorem norm_digamma_sub_log_real {a : ℝ} (ha : 2 ≤ a) :
    ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ)‖ ≤ 1 / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  obtain ⟨hlo, hup⟩ := real_digamma_bounds (show 1 < a by linarith)
  rw [digamma_ofReal ha0, ← Complex.ofReal_log ha0.le, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have hl : Real.log a - Real.log (a - 1) ≤ 1 / (a - 1) := by
    rw [← Real.log_div ha0.ne' ha1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 ha1)
    have e : a / (a - 1) - 1 = 1 / (a - 1) := by
      field_simp
      ring
    linarith
  have hpos : 0 < 1 / (a - 1) := div_pos one_pos ha1
  constructor <;> linarith

theorem hasSum_telescope {a : ℝ} (ha : 2 ≤ a) :
    HasSum (fun j : ℕ => 2 * (1 / (a + j - 1) - 1 / (a + j))) (2 / (a - 1)) := by
  have hnn : ∀ j : ℕ, 0 ≤ 1 / (a + j - 1) - 1 / (a + j) := by
    intro j
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h : HasSum (fun j : ℕ => 1 / (a + j - 1) - 1 / (a + j)) (1 / (a - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hf : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / (a + i - 1) - 1 / (a + i)) =
        1 / (a - 1) - 1 / (a + n - 1) := by
      intro n
      have := Finset.sum_range_sub' (fun i : ℕ => 1 / (a + i - 1)) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring_nf
    have ht : Tendsto (fun n : ℕ => 1 / (a + n - 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have e : (fun n : ℕ => a + (n : ℝ) - 1) = fun n : ℕ => (n : ℝ) + (a - 1) := by
        funext n
        ring
      rw [e]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := 1 / (a - 1))).sub ht
    rw [sub_zero] at this
    exact this.congr fun n => (hf n).symm
  have e : (2 : ℝ) / (a - 1) = 2 * (1 / (a - 1)) := by ring
  rw [e]
  exact h.mul_left 2

theorem norm_R_le {s : ℂ} (hs : 0 < s.re) (h2 : 2 ≤ ‖s‖) : ‖R s‖ ≤ 2 / (‖s‖ - 1) := by
  unfold R
  refine tsum_of_norm_bounded (hasSum_telescope h2) fun j => ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hsq := norm_add_nat_sq hs j
  have hn0 := norm_nonneg (s + (j : ℂ))
  have hn2 : 2 ≤ ‖s + j‖ := by nlinarith
  have hb := norm_term_le (re_pos_add_nat hs j) hn2
  refine hb.trans ?_
  have hpos2 : 0 < ‖s‖ ^ 2 + (j : ℝ) ^ 2 := by positivity
  have hapos : 0 < ‖s‖ + j - 1 := by linarith
  have hapos' : 0 < ‖s‖ + j := by linarith
  calc 1 / ‖s + j‖ ^ 2 ≤ 1 / (‖s‖ ^ 2 + (j : ℝ) ^ 2) := one_div_le_one_div_of_le hpos2 hsq
    _ ≤ 2 * (1 / (‖s‖ + j - 1) - 1 / (‖s‖ + j)) := by
      have e : 1 / (‖s‖ + j - 1) - 1 / (‖s‖ + j) = 1 / ((‖s‖ + j - 1) * (‖s‖ + j)) := by
        field_simp
        ring
      rw [e, mul_one_div, div_le_div_iff₀ hpos2 (mul_pos hapos hapos')]
      nlinarith [sq_nonneg (‖s‖ - (j : ℝ))]

theorem norm_D_real_le {a : ℝ} (ha : 2 ≤ a) : ‖D (a : ℂ)‖ ≤ 3 / (a - 1) := by
  have hre : 0 < ((a : ℝ) : ℂ).re := by simp; linarith
  have hnorm : ‖((a : ℝ) : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := norm_digamma_sub_log_real ha
  have h2 := norm_R_le hre (by rw [hnorm]; exact ha)
  rw [hnorm] at h2
  unfold D
  calc ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ) - R (a : ℂ)‖
      ≤ ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ)‖ + ‖R (a : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 / (a - 1) + 2 / (a - 1) := add_le_add h1 h2
    _ = 3 / (a - 1) := by ring

theorem D_eq_zero_real {x : ℝ} (hx : 0 < x) : D (x : ℂ) = 0 := by
  have hb : ∀ n : ℕ, 2 ≤ n → ‖D (x : ℂ)‖ ≤ 3 / (x + n - 1) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : D (x : ℂ) = D ((x + n : ℝ) : ℂ) := by
      push_cast
      exact (D_add_nat (by simpa using hx) n).symm
    rw [hD]
    exact norm_D_real_le (by linarith)
  have ht : Tendsto (fun n : ℕ => 3 / (x + n - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have e : (fun n : ℕ => x + (n : ℝ) - 1) = fun n : ℕ => (n : ℝ) + (x - 1) := by
      funext n
      ring
    rw [e]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hle : ‖D (x : ℂ)‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨2, hb⟩)
  exact norm_le_zero_iff.mp hle

theorem D_eq_zero {s : ℂ} (hs : 0 < s.re) : D s = 0 := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ D {s : ℂ | 0 < s.re} := differentiableOn_D.analyticOnNhd hU
  have hP : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), D z = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine ht.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    exact D_eq_zero_real ht
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP h1 hfreq hs
  simpa using this

theorem digamma_re_sub_log_le {y : ℝ} (hy : 2 ≤ y) :
    |(Complex.digamma (1 / 4 + y * I)).re - Real.log y| ≤ 5 / y := by
  have hsre : (1 / 4 + y * I : ℂ).re = 1 / 4 := by simp
  have hsim : (1 / 4 + y * I : ℂ).im = y := by simp
  have hre : 0 < (1 / 4 + y * I : ℂ).re := by rw [hsre]; norm_num
  have hy0 : 0 < y := by linarith
  have hny : y ≤ ‖(1 / 4 + y * I : ℂ)‖ := by
    have := abs_im_le_norm (1 / 4 + y * I : ℂ)
    rwa [hsim, abs_of_pos hy0] at this
  have hns : ‖(1 / 4 + y * I : ℂ)‖ ≤ 1 / 4 + y := by
    have := norm_le_abs_re_add_abs_im (1 / 4 + y * I : ℂ)
    rw [hsre, hsim, abs_of_pos hy0] at this
    norm_num at this ⊢
    linarith
  have hD := D_eq_zero hre
  unfold D at hD
  have hψ : Complex.digamma (1 / 4 + y * I) =
      Complex.log (1 / 4 + y * I) + R (1 / 4 + y * I) := by
    linear_combination hD
  rw [hψ, add_re, log_re]
  have hR := norm_R_le hre (by linarith)
  have hRre : |(R (1 / 4 + y * I)).re| ≤ 2 / (‖(1 / 4 + y * I : ℂ)‖ - 1) :=
    (abs_re_le_norm _).trans hR
  have h2 : 2 / (‖(1 / 4 + y * I : ℂ)‖ - 1) ≤ 4 / y := by
    rw [div_le_div_iff₀ (by linarith) hy0]
    linarith
  have hl1 : 0 ≤ Real.log ‖(1 / 4 + y * I : ℂ)‖ - Real.log y := by
    have := Real.log_le_log hy0 hny
    linarith
  have hl2 : Real.log ‖(1 / 4 + y * I : ℂ)‖ - Real.log y ≤ 1 / y := by
    rw [← Real.log_div (by linarith) hy0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < ‖(1 / 4 + y * I : ℂ)‖) hy0)
    have e : ‖(1 / 4 + y * I : ℂ)‖ / y - 1 ≤ 1 / y := by
      rw [div_sub_one hy0.ne', div_le_div_iff_of_pos_right hy0]
      linarith
    linarith
  rw [abs_le] at hRre ⊢
  have e5 : 5 / y = 4 / y + 1 / y := by ring
  constructor <;> linarith

noncomputable def phi (t : ℝ) : ℝ := (Complex.digamma (1 / 4 + t / 2 * I)).re

theorem continuous_phi : Continuous phi := by
  have hmap : Continuous fun t : ℝ => (1 / 4 + t / 2 * I : ℂ) := by fun_prop
  have hin : ∀ t : ℝ, (1 / 4 + t / 2 * I : ℂ) ∈ {s : ℂ | 0 < s.re} := by
    intro t
    simp
  exact Complex.continuous_re.comp (differentiableOn_digamma.continuousOn.comp_continuous hmap hin)

theorem phi_bound {t : ℝ} (ht : 4 ≤ t) : |phi t - Real.log (t / 2)| ≤ 10 / t := by
  have h := digamma_re_sub_log_le (y := t / 2) (by linarith)
  have e : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I : ℂ) = 1 / 4 + (t : ℂ) / 2 * I := by
    push_cast
    ring
  rw [e] at h
  have e2 : 5 / (t / 2) = 10 / t := by
    field_simp
    ring
  rw [e2] at h
  exact h

theorem integral_log_half (T : ℝ) :
    ∫ t in (4 : ℝ)..T, Real.log (t / 2) = T * Real.log (T / 2) - T - (4 * Real.log 2 - 4) := by
  rw [intervalIntegral.integral_comp_div (fun x => Real.log x) two_ne_zero, integral_log]
  simp only [smul_eq_mul]
  norm_num
  ring

theorem stirling_theta :
    (fun T : ℝ => (∫ t in (0 : ℝ)..T, (Complex.digamma (1 / 4 + t / 2 * I)).re) / 2 -
      T / 2 * Real.log Real.pi - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2)) =O[atTop]
    Real.log := by
  change (fun T : ℝ => (∫ t in (0 : ℝ)..T, phi t) / 2 -
      T / 2 * Real.log Real.pi - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2)) =O[atTop]
    Real.log
  have hφc : Continuous phi := continuous_phi
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 ≤ (|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 := by positivity
  refine IsBigO.of_bound ((|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 + 5) ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
  have hT0 : 0 < T := by linarith
  have hlog4 : 1 ≤ Real.log 4 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [e]
    linarith [Real.log_two_gt_d9]
  have hlogT : 1 ≤ Real.log T := hlog4.trans (Real.log_le_log (by norm_num) hT)
  have hsplit : ∫ t in (0 : ℝ)..T, phi t =
      (∫ t in (0 : ℝ)..4, phi t) + ∫ t in (4 : ℝ)..T, phi t :=
    (intervalIntegral.integral_add_adjacent_intervals (hφc.intervalIntegrable _ _)
      (hφc.intervalIntegrable _ _)).symm
  have hpos : ∀ t ∈ Set.uIcc (4 : ℝ) T, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    linarith [ht.1]
  have hlogc : ContinuousOn (fun t : ℝ => Real.log (t / 2)) (Set.uIcc 4 T) :=
    (continuousOn_id.div_const 2).log fun t ht => by
      have := hpos t ht
      simp only [id]
      positivity
  have hint2 : IntervalIntegrable (fun t => Real.log (t / 2)) MeasureTheory.volume 4 T :=
    hlogc.intervalIntegrable
  have hsub : ∫ t in (4 : ℝ)..T, phi t =
      (∫ t in (4 : ℝ)..T, (phi t - Real.log (t / 2))) + ∫ t in (4 : ℝ)..T, Real.log (t / 2) := by
    rw [intervalIntegral.integral_sub (hφc.intervalIntegrable _ _) hint2]
    ring
  have hbound : |∫ t in (4 : ℝ)..T, (phi t - Real.log (t / 2))| ≤ 10 * Real.log (T / 4) := by
    have hg : IntervalIntegrable (fun t : ℝ => 10 / t) MeasureTheory.volume 4 T :=
      (continuousOn_const.div continuousOn_id fun t ht => (hpos t ht).ne').intervalIntegrable
    have := intervalIntegral.norm_integral_le_of_norm_le (g := fun t => 10 / t) hT
      (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs]
        exact phi_bound ht.1.le) hg
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    have e : (fun t : ℝ => 10 / t) = fun t => 10 * t⁻¹ := by
      funext t
      ring
    rw [e, intervalIntegral.integral_const_mul, integral_inv]
    rw [Set.uIcc_of_le hT]
    intro h
    linarith [h.1]
  have hlogT4 : Real.log (T / 4) ≤ Real.log T :=
    Real.log_le_log (by positivity) (by linarith)
  have hmain : T / 2 * Real.log (T / (2 * Real.pi)) =
      T / 2 * Real.log (T / 2) - T / 2 * Real.log Real.pi := by
    rw [show T / (2 * Real.pi) = T / 2 / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_ne_zero]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Real.log T)]
  rw [hsplit, hsub, integral_log_half, hmain]
  have hKl : (|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 ≤
      (|∫ t in (0 : ℝ)..4, phi t| + 4 * Real.log 2 + 4) / 2 * Real.log T :=
    le_mul_of_one_le_right hK hlogT
  have hA := abs_le.mp (le_refl |∫ t in (0 : ℝ)..4, phi t|)
  rw [abs_le] at hbound ⊢
  constructor <;> nlinarith

end OMA.P_arxiv_2509_07792_R1_H1_R1_H2

theorem stepH2 : OMA.R_arxiv_2509_07792_R1_H1_R1.H2 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H2.stirling_theta


open Complex

theorem zeta_re_pos_two (t : ℝ) : 0 < (riemannZeta (2 + t * I)).re := by
  set s : ℂ := 2 + t * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hs : 1 < s.re := by rw [hre]; norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hnorm : ∀ n : ℕ, ‖f n‖ = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    have hc : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    simp only [hf]
    rw [norm_div, norm_one, hc, Complex.norm_natCast_cpow_of_pos (by omega), hre]
    norm_num
  have h1 : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have h2 : HasSum (fun n : ℕ => 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr h1
    simpa using this
  have hsumm : Summable f := by
    apply Summable.of_norm
    simp only [hnorm]
    exact h1.summable
  rw [hsumm.tsum_eq_zero_add]
  have hf0 : f 0 = 1 := by simp [hf]
  rw [hf0]
  have hb : ‖∑' n : ℕ, f (n + 1)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hsn : Summable (fun n : ℕ => ‖f (n + 1)‖) := by
      simp only [hnorm]
      exact h2.summable
    calc ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsn
      _ = Real.pi ^ 2 / 6 - 1 := by
        simp only [hnorm]
        exact h2.tsum_eq
  have hre2 := Complex.abs_re_le_norm (∑' n : ℕ, f (n + 1))
  have hre3 := neg_abs_le (∑' n : ℕ, f (n + 1)).re
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  rw [Complex.add_re, Complex.one_re]
  nlinarith

theorem ne_one_two (t : ℝ) : (2 + t * I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem hasDerivAt_arg_zeta (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Complex.log (riemannZeta (2 + x * I))).im)
      (logDeriv riemannZeta (2 + t * I)).re t := by
  have hl : HasDerivAt (fun x : ℝ => (2 : ℂ) + x * I) I t := by
    have := ((hasDerivAt_id t).ofReal_comp).mul_const I
    simpa using this.const_add 2
  have hz : HasDerivAt riemannZeta (deriv riemannZeta (2 + t * I)) (2 + t * I) :=
    (differentiableAt_riemannZeta (ne_one_two t)).hasDerivAt
  have hc : HasDerivAt (fun x : ℝ => riemannZeta (2 + x * I))
      (deriv riemannZeta (2 + t * I) * I) t := hz.comp t hl
  have hslit : riemannZeta (2 + t * I) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (zeta_re_pos_two t))
  have hlog := hc.clog_real hslit
  have him := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hlog
  have heq : (Complex.imCLM (deriv riemannZeta (2 + t * I) * I / riemannZeta (2 + t * I)))
      = (logDeriv riemannZeta (2 + t * I)).re := by
    rw [Complex.imCLM_apply, logDeriv_apply, mul_div_right_comm, Complex.mul_I_im]
  rw [heq] at him
  exact him

theorem continuous_logDeriv_zeta :
    Continuous (fun t : ℝ => (logDeriv riemannZeta (2 + t * I)).re) := by
  have hdo : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun s hs =>
    (differentiableAt_riemannZeta hs).differentiableWithinAt
  have han := hdo.analyticOnNhd isOpen_compl_singleton
  have hl : Continuous (fun x : ℝ => (2 : ℂ) + x * I) := by fun_prop
  apply Complex.continuous_re.comp
  rw [continuous_iff_continuousAt]
  intro t
  have hm : (2 + t * I : ℂ) ∈ ({1}ᶜ : Set ℂ) := ne_one_two t
  have hd : ContinuousAt (deriv riemannZeta) (2 + t * I) :=
    (han.deriv _ hm).continuousAt
  have hz : ContinuousAt riemannZeta (2 + t * I) :=
    (differentiableAt_riemannZeta (ne_one_two t)).continuousAt
  have hne : riemannZeta (2 + t * I) ≠ 0 := by
    intro h0
    have := zeta_re_pos_two t
    rw [h0] at this
    simp at this
  have hq : ContinuousAt (fun s => deriv riemannZeta s / riemannZeta s) (2 + t * I) :=
    hd.div hz hne
  have := hq.comp (f := fun x : ℝ => (2 : ℂ) + x * I) hl.continuousAt
  simpa [Function.comp_def, logDeriv_apply] using this

theorem stepH3 : OMA.R_arxiv_2509_07792_R1_H1_R1.H3 := by
  intro T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_arg_zeta x)
    (continuous_logDeriv_zeta.intervalIntegrable _ _)]
  have h0 : (Complex.log (riemannZeta (2 + ((0 : ℝ) : ℂ) * I))).im = 0 := by
    have : riemannZeta (2 + ((0 : ℝ) : ℂ) * I) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero, riemannZeta_two]
      push_cast
      ring
    rw [this, Complex.log_im, Complex.arg_ofReal_of_nonneg (by positivity)]
  rw [h0, sub_zero, Complex.log_im]
  exact Complex.abs_arg_le_pi_div_two_iff.mpr (zeta_re_pos_two T).le



namespace OMA.P_arxiv_2509_07792_R1_H1_R1_H4

open Complex Filter Topology MeasureTheory Set

noncomputable def zrem (u : ℝ) : ℂ := (((⌊u⌋₊ : ℕ) : ℝ) - u : ℝ)

noncomputable def zremI : ℝ → ℂ := Set.indicator (Ioi 1) zrem

theorem zrem_bound {u : ℝ} (hu : 0 ≤ u) : ‖zrem u‖ ≤ 1 := by
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [zrem, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem zrem_measurable : Measurable zrem := by
  have h : Measurable fun u : ℝ => (((⌊u⌋₊ : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  exact Complex.measurable_ofReal.comp (h.sub measurable_id)

theorem zrem_integrableOn {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) (Ioi a) := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  refine Integrable.bdd_mul (c := 1) (integrableOn_Ioi_cpow_of_lt hre ha)
    zrem_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  exact zrem_bound (le_of_lt (lt_trans ha ht))

theorem zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp

theorem split_integrand (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) + zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
    rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  rw [e, zrem]
  push_cast
  ring

theorem integral_split {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hre : (-s).re < -1 := by simp; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => split_integrand s (lt_trans one_pos ht)),
    integral_add (integrableOn_Ioi_cpow_of_lt hre one_pos) (zrem_integrableOn hs0 one_pos),
    integral_Ioi_cpow_of_lt hre one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  congr 1
  rw [ofReal_one, one_cpow]
  field_simp
  ring

theorem mellin_zremI (s : ℂ) :
    mellin zremI (-s) = ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • zremI t =
      Set.indicator (Ioi 1) (fun t : ℝ => zrem t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [zremI, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, mul_comm]
    · rw [zremI, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem zremI_bound (t : ℝ) : ‖zremI t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [zremI, Set.indicator_of_mem ht]
    exact zrem_bound (le_of_lt (lt_trans one_pos ht))
  · rw [zremI, Set.indicator_of_notMem ht, norm_zero]
    exact zero_le_one

theorem mellin_zremI_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin zremI (-z)) s := by
  have hmeas : Measurable zremI := zrem_measurable.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn zremI (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K _ hK
    exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun t => zremI_bound t)
  have h1 : zremI =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact zremI_bound t
  have h2 : zremI =O[nhdsWithin 0 (Ioi 0)] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [zremI, Set.indicator_of_notMem (fun h => by
      have := ht.2
      have h' : (1 : ℝ) < t := h
      linarith), norm_zero]
    positivity
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc h1 (by simp; linarith) h2
    (by simp)
  exact hd.comp s differentiableAt_id.neg

theorem zeta_eq_on {s : ℂ} (hs : 0 < s.re) (hs' : 0 < s.im) :
    riemannZeta s = s * (1 / (s - 1) + ∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h
    have := hz.2
    rw [h] at this
    simp at this
  set F : ℂ → ℂ := fun z => z * (1 / (z - 1) + mellin zremI (-z)) with hF
  have hLd : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_id.mul (DifferentiableAt.add ?_ (mellin_zremI_differentiableAt hz.1))
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hz1
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp
  have hev : riemannZeta =ᶠ[nhds (2 + I)] F := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hF]
    simp only
    rw [zeta_eq_integral hz, integral_split hz, mellin_zremI]
  have heq := (hLd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hFd.analyticOnNhd hUo) hUc hz0 hev
  have := heq ⟨hs, hs'⟩
  rw [this, hF]
  simp only
  rw [mellin_zremI]

theorem norm_integral_zrem_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : ℝ), zrem t * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
  have hre : (-(s + 1)).re < -1 := by simp; linarith
  have hval : (-(s + 1)).re + 1 = -s.re := by simp
  calc _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s + 1)).re := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hre one_pos) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
        have h1 := zrem_bound ht0.le
        have hp : 0 ≤ t ^ (-(s + 1)).re := Real.rpow_nonneg ht0.le _
        calc ‖zrem t‖ * t ^ (-(s + 1)).re ≤ 1 * t ^ (-(s + 1)).re := by gcongr
          _ = _ := one_mul _
    _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt hre one_pos, Real.one_rpow, hval]
        field_simp

theorem norm_zeta_le {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ s.im) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rw [zeta_eq_on hs (by linarith), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_zrem_le hs))
  have him : (s - 1).im = s.im := by simp
  have h1 : 1 ≤ ‖s - 1‖ :=
    calc (1 : ℝ) ≤ s.im := hs'
      _ = |(s - 1).im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  rw [norm_div, norm_one, div_le_one (by linarith)]
  exact h1

theorem norm_zeta_le' {s : ℂ} (hs : 0 < s.re) (hs' : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  rcases le_abs'.mp hs' with h | h
  · have h2 := norm_zeta_le (s := (starRingEnd ℂ) s) (by simpa using hs) (by simp; linarith)
    have e : riemannZeta s = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) s)) := by
      rw [← riemannZeta_conj, Complex.conj_conj]
    rw [e, norm_conj]
    simpa using h2
  · exact norm_zeta_le hs h

theorem sign_const {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (∀ x ∈ Icc a b, 0 ≤ f x) ∨ (∀ x ∈ Icc a b, f x ≤ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := hcon
  rcases lt_or_gt_of_ne (show x ≠ y by rintro rfl; linarith) with hxy | hxy
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Ioo hxy.le (hf.mono (Icc_subset_Icc hx.1 hy.2)) ⟨hfx, hfy⟩
    exact h z ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩ hz0
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Ioo' hxy.le (hf.mono (Icc_subset_Icc hy.1 hx.2)) ⟨hfx, hfy⟩
    exact h z ⟨by linarith [hy.1, hz.1], by linarith [hx.2, hz.2]⟩ hz0

theorem seg {φ φ' : ℝ → ℂ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hc : Continuous fun x => φ' x / φ x) (hne : ∀ x, φ x ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (hsign : (∀ x ∈ Icc a b, 0 ≤ (φ x).re) ∨ (∀ x ∈ Icc a b, (φ x).re ≤ 0)) :
    |∫ x in a..b, (φ' x / φ x).im| ≤ Real.pi := by
  obtain ⟨u, hu, hpos⟩ : ∃ u : ℂ, u ≠ 0 ∧ ∀ x ∈ Icc a b, 0 ≤ (u * φ x).re := by
    rcases hsign with h | h
    · exact ⟨1, one_ne_zero, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, by norm_num, fun x hx => by simpa using h x hx⟩
  have hslit : ∀ x ∈ Icc a b, u * φ x ∈ slitPlane := by
    intro x hx
    rw [mem_slitPlane_iff]
    rcases (hpos x hx).lt_or_eq with h | h
    · exact Or.inl h
    · right
      intro him
      have h0 : u * φ x = 0 := Complex.ext (by rw [zero_re]; exact h.symm) (by rw [zero_im]; exact him)
      exact mul_ne_zero hu (hne x) h0
  have hder : ∀ x ∈ uIcc a b, HasDerivAt (fun t => Complex.log (u * φ t)) (φ' x / φ x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have := ((hd x).const_mul u).clog_real (hslit x hx)
    rwa [mul_div_mul_left _ _ hu] at this
  have hint : IntervalIntegrable (fun x => φ' x / φ x) volume a b := hc.intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hre : (fun x => (φ' x / φ x).im) = fun x => imCLM (φ' x / φ x) := by
    funext x
    rw [imCLM_apply]
  rw [hre, ContinuousLinearMap.intervalIntegral_comp_comm imCLM hint, hftc, imCLM_apply,
    sub_im, log_im, log_im]
  have h1 := abs_arg_le_pi_div_two_iff.mpr (hpos b ⟨hab, le_rfl⟩)
  have h2 := abs_arg_le_pi_div_two_iff.mpr (hpos a ⟨le_rfl, hab⟩)
  calc |arg (u * φ b) - arg (u * φ a)| ≤ |arg (u * φ b)| + |arg (u * φ a)| := abs_sub _ _
    _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add h1 h2
    _ = Real.pi := by ring

theorem card_split (S : Finset ℝ) {a b c : ℝ} (hac : a < c) (hcb : c < b) (hc : c ∈ S) :
    (S.filter (fun x => a < x ∧ x < c)).card + (S.filter (fun x => c < x ∧ x < b)).card + 1 ≤
      (S.filter (fun x => a < x ∧ x < b)).card := by
  have hdisj : Disjoint (S.filter (fun x => a < x ∧ x < c)) (S.filter (fun x => c < x ∧ x < b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  have hsub : S.filter (fun x => a < x ∧ x < c) ∪ S.filter (fun x => c < x ∧ x < b) ⊆
      (S.filter (fun x => a < x ∧ x < b)).erase c := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_erase, Finset.mem_filter]
    rcases hx with hx | hx
    · rw [Finset.mem_filter] at hx
      exact ⟨by linarith [hx.2.2], hx.1, hx.2.1, by linarith [hx.2.2]⟩
    · rw [Finset.mem_filter] at hx
      exact ⟨by linarith [hx.2.1], hx.1, by linarith [hx.2.1], hx.2.2⟩
  have hcmem : c ∈ S.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hc, hac, hcb⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hcmem] at h1
  have h2 := Finset.card_pos.mpr ⟨c, hcmem⟩
  omega

theorem count {φ φ' : ℝ → ℂ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hc : Continuous fun x => φ' x / φ x) (hne : ∀ x, φ x ≠ 0) (S : Finset ℝ) :
    ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (∀ x ∈ Ioo a b, (φ x).re = 0 → x ∈ S) →
      (S.filter (fun x => a < x ∧ x < b)).card = n →
      |∫ x in a..b, (φ' x / φ x).im| ≤ Real.pi * (n + 1) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun x => (φ' x / φ x).im) volume p q := fun p q =>
    (Complex.continuous_im.comp hc).intervalIntegrable p q
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab hS hn
  by_cases hz : ∃ c ∈ Ioo a b, (φ c).re = 0
  · obtain ⟨c, hc', hc0⟩ := hz
    have hcS := hS c hc' hc0
    have hcard := card_split S hc'.1 hc'.2 hcS
    rw [hn] at hcard
    have h1 := ih _ (by omega) a c hc'.1.le
      (fun x hx hx0 => hS x ⟨hx.1, hx.2.trans hc'.2⟩ hx0) rfl
    have h2 := ih _ (by omega) c b hc'.2.le
      (fun x hx hx0 => hS x ⟨hc'.1.trans hx.1, hx.2⟩ hx0) rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c b)]
    have hcard' : ((S.filter (fun x => a < x ∧ x < c)).card : ℝ) +
        (S.filter (fun x => c < x ∧ x < b)).card + 1 ≤ n := by exact_mod_cast hcard
    have hpi := Real.pi_pos
    calc _ ≤ |∫ x in a..c, (φ' x / φ x).im| + |∫ x in c..b, (φ' x / φ x).im| := abs_add_le _ _
      _ ≤ Real.pi * ((S.filter (fun x => a < x ∧ x < c)).card + 1) +
          Real.pi * ((S.filter (fun x => c < x ∧ x < b)).card + 1) := add_le_add h1 h2
      _ ≤ Real.pi * (n + 1) := by nlinarith
  · push Not at hz
    have hsign := sign_const (f := fun x => (φ x).re)
      ((Complex.continuous_re.comp hφc).continuousOn) hz
    have hpi := Real.pi_pos
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    calc _ ≤ Real.pi := seg hd hc hne hab hsign
      _ ≤ Real.pi * (n + 1) := by nlinarith

theorem hasSum_inv_sq_shift_two :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have e1 : (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) = fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
    funext n
    push_cast
    ring
  have e2 : (∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) = 1 := by norm_num [Finset.sum_range_succ]
  rw [e2, e1] at h
  exact h

theorem norm_zeta_sub_one_le (t : ℝ) :
    ‖riemannZeta (2 + t * I) - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 + t * I)) := by
    have := (Complex.summable_one_div_nat_cpow (p := 2 + t * I)).mpr hs
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hb : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ (2 + t * I)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : (((n + 1 : ℕ) : ℂ)) + 1 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  exact tsum_of_norm_bounded hasSum_inv_sq_shift_two hb

theorem zeta_re_ge (t : ℝ) : 1 / 3 ≤ (riemannZeta (2 + t * I)).re := by
  have h := norm_zeta_sub_one_le t
  have h2 := abs_re_le_norm (riemannZeta (2 + t * I) - 1)
  rw [sub_re, one_re] at h2
  have h3 := neg_abs_le ((riemannZeta (2 + t * I)).re - 1)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

noncomputable def gfun (T : ℝ) (z : ℂ) : ℂ :=
  (riemannZeta (z + T * I) + riemannZeta (z - T * I)) / 2

theorem gfun_ofReal (T x : ℝ) : gfun T x = ((riemannZeta (x + T * I)).re : ℂ) := by
  have e : (x : ℂ) - T * I = (starRingEnd ℂ) ((x : ℂ) + T * I) := by
    simp [sub_eq_add_neg]
  rw [gfun, e, riemannZeta_conj, add_conj]
  push_cast
  ring

theorem gfun_differentiableOn {T : ℝ} (hT : 2 ≤ T) :
    DifferentiableOn ℂ (gfun T) (Metric.ball 2 2) := by
  intro z hz
  have hz' : ‖z - 2‖ < 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have him : |z.im| < 2 := by
    have h := abs_im_le_norm (z - 2)
    have e : (z - 2).im = z.im := by simp
    rw [e] at h
    linarith
  have him' := abs_lt.mp him
  have h1 : z + T * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h2 : z - T * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  apply DifferentiableAt.differentiableWithinAt
  exact (((differentiableAt_riemannZeta h1).comp z (differentiableAt_id.add_const _)).add
    ((differentiableAt_riemannZeta h2).comp z (differentiableAt_id.sub_const _))).div_const 2

theorem gfun_bound {T : ℝ} (hT : 20 ≤ T) :
    ∀ z ∈ Metric.sphere (2 : ℂ) |(7 / 4 : ℝ)|, ‖gfun T z‖ ≤ 5 * (T + 4) := by
  have hT0 : 0 < T := by linarith
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by norm_num)] at hz
  have hre := abs_re_le_norm (z - 2)
  have him := abs_im_le_norm (z - 2)
  have e1 : (z - 2).re = z.re - 2 := by simp
  have e2 : (z - 2).im = z.im := by simp
  rw [hz, e1] at hre
  rw [hz, e2] at him
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  have hzn : ‖z‖ ≤ 15 / 4 := by
    calc ‖z‖ = ‖(z - 2) + 2‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = 15 / 4 := by rw [hz]; norm_num
  have hTI : ‖(T : ℂ) * I‖ = T := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hT0.le]
  have hzr : 1 / 4 ≤ z.re := by linarith
  have hinv : 1 / z.re ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hinv0 : 0 ≤ 1 / z.re := by
    have : 0 < z.re := by linarith
    positivity
  have b1 : ‖riemannZeta (z + T * I)‖ ≤ 5 * (T + 4) := by
    have er : (z + T * I).re = z.re := by simp
    have ei : (z + T * I).im = z.im + T := by simp
    have h := norm_zeta_le' (s := z + T * I) (by rw [er]; linarith)
      (by rw [ei, abs_of_pos (by linarith)]; linarith)
    have hn : ‖z + T * I‖ ≤ 15 / 4 + T := (norm_add_le _ _).trans (by rw [hTI]; linarith)
    rw [er] at h
    calc _ ≤ ‖z + T * I‖ * (1 + 1 / z.re) := h
      _ ≤ (15 / 4 + T) * (1 + 4) := by gcongr
      _ ≤ 5 * (T + 4) := by linarith
  have b2 : ‖riemannZeta (z - T * I)‖ ≤ 5 * (T + 4) := by
    have er : (z - T * I).re = z.re := by simp
    have ei : (z - T * I).im = z.im - T := by simp
    have h := norm_zeta_le' (s := z - T * I) (by rw [er]; linarith)
      (by rw [ei, abs_of_neg (by linarith)]; linarith)
    have hn : ‖z - T * I‖ ≤ 15 / 4 + T := (norm_sub_le _ _).trans (by rw [hTI]; linarith)
    rw [er] at h
    calc _ ≤ ‖z - T * I‖ * (1 + 1 / z.re) := h
      _ ≤ (15 / 4 + T) * (1 + 4) := by gcongr
      _ ≤ 5 * (T + 4) := by linarith
  have hsum := norm_add_le (riemannZeta (z + T * I)) (riemannZeta (z - T * I))
  rw [gfun, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  linarith

theorem main_bound {T : ℝ} (hT : 20 ≤ T) (hz : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) :
    |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im| ≤
      Real.pi * (Real.log (15 * (T + 4)) / Real.log (7 / 6) + 1) := by
  have hT0 : 0 < T := by linarith
  have hga : AnalyticOnNhd ℂ (gfun T) (Metric.ball 2 2) :=
    (gfun_differentiableOn (by linarith)).analyticOnNhd Metric.isOpen_ball
  have hsub1 : Metric.closedBall (2 : ℂ) |(7 / 4 : ℝ)| ⊆ Metric.ball 2 2 := by
    rw [abs_of_pos (by norm_num)]
    exact Metric.closedBall_subset_ball (by norm_num)
  have hsub2 : Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| ⊆ Metric.ball 2 2 := by
    rw [abs_of_pos (by norm_num)]
    exact Metric.closedBall_subset_ball (by norm_num)
  have hg2 : gfun T 2 = ((riemannZeta (2 + T * I)).re : ℂ) := by
    have h := gfun_ofReal T 2
    push_cast at h
    exact h
  have hre2 := zeta_re_ge T
  have hg2n : ‖gfun T 2‖ = (riemannZeta (2 + T * I)).re := by
    rw [hg2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hg2ne : gfun T 2 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hg2n
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := 2) (r := 3 / 2) (R := 7 / 4) (M := 5 * (T + 4))
    (by norm_num) (by norm_num) (by linarith) (hga.mono hsub1) hg2ne (gfun_bound hT)
  have hA : AnalyticOnNhd ℂ (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) := hga.mono hsub2
  have hfin : (Function.support
      (MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|))).Finite :=
    (MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|)).finiteSupport
      (isCompact_closedBall _ _)
  have hsum : ∑ᶠ u, MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u =
      ∑ u ∈ hfin.toFinset,
        MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u :=
    finsum_eq_sum_of_support_subset _ (by simp)
  have hcardF : (hfin.toFinset.card : ℤ) ≤ ∑ u ∈ hfin.toFinset,
      MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 : MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u ≠ 0 := by
      simpa using hu
    have h2 : 0 ≤ MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA u
    push_cast
    omega
  have h2B : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| :=
    Metric.mem_closedBall_self (abs_nonneg _)
  have hord2 : analyticOrderAt (gfun T) 2 ≠ ⊤ := by
    rw [(hA 2 h2B).analyticOrderAt_eq_zero.mpr hg2ne]
    exact ENat.zero_ne_top
  have hzero : ∀ x ∈ Ioo (1 / 2 : ℝ) 2, (riemannZeta (x + T * I)).re = 0 →
      x ∈ hfin.toFinset.image Complex.re := by
    intro x hx hx0
    have hxB : (x : ℂ) ∈ Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)| := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (by norm_num)]
      have e : (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hgx : gfun T x = 0 := by rw [gfun_ofReal, hx0, ofReal_zero]
    have hordx : analyticOrderAt (gfun T) x ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hA
        (convex_closedBall _ _).isPreconnected h2B hxB hord2
    have hordx0 : analyticOrderAt (gfun T) x ≠ 0 := fun h =>
      ((hA x hxB).analyticOrderAt_eq_zero.mp h) hgx
    have hDx : MeromorphicOn.divisor (gfun T) (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) x ≠ 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hxB]
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hordx
      rw [← hm] at hordx0 ⊢
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hordx0 rfl
      simpa using hm0
    have hmem : (x : ℂ) ∈ hfin.toFinset := by simpa using hDx
    exact Finset.mem_image.mpr ⟨x, hmem, ofReal_re x⟩
  have hne1 : ∀ x : ℝ, (x : ℂ) + T * I ≠ 1 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => riemannZeta (y + T * I))
      (deriv riemannZeta (x + T * I)) x := by
    intro x
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta (x + T * I)) (x + T * I) :=
      (differentiableAt_riemannZeta (hne1 x)).hasDerivAt
    exact (HasDerivAt.comp_add_const (x : ℂ) ((T : ℂ) * I) hζ).comp_ofReal
  have hne : ∀ x : ℝ, riemannZeta (x + T * I) ≠ 0 := fun x h => hz _ h (by simp)
  have hcl : Continuous fun x : ℝ => (x + T * I : ℂ) := by fun_prop
  have hc : Continuous fun x : ℝ => deriv riemannZeta (x + T * I) / riemannZeta (x + T * I) := by
    have h1 : Continuous fun x : ℝ => riemannZeta (x + T * I) :=
      differentiableOn_riemannZeta.continuousOn.comp_continuous hcl hne1
    have h2 : Continuous fun x : ℝ => deriv riemannZeta (x + T * I) :=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn.comp_continuous
        hcl hne1
    exact h2.div h1 hne
  have hW : (fun σ : ℝ => (logDeriv riemannZeta (σ + T * I)).im) =
      fun x : ℝ => (deriv riemannZeta (x + T * I) / riemannZeta (x + T * I)).im := by
    funext x
    rw [logDeriv_apply]
  rw [hW]
  have hcount := count hd hc hne (hfin.toFinset.image Complex.re) _ (1 / 2) 2 (by norm_num)
    hzero rfl
  have hl76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hcS : (((hfin.toFinset.image Complex.re).filter (fun x => 1 / 2 < x ∧ x < 2)).card : ℝ) ≤
      Real.log (15 * (T + 4)) / Real.log (7 / 6) := by
    have e1 := Finset.card_filter_le (hfin.toFinset.image Complex.re)
      (fun x => 1 / 2 < x ∧ x < 2)
    have e2 : (hfin.toFinset.image Complex.re).card ≤ hfin.toFinset.card := Finset.card_image_le
    have e3 : (hfin.toFinset.card : ℝ) ≤ ((∑ᶠ u, MeromorphicOn.divisor (gfun T)
        (Metric.closedBall (2 : ℂ) |(3 / 2 : ℝ)|) u : ℤ) : ℝ) := by
      rw [hsum]
      exact_mod_cast hcardF
    have e4 : Real.log (5 * (T + 4) / ‖gfun T 2‖) / Real.log (7 / 4 / (3 / 2)) ≤
        Real.log (15 * (T + 4)) / Real.log (7 / 6) := by
      rw [show (7 / 4 : ℝ) / (3 / 2) = 7 / 6 by norm_num]
      gcongr
      rw [hg2n, div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast e1.trans e2
      _ ≤ _ := e3
      _ ≤ _ := hJ
      _ ≤ _ := e4
  calc _ ≤ Real.pi * ((((hfin.toFinset.image Complex.re).filter
        (fun x => 1 / 2 < x ∧ x < 2)).card : ℝ) + 1) := hcount
    _ ≤ _ := by gcongr

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H1_R1.H4 := by
  refine ⟨Real.pi * (2 / Real.log (7 / 6) + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (20 : ℝ)] with T hT hz
  have h := main_bound hT hz
  have hl76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    norm_num at he
    linarith
  have hlog15 : Real.log (15 * (T + 4)) ≤ 2 * Real.log T := by
    have h15 : 15 * (T + 4) ≤ T ^ 2 := by nlinarith
    calc Real.log (15 * (T + 4)) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h15
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  refine h.trans ?_
  have hpi := Real.pi_pos
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpi.le
  calc Real.log (15 * (T + 4)) / Real.log (7 / 6) + 1 ≤
        2 * Real.log T / Real.log (7 / 6) + Real.log T := by
        gcongr
    _ = (2 / Real.log (7 / 6) + 1) * Real.log T := by ring

end OMA.P_arxiv_2509_07792_R1_H1_R1_H4

theorem stepH4 : OMA.R_arxiv_2509_07792_R1_H1_R1.H4 :=
  OMA.P_arxiv_2509_07792_R1_H1_R1_H4.solution_core

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1.H1 :=
  OMA.R_arxiv_2509_07792_R1_H1_R1.main stepH1 stepH2 stepH3 stepH4
