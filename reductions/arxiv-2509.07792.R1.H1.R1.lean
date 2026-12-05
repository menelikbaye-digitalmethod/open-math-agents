import OMAReductions.R_arxiv_2509_07792_R1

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
