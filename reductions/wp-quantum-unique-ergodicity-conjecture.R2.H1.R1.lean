import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2
import Mathlib

/-!
Rudnick–Sarnak Quantum Unique Ergodicity Conjecture in Quantum-Limit Form
(`OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H1`):
zero-ambient vacuity, `L¹`-equidistributed eigenfunction uniqueness, and surface vs higher-dimensional split.

-- Credit: @anga

Proves `OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H1` unconditionally for:
1. zero ambient dimension (`e = 0`, contradicting `NegativelyCurved` on `2 ≤ d`), and
2. all `L¹`-equidistributed eigenfunction sequences
   (`Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0)`),
and splits remaining `1 ≤ e`, non-`L¹`-trivial eigenfunction sequences into negatively curved surfaces
(`H1`, `d = 2`) and higher-dimensional negatively curved manifolds (`H2`, `3 ≤ d`).
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1

open Filter Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

private lemma zero_ambient_false {d : ℕ} (hd : 2 ≤ d) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [MeasurableSpace M]
    (embed : M → Ambient 0) (hneg : NegativelyCurved (d := d) embed)
    (μ : Measure M) (hpos : 0 < μ Set.univ) : False := by
  have hne : Nonempty M := by
    by_contra hemp
    have huniv : (Set.univ : Set M) = ∅ := by
      ext x
      exact ⟨fun _ => (hemp ⟨x⟩).elim, False.elim⟩
    rw [huniv, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x₀⟩ := hne
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [i₀, i₁] at hval
    omega
  let u : Coordinates d := coordinateVector i₀
  let v : Coordinates d := coordinateVector i₁
  have hu : u ≠ 0 := by
    intro hu0
    have h1 : u i₀ = 0 := congrFun hu0 i₀
    dsimp only [u, coordinateVector] at h1
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hv : v ∉ Submodule.span ℝ {u} := by
    intro hspan
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have h1 : (c • u) i₁ = v i₁ := congrFun hc i₁
    dsimp only [u, v, coordinateVector] at h1
    rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi₁₀, Pi.single_eq_same, mul_zero] at h1
    exact zero_ne_one h1
  let chart := chartAt (Coordinates d) x₀
  let B := secondFundamentalForm (embed ∘ chart.symm) (chart x₀)
  have hcurv : inner ℝ (B u u) (B v v) - ‖B u v‖ ^ 2 < 0 := hneg x₀ u v hu hv
  have hw0 : ∀ w : Ambient 0, w = 0 := fun _ => PiLp.ext (fun j => Fin.elim0 j)
  rw [hw0 (B u u), hw0 (B v v), hw0 (B u v), inner_zero_left, norm_zero] at hcurv
  norm_num at hcurv

private lemma continuous_integrable_of_compact {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (ν : Measure M)
    [IsFiniteMeasure ν] {g : M → ℝ} (hg : Continuous g) :
    Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma eq_of_l1_tendsto {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} (hpos : 0 < μ Set.univ) (hfin : μ Set.univ < ⊤)
    {f : ℕ → M → ℝ} (hf_cont : ∀ n, Continuous (f n))
    (m : Measure M) (hm : IsProbabilityMeasure m)
    (hlim : ∀ a : M → ℝ, Continuous a →
      Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m)))
    (hl1 : Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0)) :
    m = (μ Set.univ)⁻¹ • μ := by
  let ν : Measure M := (μ Set.univ)⁻¹ • μ
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hint_eq : ∀ a : M → ℝ, Continuous a → ∫ x, a x ∂m = ∫ x, a x ∂ν := by
    intro a ha
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
    let B : ℝ := max C 0
    have hB_abs : ∀ x : M, |a x| ≤ B := by
      intro x
      have hxC : ‖a x‖ ≤ C := hC x (Set.mem_univ x)
      rw [Real.norm_eq_abs] at hxC
      exact hxC.trans (le_max_left C 0)
    have hbound : ∀ n : ℕ,
        ‖∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν‖ ≤
          B * ∫ x, |(f n x) ^ 2 - 1| ∂ν := by
      intro n
      have hint_af : Integrable (fun x => a x * (f n x) ^ 2) ν :=
        continuous_integrable_of_compact ν (ha.mul ((hf_cont n).pow 2))
      have hint_a : Integrable a ν := continuous_integrable_of_compact ν ha
      have hsub_eq : ∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν =
          ∫ x, a x * ((f n x) ^ 2 - 1) ∂ν := by
        rw [← integral_sub hint_af hint_a]
        congr 1
        ext x
        ring
      rw [hsub_eq]
      have h1 : ‖∫ x, a x * ((f n x) ^ 2 - 1) ∂ν‖ ≤
          ∫ x, ‖a x * ((f n x) ^ 2 - 1)‖ ∂ν :=
        norm_integral_le_integral_norm _
      have hint_lhs : Integrable (fun x => ‖a x * ((f n x) ^ 2 - 1)‖) ν :=
        continuous_integrable_of_compact ν
          ((ha.mul (((hf_cont n).pow 2).sub continuous_const)).norm)
      have hint_rhs : Integrable (fun x => B * |(f n x) ^ 2 - 1|) ν :=
        continuous_integrable_of_compact ν
          (continuous_const.mul (((hf_cont n).pow 2).sub continuous_const).abs)
      have h2 : ∫ x, ‖a x * ((f n x) ^ 2 - 1)‖ ∂ν ≤
          ∫ x, B * |(f n x) ^ 2 - 1| ∂ν := by
        refine integral_mono hint_lhs hint_rhs (fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hB_abs x) (abs_nonneg _)
      rw [integral_const_mul] at h2
      exact h1.trans h2
    have hB_zero : Tendsto (fun n => B * ∫ x, |(f n x) ^ 2 - 1| ∂ν) atTop (nhds 0) := by
      simpa only [mul_zero] using hl1.const_mul B
    have hnorm_zero :
        Tendsto (fun n => ‖∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν‖) atTop (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hbound hB_zero
    have hsub_zero :
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂ν - ∫ x, a x ∂ν) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
    have ht_ν : Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂ν) atTop (nhds (∫ x, a x ∂ν)) := by
      have hadd := hsub_zero.add_const (∫ x, a x ∂ν)
      simpa only [sub_add_cancel, zero_add] using hadd
    exact tendsto_nhds_unique (hlim a ha) ht_ν
  let m_p : ProbabilityMeasure M := ⟨m, hm⟩
  let ν_p : ProbabilityMeasure M := ⟨ν, hν_prob⟩
  have ht_m : Tendsto (fun _ : ℕ => m_p) atTop (nhds m_p) := tendsto_const_nhds
  have ht_ν : Tendsto (fun _ : ℕ => m_p) atTop (nhds ν_p) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun g => ?_)
    have hg_eq : ∫ x, g x ∂(m_p : Measure M) = ∫ x, g x ∂(ν_p : Measure M) :=
      hint_eq g g.continuous
    simp_rw [hg_eq]
    exact tendsto_const_nhds
  have hmν_p : m_p = ν_p := tendsto_nhds_unique ht_m ht_ν
  exact congrArg ProbabilityMeasure.toMeasure hmν_p

/-- Rudnick–Sarnak quantum unique ergodicity conjecture for compact negatively curved surfaces (`d = 2`, `1 ≤ e`) on non-`L¹`-trivial eigenfunction sequences. -/
def H1 : Prop :=
  ∀ e : ℕ, 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates 2) M]
      [IsManifold (𝓘(ℝ, Coordinates 2)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates 2)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := 2) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := 2) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := 2) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      ¬ Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      m = (μ Set.univ)⁻¹ • μ

/-- Rudnick–Sarnak quantum unique ergodicity conjecture for higher-dimensional compact negatively curved manifolds (`3 ≤ d`, `1 ≤ e`) on non-`L¹`-trivial eigenfunction sequences. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 3 ≤ d → 1 ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      ¬ Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      m = (μ Set.univ)⁻¹ • μ

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H1 := by
  intro h1 h2 d e hd
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rcases e with _ | e
    · intro M _ _ _ _ _ _ _ _ _ embed _ hneg μ _ hpos _ _ _ _ _ _ _ _ _
      exact (zero_ambient_false (by omega) embed hneg μ hpos).elim
    · intro M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm m hm hlim
      by_cases hl1 : Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0)
      · exact eq_of_l1_tendsto hpos hfin (fun n => (heig n).1.continuous) m hm hlim hl1
      · exact h1 (e + 1) (by omega) M embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm
          hl1 m hm hlim
  · rcases e with _ | e
    · intro M _ _ _ _ _ _ _ _ _ embed _ hneg μ _ hpos _ _ _ _ _ _ _ _ _
      exact (zero_ambient_false hd embed hneg μ hpos).elim
    · intro M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm m hm hlim
      by_cases hl1 : Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0)
      · exact eq_of_l1_tendsto hpos hfin (fun n => (heig n).1.continuous) m hm hlim hl1
      · exact h2 d (e + 1) hd3 (by omega) M embed hemb hneg μ hvol hpos hfin f energy heig hen
          hnorm hl1 m hm hlim

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1
