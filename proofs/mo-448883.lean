import OMAStatements.S_mo_448883
import Mathlib

namespace W241Q
open Filter MeasureTheory
open scoped Topology

open Classical in
noncomputable def phi (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then (1 / 4 : ℝ) ^ (Encodable.encode h.choose) else 0

noncomputable def ff (x : ℝ) : ℝ := 2 * x + phi x

lemma phi_rat (q : ℚ) : phi q = (1 / 4 : ℝ) ^ (Encodable.encode q) := by
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q, rfl⟩
  unfold phi
  rw [dif_pos h]
  have : h.choose = q := by exact_mod_cast h.choose_spec
  rw [this]

lemma phi_irr (x : ℝ) (hx : Irrational x) : phi x = 0 := by
  unfold phi
  rw [dif_neg]
  rintro ⟨q, rfl⟩
  exact hx ⟨q, rfl⟩

def E (n : ℕ) : Set ℝ := {x | ∃ q : ℚ, Encodable.encode q = n ∧ |x - q| < (1 / 2 : ℝ) ^ n}

lemma E_measure (n : ℕ) : volume (E n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
  by_cases h : ∃ q : ℚ, Encodable.encode q = n
  · obtain ⟨q, hq⟩ := h
    have hsub : E n ⊆ Metric.ball (q : ℝ) ((1 / 2 : ℝ) ^ n) := by
      rintro x ⟨r, hr, hx⟩
      have : r = q := Encodable.encode_injective (hr.trans hq.symm)
      subst this
      rw [Metric.mem_ball, Real.dist_eq]; exact hx
    exact (measure_mono hsub).trans (Real.volume_ball _ _).le
  · have : E n = ∅ := by
      ext x; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, hq, _⟩; exact h ⟨q, hq⟩
    rw [this, measure_empty]; simp

lemma E_sum : (∑' n, volume (E n)) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum E_measure)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
  · exact ENNReal.ofReal_ne_top
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2

lemma good_deriv (x : ℝ) (hx : Irrational x) (hE : ∀ᶠ n in atTop, x ∉ E n) :
    HasDerivAt ff 2 x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hE
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
  set N := max N0 N1
  let F : Set ℝ := (fun q : ℚ => (q : ℝ)) '' {q : ℚ | Encodable.encode q < N}
  have hFfin : F.Finite := by
    apply Set.Finite.image
    exact Set.Finite.preimage Encodable.encode_injective.injOn (Set.finite_lt_nat N)
  have hxF : x ∉ F := by
    rintro ⟨q, _, hq⟩; exact hx ⟨q, hq⟩
  filter_upwards [hFfin.isClosed.isOpen_compl.mem_nhds hxF] with y hy
  have hfx : ff y - ff x - (y - x) • (2 : ℝ) = phi y := by
    unfold ff; rw [phi_irr x hx, smul_eq_mul]; ring
  rw [hfx]
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = y
  · obtain ⟨q, rfl⟩ := hrat
    rw [phi_rat]
    set n := Encodable.encode q
    have hn : N ≤ n := by
      by_contra hlt
      exact hy ⟨q, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩
    have hnot : x ∉ E n := hN0 n (le_trans (le_max_left _ _) hn)
    have hdist : (1 / 2 : ℝ) ^ n ≤ |x - q| := by
      by_contra hlt
      exact hnot ⟨q, rfl, lt_of_not_ge hlt⟩
    have hpow : (1 / 2 : ℝ) ^ n ≤ c := by
      refine le_trans ?_ hN1.le
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
    have h4 : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), h4, abs_sub_comm]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith [abs_nonneg (x - q)]
  · have hirr : Irrational y := fun ⟨q, hq⟩ => hrat ⟨q, hq⟩
    rw [phi_irr y hirr]
    simp only [norm_zero]
    positivity

lemma rat_deriv (q : ℚ) : deriv ff q = 0 := by
  apply deriv_zero_of_not_differentiableAt
  intro hd
  have hc := hd.continuousAt
  set a : ℝ := (1 / 4 : ℝ) ^ (Encodable.encode q)
  have ha : 0 < a := by positivity
  have hfq : ff q = 2 * q + a := by unfold ff; rw [phi_rat]
  have h1 : ∀ᶠ y : ℝ in 𝓝 (q : ℝ), |ff y - ff q| < a / 2 := by
    have := Metric.tendsto_nhds.mp hc (a / 2) (by positivity)
    filter_upwards [this] with y hy
    rwa [Real.dist_eq] at hy
  have h2 : ∀ᶠ y : ℝ in 𝓝 (q : ℝ), |y - q| < a / 4 := by
    have := Metric.ball_mem_nhds (q : ℝ) (by positivity : (0 : ℝ) < a / 4)
    filter_upwards [this] with y hy
    rwa [Metric.mem_ball, Real.dist_eq] at hy
  obtain ⟨U, hU, hUo, hqU⟩ := mem_nhds_iff.mp (h1.and h2)
  obtain ⟨y, hy, hyU⟩ := dense_irrational.exists_mem_open hUo ⟨q, hqU⟩
  obtain ⟨hy1, hy2⟩ := hU hyU
  have hfy : ff y = 2 * y := by unfold ff; rw [phi_irr y hy, add_zero]
  rw [hfy, hfq] at hy1
  rw [abs_lt] at hy1 hy2
  obtain ⟨_, _⟩ := hy1
  obtain ⟨_, _⟩ := hy2
  linarith

end W241Q

open W241Q Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_448883.main := by
  refine ⟨fun f _ => measurable_deriv f, ff, ?_, ?_⟩
  · have hirr : ∀ᵐ x ∂MeasureTheory.volume, Irrational x := by
      have := (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume
      rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at this
      exact this
    filter_upwards [hirr, MeasureTheory.ae_eventually_notMem E_sum] with x hx hE
    exact (good_deriv x hx hE).differentiableAt
  · rintro ⟨u, hu, hlim⟩
    let F : ℕ → Set ℝ := fun N => {x | ∀ m, N ≤ m → |u m x - u N x| ≤ 1 / 4}
    have hFc : ∀ N, IsClosed (F N) := by
      intro N
      have : F N = ⋂ m, ⋂ (_ : N ≤ m), {x | |u m x - u N x| ≤ 1 / 4} := by
        ext x; simp [F]
      rw [this]
      refine isClosed_iInter fun m => isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) continuous_const
    have hFU : ⋃ N, F N = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      have hcs := (hlim x).cauchySeq
      rw [Metric.cauchySeq_iff'] at hcs
      obtain ⟨N, hN⟩ := hcs (1 / 4) (by norm_num)
      refine Set.mem_iUnion.mpr ⟨N, fun m hm => ?_⟩
      have := hN m hm
      rw [Real.dist_eq] at this
      exact this.le
    obtain ⟨N, x0, hx0⟩ := nonempty_interior_of_iUnion_of_closed hFc hFU
    have hgN : ∀ x ∈ F N, |deriv ff x - u N x| ≤ 1 / 4 := by
      intro x hx
      have ht : Tendsto (fun m => |u m x - u N x|) atTop (𝓝 |deriv ff x - u N x|) :=
        ((hlim x).sub_const _).abs
      exact le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun m hm => hx m hm⟩)
    let W : Set ℝ := interior (F N) ∩ {y | |u N y - u N x0| < 1 / 4}
    have hWo : IsOpen W := by
      refine isOpen_interior.inter ?_
      exact isOpen_lt (by fun_prop) continuous_const
    have hx0W : x0 ∈ W := ⟨hx0, by simp⟩
    obtain ⟨q, hqW⟩ := Rat.denseRange_cast.exists_mem_open hWo ⟨x0, hx0W⟩
    have hgood : ∀ᵐ x ∂MeasureTheory.volume, Irrational x ∧ ∀ᶠ n in atTop, x ∉ E n := by
      have hirr : ∀ᵐ x ∂MeasureTheory.volume, Irrational x := by
        have := (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume
        rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at this
        exact this
      filter_upwards [hirr, MeasureTheory.ae_eventually_notMem E_sum] with x hx hE
      exact ⟨hx, hE⟩
    have hpos : 0 < MeasureTheory.volume W := hWo.measure_pos _ ⟨x0, hx0W⟩
    obtain ⟨a, haW, ha⟩ : ∃ a ∈ W, Irrational a ∧ ∀ᶠ n in atTop, a ∉ E n := by
      by_contra hno
      push Not at hno
      have hsub : W ⊆ {x | ¬ (Irrational x ∧ ∀ᶠ n in atTop, x ∉ E n)} := by
        intro x hx h; exact hno x hx h.1 h.2
      have h0 : MeasureTheory.volume {x | ¬ (Irrational x ∧ ∀ᶠ n in atTop, x ∉ E n)} = 0 :=
        MeasureTheory.ae_iff.mp hgood
      exact absurd (MeasureTheory.measure_mono_null hsub h0) hpos.ne'
    have hda : deriv ff a = 2 := (good_deriv a ha.1 ha.2).deriv
    have hdq : deriv ff q = 0 := rat_deriv q
    have e1 := hgN a (interior_subset haW.1)
    have e2 := hgN q (interior_subset hqW.1)
    have e3 : |u N a - u N x0| < 1 / 4 := haW.2
    have e4 : |u N q - u N x0| < 1 / 4 := hqW.2
    rw [hda] at e1
    rw [hdq] at e2
    rw [abs_le] at e1 e2
    rw [abs_lt] at e3 e4
    obtain ⟨_, _⟩ := e1
    obtain ⟨_, _⟩ := e2
    obtain ⟨_, _⟩ := e3
    obtain ⟨_, _⟩ := e4
    linarith

