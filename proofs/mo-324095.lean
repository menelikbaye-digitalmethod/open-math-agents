import OMAStatements.S_mo_324095
import Mathlib

-- Problem: Convergence of a certain sum (MathOverflow 324095), part i)
-- Credit: @yhay81
-- Fix e0 = c/2. The terms e0^k g_k are uniformly bounded by some U on [0,1] (the tail by
-- uniform convergence, the first ones by compactness). For d <= e0/2 every partial sum of
-- the d-series differs from g_0 by at most 2 U d / e0, hence so does s(d).

namespace OMA.P324095

open Filter Set Topology

theorem bound_terms (g : ℕ → ℝ → ℝ) (e : ℝ) (S : ℝ → ℝ)
    (hg : ∀ k, ContinuousOn (g k) (Icc 0 1))
    (hu : TendstoUniformlyOn (fun (i : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (i + 1), e ^ k * g k x)
      S atTop (Icc 0 1)) :
    ∃ U : ℝ, 0 < U ∧ ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, |e ^ k * g k x| ≤ U := by
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu (1 / 2) (by norm_num))
  have hb : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, |e ^ k * g k x| ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := (isCompact_Icc).exists_bound_of_continuousOn
      ((continuousOn_const.mul (hg k)) : ContinuousOn (fun x => e ^ k * g k x) (Icc 0 1))
    exact ⟨max M 0, le_max_right _ _, fun x hx => by
      have := hM x hx; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)⟩
  choose M hM0 hM using hb
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), M k, by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), M k := Finset.sum_nonneg (fun k _ => hM0 k)
    linarith, fun k x hx => ?_⟩
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), M k := Finset.sum_nonneg (fun k _ => hM0 k)
  by_cases hk : k ≤ N
  · have : M k ≤ ∑ k ∈ Finset.range (N + 1), M k :=
      Finset.single_le_sum (fun k _ => hM0 k) (Finset.mem_range.2 (by omega))
    have := hM k x hx
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := hN (j + 1) (by omega) x hx
    have h2 := hN j (by omega) x hx
    rw [Finset.sum_range_succ] at h1
    rw [Real.dist_eq] at h1 h2
    have := abs_sub_lt_iff.1 h1
    have := abs_sub_lt_iff.1 h2
    rw [abs_le]
    constructor <;> linarith

theorem sol :
    ∀ (g : ℕ → ℝ → ℝ) (c : ℝ) (s : ℝ → ℝ → ℝ),
      (∀ k, ContDiffOn ℝ 1 (g k) (Icc 0 1)) → 0 < c →
      (∀ ε ∈ Ioo 0 c,
        TendstoUniformlyOn (fun (i : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (i + 1), ε ^ k * g k x)
          (s ε) atTop (Icc 0 1) ∧ ContDiffOn ℝ 1 (s ε) (Icc 0 1)) →
      TendstoUniformlyOn s (g 0) (nhdsWithin 0 (Ioi 0)) (Icc 0 1) := by
  intro g c s hg hc hs
  set e := c / 2 with he
  have he0 : 0 < e := by positivity
  have hmem : e ∈ Ioo 0 c := ⟨he0, by linarith⟩
  obtain ⟨U, hU0, hU⟩ := bound_terms g e (s e) (fun k => (hg k).continuousOn) (hs e hmem).1
  -- the main estimate
  have key : ∀ d, 0 < d → d ≤ e / 2 → ∀ x ∈ Icc (0 : ℝ) 1, |s d x - g 0 x| ≤ 2 * U * d / e := by
    intro d hd0 hde x hx
    have hdmem : d ∈ Ioo 0 c := ⟨hd0, by linarith⟩
    have hlim := ((hs d hdmem).1).tendsto_at hx
    have hpart : ∀ i : ℕ,
        |∑ k ∈ Finset.range (i + 1), d ^ k * g k x - g 0 x| ≤ 2 * U * d / e := by
      intro i
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, add_sub_cancel_right]
      set r := d / e with hr
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ he0]; linarith
      have hterm : ∀ k ∈ Finset.range i, |d ^ (k + 1) * g (k + 1) x| ≤ r * (1 / 2) ^ k * U := by
        intro k _
        have hdk : d ^ (k + 1) = r ^ (k + 1) * e ^ (k + 1) := by
          rw [← mul_pow, hr, div_mul_cancel₀ _ he0.ne']
        rw [hdk, mul_assoc, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
        have h1 := hU (k + 1) x hx
        have h2 : r ^ (k + 1) ≤ r * (1 / 2) ^ k := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr1 k) hr0
        calc r ^ (k + 1) * |e ^ (k + 1) * g (k + 1) x| ≤ r ^ (k + 1) * U :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)
          _ ≤ r * (1 / 2) ^ k * U := mul_le_mul_of_nonneg_right h2 hU0.le
      calc |∑ k ∈ Finset.range i, d ^ (k + 1) * g (k + 1) x|
          ≤ ∑ k ∈ Finset.range i, |d ^ (k + 1) * g (k + 1) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range i, r * (1 / 2) ^ k * U := Finset.sum_le_sum hterm
        _ = r * U * ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ r * U * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le i) (by positivity)
        _ = 2 * U * d / e := by rw [hr]; ring
    have hlim' : Tendsto (fun i : ℕ => ∑ k ∈ Finset.range (i + 1), d ^ k * g k x - g 0 x)
        atTop (𝓝 (s d x - g 0 x)) := hlim.sub_const _
    exact le_of_tendsto' (continuous_abs.tendsto _ |>.comp hlim') hpart
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hpos : 0 < min (e / 2) (η * e / (4 * U)) := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ d in nhdsWithin (0 : ℝ) (Ioi 0), d ∈ Ioo 0 (min (e / 2) (η * e / (4 * U))) :=
    Ioo_mem_nhdsGT hpos
  filter_upwards [hev] with d hd x hx
  have hd1 : d ≤ e / 2 := le_trans hd.2.le (min_le_left _ _)
  have hd2 : d < η * e / (4 * U) := lt_of_lt_of_le hd.2 (min_le_right _ _)
  have := key d hd.1 hd1 x hx
  rw [Real.dist_eq, abs_sub_comm]
  have h3 : 2 * U * d / e < η := by
    rw [div_lt_iff₀ he0]
    rw [lt_div_iff₀ (by positivity)] at hd2
    nlinarith
  linarith

end OMA.P324095

theorem OMA.solution : type_of% @OMA.S_mo_324095.main := OMA.P324095.sol
