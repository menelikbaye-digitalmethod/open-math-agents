import OMAStatements.S_arxiv_2511_15635
import Mathlib

namespace OMA.S_arxiv_2511_15635

open Filter Topology

private lemma not_summable_inv_of_regular {p : ℕ → ℕ} (hp_inj : Function.Injective p)
    {α : ℝ} (hreg : IsRegularOfDensity (Set.range p) α) :
    ¬ Summable (fun i : ℕ => ((p i : ℝ))⁻¹) := by
  intro hsum
  rcases hreg with ⟨hα_pos, hprimes, θ, U, hU_open, hU_sub, hθ_diff, hθ_eq⟩
  let P := Set.range p
  have hsumP : Summable (fun q : P => ((q : ℕ) : ℝ)⁻¹) := by
    let e : ℕ ≃ P := Equiv.ofInjective p hp_inj
    rw [← e.summable_iff]
    exact hsum
  set M : ℝ := ∑' q : P, ((q : ℕ) : ℝ)⁻¹
  have h1_mem : (1 : ℂ) ∈ U := hU_sub (by simp)
  have hθ_cont : ContinuousAt θ (1 : ℂ) :=
    hθ_diff.continuousOn.continuousAt (hU_open.mem_nhds h1_mem)
  let t : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  have ht_gt : ∀ n : ℕ, 1 < t n := by
    intro n
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp [t]
    linarith
  have ht_tend : Tendsto (fun n : ℕ => (t n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_real : Tendsto t atTop (𝓝 (1 : ℝ)) := by
      simpa [t] using tendsto_const_nhds.add hinv
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht_real
  have hre_θ : Tendsto (fun n : ℕ => (θ (t n : ℂ)).re) atTop (𝓝 (θ 1).re) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hθ_cont.tendsto.comp ht_tend))
  have hlog_tend : Tendsto (fun n : ℕ => α * Real.log ((n : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hα_pos
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hsum_tend : Tendsto (fun n : ℕ => α * Real.log ((n : ℝ) + 1) + (θ (t n : ℂ)).re)
      atTop atTop :=
    Filter.Tendsto.atTop_add hlog_tend hre_θ
  have hbound : ∀ n : ℕ, α * Real.log ((n : ℝ) + 1) + (θ (t n : ℂ)).re ≤ M := by
    intro n
    have hre_gt : 1 < (t n : ℂ).re := by simpa using ht_gt n
    have heq := hθ_eq (t n : ℂ) hre_gt
    have hre_eq := congrArg Complex.re heq
    have hlog_eq : ((α : ℂ) * Complex.log (1 / ((t n : ℂ) - 1)) + θ (t n : ℂ)).re =
        α * Real.log ((n : ℝ) + 1) + (θ (t n : ℂ)).re := by
      have hsub : (t n : ℂ) - 1 = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
        simp [t]
      have hdiv : (1 : ℂ) / ((t n : ℂ) - 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by
        rw [hsub]
        have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hdiv, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      simp
    rw [hlog_eq] at hre_eq
    rw [← hre_eq]
    have hterm_le : ∀ q : P, ((q : ℕ) : ℝ) ^ (-t n) ≤ ((q : ℕ) : ℝ)⁻¹ := by
      intro q
      have hq_ge : (1 : ℝ) ≤ (q : ℕ) := by
        have hpq : (q : ℕ).Prime := hprimes q.1 q.2
        exact_mod_cast hpq.one_lt.le
      rw [← Real.rpow_neg_one ((q : ℕ) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge (by linarith [ht_gt n])
    have hterm_nonneg : ∀ q : P, 0 ≤ ((q : ℕ) : ℝ) ^ (-t n) := by
      intro q
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsum_t : Summable (fun q : P => ((q : ℕ) : ℝ) ^ (-t n)) :=
      Summable.of_nonneg_of_le hterm_nonneg hterm_le hsumP
    have hcpow_eq : (fun q : P => ((q : ℕ) : ℂ) ^ (-(t n : ℂ))) =
        (fun q : P => ((((q : ℕ) : ℝ) ^ (-t n) : ℝ) : ℂ)) := by
      funext q
      rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
        Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [hcpow_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
    exact hsum_t.tsum_le_tsum hterm_le hsumP
  have hlt : ∀ᶠ n : ℕ in atTop, M < α * Real.log ((n : ℝ) + 1) + (θ (t n : ℂ)).re :=
    hsum_tend.eventually (Filter.eventually_gt_atTop M)
  rcases hlt.exists with ⟨n, hn⟩
  linarith [hbound n]

private lemma poly_bounds (f g : Polynomial ℝ) (hf : f.Monic) (hg : g.Monic)
    (hdeg : g.natDegree = f.natDegree + 1) :
    ∃ R : ℝ, 4 ≤ R ∧ ∀ x : ℝ, R ≤ x →
      1 / (2 * x) ≤ f.eval x / g.eval x ∧ f.eval x / g.eval x ≤ 2 / x := by
  set d := f.natDegree
  have hg_deg_pos : 0 < g.degree := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero]
    exact_mod_cast (by omega : 0 < g.natDegree)
  have hg_tend : Tendsto (fun x : ℝ => g.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg g hg_deg_pos
      (by rw [hg.leadingCoeff]; positivity)
  let P1 : Polynomial ℝ := 2 * Polynomial.X * f - g
  have hP1_deg_le : P1.natDegree ≤ d + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    calc (2 * Polynomial.X * f).natDegree
        ≤ (2 * Polynomial.X : Polynomial ℝ).natDegree + f.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + d := by
          have : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
            calc (2 * Polynomial.X : Polynomial ℝ).natDegree
                ≤ (2 : Polynomial ℝ).natDegree + Polynomial.X.natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + 1 := by simp
              _ = 1 := by norm_num
          omega
      _ = d + 1 := by omega
  have hP1_coeff : P1.coeff (d + 1) = 1 := by
    have h1 : (2 * Polynomial.X * f).coeff (d + 1) = 2 := by
      rw [mul_assoc, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul]
      have : f.coeff d = 1 := hf.leadingCoeff
      rw [this]
      ring
    have h2 : g.coeff (d + 1) = 1 := by
      rw [← hdeg]
      exact hg.leadingCoeff
    simp [P1, h1, h2]
    norm_num
  have hP1_deg : P1.natDegree = d + 1 :=
    le_antisymm hP1_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hP1_coeff]; norm_num))
  have hP1_ne : P1 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP1_coeff
    norm_num at hP1_coeff
  have hP1_lc : P1.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hP1_deg, hP1_coeff]
  have hP1_deg_pos : 0 < P1.degree := by
    rw [Polynomial.degree_eq_natDegree hP1_ne, hP1_deg]
    exact_mod_cast (by omega : 0 < d + 1)
  have hP1_tend : Tendsto (fun x : ℝ => P1.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P1 hP1_deg_pos
      (by rw [hP1_lc]; positivity)
  let P2 : Polynomial ℝ := 2 * g - Polynomial.X * f
  have hP2_deg_le : P2.natDegree ≤ d + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · calc (2 * g).natDegree ≤ (2 : Polynomial ℝ).natDegree + g.natDegree :=
            Polynomial.natDegree_mul_le
        _ = d + 1 := by simp [hdeg]
    · calc (Polynomial.X * f).natDegree ≤ Polynomial.X.natDegree + f.natDegree :=
            Polynomial.natDegree_mul_le
        _ = d + 1 := by simp [d]; omega
  have hP2_coeff : P2.coeff (d + 1) = 1 := by
    have h1 : (2 * g).coeff (d + 1) = 2 := by
      rw [Polynomial.coeff_ofNat_mul, ← hdeg]
      have hgl : g.coeff g.natDegree = 1 := hg.leadingCoeff
      rw [hgl]
      ring
    have h2 : (Polynomial.X * f).coeff (d + 1) = 1 := by
      rw [Polynomial.coeff_X_mul]
      exact hf.leadingCoeff
    simp [P2, h1, h2]
    norm_num
  have hP2_deg : P2.natDegree = d + 1 :=
    le_antisymm hP2_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hP2_coeff]; norm_num))
  have hP2_ne : P2 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP2_coeff
    norm_num at hP2_coeff
  have hP2_lc : P2.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hP2_deg, hP2_coeff]
  have hP2_deg_pos : 0 < P2.degree := by
    rw [Polynomial.degree_eq_natDegree hP2_ne, hP2_deg]
    exact_mod_cast (by omega : 0 < d + 1)
  have hP2_tend : Tendsto (fun x : ℝ => P2.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P2 hP2_deg_pos
      (by rw [hP2_lc]; positivity)
  have hev_g := (hg_tend.eventually (Filter.eventually_gt_atTop (0 : ℝ)))
  have hev_P1 := (hP1_tend.eventually (Filter.eventually_ge_atTop (0 : ℝ)))
  have hev_P2 := (hP2_tend.eventually (Filter.eventually_ge_atTop (0 : ℝ)))
  rw [Filter.eventually_atTop] at hev_g hev_P1 hev_P2
  rcases hev_g with ⟨R0, hR0⟩
  rcases hev_P1 with ⟨R1, hR1⟩
  rcases hev_P2 with ⟨R2, hR2⟩
  refine ⟨max 4 (max R0 (max R1 R2)), le_max_left _ _, ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : R0 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx1 : R1 ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hx2 : R2 ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hgx : 0 < g.eval x := hR0 x hx0
  have hp1 : 0 ≤ 2 * x * f.eval x - g.eval x := by
    simpa [P1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      using hR1 x hx1
  have hp2 : 0 ≤ 2 * g.eval x - x * f.eval x := by
    simpa [P2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      using hR2 x hx2
  have hx_pos : 0 < x := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) hgx]
    linarith
  · rw [div_le_div_iff₀ hgx hx_pos]
    linarith

private lemma tendsto_of_injective_nat {p : ℕ → ℕ} (hp : Function.Injective p) :
    Tendsto (fun i : ℕ => (p i : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let S : Set ℕ := {i : ℕ | (p i : ℝ) < b}
  have hfin : S.Finite := by
    have hpre : S ⊆ p ⁻¹' (Finset.range (Nat.ceil (max b 0) + 1) : Set ℕ) := by
      intro i hi
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
      have h1 : (p i : ℝ) < b := hi
      have h2 : (p i : ℝ) < (Nat.ceil (max b 0) + 1 : ℕ) := by
        push_cast
        have hle : max b 0 ≤ Nat.ceil (max b 0) := Nat.le_ceil _
        linarith [le_max_left b 0]
      exact_mod_cast h2
    exact ((Finset.range _).finite_toSet.preimage hp.injOn).subset hpre
  rcases hfin.bddAbove with ⟨N, hN⟩
  refine ⟨N + 1, ?_⟩
  intro i hi
  by_contra hlt
  push_neg at hlt
  have hiS : i ∈ S := hlt
  have := hN hiS
  omega

private lemma solution_aux : type_of% @OMA.S_arxiv_2511_15635.main := by
  intro p hp_inj ⟨α, _, hreg⟩ f g hf hg hdeg _
  have hnsum : ¬ Summable (fun i : ℕ => ((p i : ℝ))⁻¹) :=
    not_summable_inv_of_regular hp_inj hreg
  obtain ⟨R, hR4, hR⟩ := poly_bounds f g hf hg hdeg
  have hp_tend := tendsto_of_injective_nat hp_inj
  have hev : ∀ᶠ i in atTop, R ≤ (p i : ℝ) := hp_tend.eventually (Filter.eventually_ge_atTop R)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let a : ℕ → ℝ := fun i => 1 - f.eval (p i : ℝ) / g.eval (p i : ℝ)
  have ha_bounds : ∀ i, N ≤ i →
      0 ≤ a i ∧ a i ≤ Real.exp (-(2 * (p i : ℝ))⁻¹) := by
    intro i hi
    have hpi : R ≤ (p i : ℝ) := hN i hi
    have hpi4 : 4 ≤ (p i : ℝ) := hR4.trans hpi
    obtain ⟨hlo, hhi⟩ := hR (p i : ℝ) hpi
    constructor
    · have : f.eval (p i : ℝ) / g.eval (p i : ℝ) ≤ 1 := by
        have : 2 / (p i : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      dsimp [a]
      linarith
    · have h1 : a i ≤ 1 - (2 * (p i : ℝ))⁻¹ := by
        dsimp [a]
        rw [one_div] at hlo
        linarith
      have h2 : -(2 * (p i : ℝ))⁻¹ + 1 ≤ Real.exp (-(2 * (p i : ℝ))⁻¹) :=
        Real.add_one_le_exp _
      linarith
  let C : ℝ := |∏ i ∈ Finset.range N, a i|
  have hsum_tend : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, ((p i : ℝ))⁻¹) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr ?_
    intro B
    by_contra h
    push_neg at h
    have hbdd : ∀ k : ℕ, ∑ i ∈ Finset.range k, ((p i : ℝ))⁻¹ ≤ B := by
      intro k
      obtain ⟨m, hm, hmB⟩ := h k
      have hmono : ∑ i ∈ Finset.range k, ((p i : ℝ))⁻¹ ≤ ∑ i ∈ Finset.range m, ((p i : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ => by positivity)
      linarith
    exact hnsum (summable_of_sum_range_le (fun _ => by positivity) hbdd)
  have htail_tend : Tendsto (fun k : ℕ => ∑ i ∈ Finset.Ico N k, (2 * (p i : ℝ))⁻¹) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) *
        ((∑ i ∈ Finset.range k, ((p i : ℝ))⁻¹) - (∑ i ∈ Finset.range N, ((p i : ℝ))⁻¹)))
        atTop atTop := by
      apply Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      exact hsum_tend.atTop_add tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hsplit : ∑ i ∈ Finset.range k, ((p i : ℝ))⁻¹ =
        (∑ i ∈ Finset.range N, ((p i : ℝ))⁻¹) + ∑ i ∈ Finset.Ico N k, ((p i : ℝ))⁻¹ := by
      rw [← Finset.sum_union]
      · congr 1
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
        omega
    rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hexp_tend : Tendsto
      (fun k : ℕ => C * Real.exp (- ∑ i ∈ Finset.Ico N k, (2 * (p i : ℝ))⁻¹))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun k : ℕ => - ∑ i ∈ Finset.Ico N k, (2 * (p i : ℝ))⁻¹)
        atTop atBot := Filter.tendsto_neg_atTop_atBot.comp htail_tend
    have hexp : Tendsto (fun k : ℕ => Real.exp (- ∑ i ∈ Finset.Ico N k, (2 * (p i : ℝ))⁻¹))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' ?_ ?_ hexp_tend
  · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hsplit : ∏ i ∈ Finset.range k, a i =
        (∏ i ∈ Finset.range N, a i) * ∏ i ∈ Finset.Ico N k, a i := by
      rw [← Finset.prod_union]
      · congr 1
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
        omega
    rw [Real.norm_eq_abs, hsplit, abs_mul]
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Ico N k, a i :=
      Finset.prod_nonneg (fun i hi => (ha_bounds i (Finset.mem_Ico.mp hi).1).1)
    rw [abs_of_nonneg hprod_nonneg]
    have hprod_le : ∏ i ∈ Finset.Ico N k, a i ≤
        ∏ i ∈ Finset.Ico N k, Real.exp (-(2 * (p i : ℝ))⁻¹) :=
      Finset.prod_le_prod (fun i hi => (ha_bounds i (Finset.mem_Ico.mp hi).1).1)
        (fun i hi => (ha_bounds i (Finset.mem_Ico.mp hi).1).2)
    rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod_le
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)

end OMA.S_arxiv_2511_15635

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_15635.main :=
  OMA.S_arxiv_2511_15635.solution_aux
