import OMAStatements.S_mo_124509

open OMA.S_mo_124509 MeasureTheory
open scoped BigOperators

namespace NegativeTotalCostProof

private theorem randomized_admissible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : AEMeasurable A μ)
    (hbound : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc 0 (1 / 2)) :
    Admissible (fun _ => ∫ ω, A ω ∂μ) (fun _ => ∫ ω, A ω ^ 2 ∂μ) := by
  intro n
  have hLp : MemLp A 2 μ := memLp_of_bounded hbound hA.aestronglyMeasurable 2
  have hA_int : Integrable A μ := hLp.integrable one_le_two
  have hsquare_int : Integrable (fun ω => A ω ^ 2) μ := hLp.integrable_sq
  have hadd_bound : ∀ᵐ ω ∂μ, A ω + A ω ^ 2 ≤ (1 : ℝ) := by
    filter_upwards [hbound] with ω hω
    exact by nlinarith [hω.1, hω.2, mul_nonneg hω.1 (sub_nonneg.mpr hω.2)]
  have htotal := integral_mono_ae (hA_int.add hsquare_int) (integrable_const (1 : ℝ)) hadd_bound
  have hvariance := ProbabilityTheory.variance_nonneg A μ
  rw [ProbabilityTheory.variance_eq_sub hLp] at hvariance
  refine ⟨integral_nonneg_of_ae (hbound.mono fun _ hω => hω.1),
    integral_nonneg fun _ => sq_nonneg _, ?_, sub_nonneg.mp hvariance⟩
  change (∫ ω, A ω + A ω ^ 2 ∂μ) ≤ ∫ _, (1 : ℝ) ∂μ at htotal
  rw [integral_add hA_int hsquare_int] at htotal
  simpa using htotal

private theorem alive_nonneg {p q : ℕ → ℝ} (h : Admissible p q) (n : ℕ) :
    0 ≤ alive p q n := by
  induction n with
  | zero => simp [alive]
  | succ n ih =>
    have hstay : 0 ≤ 1 - p n - q n := by linarith [(h n).2.2.1]
    exact mul_nonneg ih hstay

private theorem mass_balance (p q : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (goodMass p q j + badMass p q j)) + alive p q n = 1 := by
  induction n with
  | zero => simp [alive]
  | succ n ih =>
    rw [Finset.sum_range_succ, alive]
    simp only [goodMass, badMass] at ih ⊢
    linarith only [ih, show
      (alive p q n * p n + alive p q n * q n) +
        alive p q n * (1 - p n - q n) = alive p q n by ring]

private theorem strictly_under_one (p q : ℕ → ℝ) (h : Admissible p q) :
    Summable (goodMass p q) ∧ success p q < 1 := by
  have good_nonneg (n : ℕ) : 0 ≤ goodMass p q n :=
    mul_nonneg (alive_nonneg h n) (h n).1
  have bad_nonneg (n : ℕ) : 0 ≤ badMass p q n :=
    mul_nonneg (alive_nonneg h n) (h n).2.1
  have total_bound (n : ℕ) :
      (∑ j ∈ Finset.range n, (goodMass p q j + badMass p q j)) ≤ 1 := by
    linarith only [mass_balance p q n, alive_nonneg h n]
  have hg : Summable (goodMass p q) := summable_of_sum_range_le good_nonneg fun n =>
    (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (bad_nonneg j)).trans (total_bound n)
  have hb : Summable (badMass p q) := summable_of_sum_range_le bad_nonneg fun n =>
    (Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (good_nonneg j)).trans (total_bound n)
  refine ⟨hg, ?_⟩
  by_cases hgood : ∃ n, 0 < goodMass p q n
  · obtain ⟨n, hn⟩ := hgood
    have hap : 0 < alive p q n ∧ 0 < p n := by
      rcases mul_pos_iff.mp hn with hp | hp
      · exact hp
      · exact (not_lt_of_ge (h n).1 hp.2).elim
    have hq : 0 < q n := (pow_pos hap.2 2).trans_le (h n).2.2.2
    have hbad : 0 < badMass p q n := mul_pos hap.1 hq
    have hbadtotal : 0 < ∑' j, badMass p q j := hbad.trans_le (hb.le_tsum n fun j _ => bad_nonneg j)
    have hsum := Real.tsum_le_of_sum_range_le
      (fun j => add_nonneg (good_nonneg j) (bad_nonneg j)) total_bound
    rw [hg.tsum_add hb] at hsum
    unfold success
    linarith only [hsum, hbadtotal]
  · have hz (n : ℕ) : goodMass p q n = 0 :=
      le_antisymm (le_of_not_gt fun hn => hgood ⟨n, hn⟩) (good_nonneg n)
    simp [success, hz]

private theorem stationary_admissible (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    Admissible (fun _ => a) (fun _ => a ^ 2) := by
  intro n
  exact ⟨ha, sq_nonneg a, by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')], le_rfl⟩

private theorem stationary_formula (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    stationarySuccess a = 1 / (1 + a) := by
  let r : ℝ := 1 - a - a ^ 2
  have hr : 0 ≤ r := by
    dsimp [r]
    linarith only [(stationary_admissible a ha.le ha' 0).2.2.1]
  have hr' : r < 1 := by dsimp [r]; nlinarith [sq_nonneg a]
  have hmass (n : ℕ) :
      alive (fun _ => a) (fun _ => a ^ 2) n = r ^ n := by
    induction n with
    | zero => simp [alive]
    | succ n ih =>
      change alive (fun _ => a) (fun _ => a ^ 2) n * r = r ^ (n + 1)
      rw [ih, pow_succ]
  simp only [stationarySuccess, success, goodMass, hmass, tsum_mul_right,
    tsum_geometric_of_lt_one hr hr']
  have hleft : 1 - r ≠ 0 := sub_ne_zero.mpr hr'.ne'
  have hright : 1 + a ≠ 0 := by linarith
  field_simp [hleft, hright]
  dsimp [r]
  ring

private theorem stationary_approximation (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 - ε < stationarySuccess a := by
  let a := min (ε / 2) (1 / 2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have ha' : a ≤ 1 / 2 := min_le_right _ _
  have haε : a < ε := (min_le_left _ _).trans_lt (by linarith)
  have ha1 : 0 < 1 + a := by linarith
  refine ⟨a, ha, ha', ?_⟩
  rw [stationary_formula a ha ha']
  calc
    1 - ε < 1 - a := sub_lt_sub_left haε 1
    _ ≤ 1 / (1 + a) := (le_div_iff₀ ha1).mpr (by nlinarith [sq_nonneg a])

private theorem supremum_one :
    IsLUB {s : ℝ | ∃ p q : ℕ → ℝ, Admissible p q ∧ success p q = s} 1 := by
  constructor
  · rintro s ⟨p, q, h, rfl⟩
    exact (strictly_under_one p q h).2.le
  · intro b hb
    by_contra! h
    obtain ⟨a, ha, ha', hsep⟩ := stationary_approximation (1 - b) (by linarith)
    have hb' : stationarySuccess a ≤ b :=
      hb ⟨_, _, stationary_admissible a ha.le ha', rfl⟩
    linarith only [hsep, hb']

private theorem stationary_zero : stationarySuccess 0 = 0 := by
  simp [stationarySuccess, success, goodMass]

private theorem bellman_greedy (a : ℝ) :
    bellmanAtOptimum a ≤ 1 ∧ (bellmanAtOptimum a = 1 ↔ a = 0) := by
  have h : bellmanAtOptimum a = 1 - a ^ 2 := by unfold bellmanAtOptimum; ring
  rw [h]
  constructor
  · nlinarith [sq_nonneg a]
  · constructor
    · intro ha
      have hz : a ^ 2 = 0 := by linarith
      by_contra hne
      exact (pow_ne_zero 2 hne) hz
    · rintro rfl
      norm_num

theorem solution : type_of% @OMA.S_mo_124509.main :=
  ⟨randomized_admissible, strictly_under_one, stationary_admissible, stationary_formula,
    stationary_approximation, supremum_one, stationary_zero, bellman_greedy⟩

end NegativeTotalCostProof

theorem OMA.solution : type_of% @OMA.S_mo_124509.main := NegativeTotalCostProof.solution

