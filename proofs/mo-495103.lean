import OMAStatements.S_mo_495103
import Mathlib

namespace OMA.S_mo_495103

open scoped ENNReal Pointwise

private abbrev X1 := lp (fun _ : ULift ℕ => ℝ) 1

private noncomputable def v1 (n : ℕ) : X1 :=
  lp.single 1 (ULift.up n) (((n : ℝ) + 1)⁻¹)

private lemma norm_v1 (n : ℕ) : ‖v1 n‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [v1, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private noncomputable def H1 : Set X1 :=
  insert 0 (Set.range v1)

private lemma H1_bounded : Bornology.IsBounded H1 := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro x (rfl | ⟨n, rfl⟩)
  · simp
  · rw [Metric.mem_closedBall, dist_zero_right, norm_v1]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private noncomputable def coordCLM (n : ℕ) : StrongDual ℝ X1 :=
  LinearMap.mkContinuous
    { toFun := fun x => (x : ULift ℕ → ℝ) (ULift.up n)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
    1
    (fun x => by
      change ‖(x : ULift ℕ → ℝ) (ULift.up n)‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) x (ULift.up n))

private lemma coordCLM_weakStar : WeakStarPSummable (𝕜 := ℝ) 1 coordCLM := by
  intro x
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp x.2
  have heq : (fun n : ℕ => ‖coordCLM n x‖ ^ (1 : ℝ≥0∞).toReal) =
      (fun u : ULift ℕ => ‖(x : ULift ℕ → ℝ) u‖ ^ (1 : ℝ≥0∞).toReal) ∘ ULift.up := rfl
  rw [heq]
  exact hx.comp_injective ULift.up_injective

private lemma finite_isPLimited {A : Set X1} (hA : A.Finite) :
    IsPLimited (𝕜 := ℝ) 1 A := by
  intro f hf
  classical
  let s : Finset X1 := hA.toFinset
  refine ⟨fun n => ∑ x ∈ s, ‖f n x‖, ?_, ?_⟩
  · rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hsum : Summable (fun n => ∑ x ∈ s, ‖f n x‖) := by
      refine summable_sum fun x _ => ?_
      have hx := (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp (hf x)
      simpa using hx
    refine hsum.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun x _ => norm_nonneg _)]
  · intro x hx n
    have hxs : x ∈ s := hA.mem_toFinset.mpr hx
    exact Finset.single_le_sum (fun y _ => norm_nonneg (f n y)) hxs

private lemma H1_approx : ∀ ε : ℝ, 0 < ε → ∃ Hε : Set X1,
    IsPLimited (𝕜 := ℝ) 1 Hε ∧ H1 ⊆ Hε + Metric.closedBall (0 : X1) ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let Hε : Set X1 := insert 0 (v1 '' (Finset.range N : Set ℕ))
  refine ⟨Hε, finite_isPLimited ((Finset.range N).finite_toSet.image v1 |>.insert 0), ?_⟩
  rintro x (rfl | ⟨n, rfl⟩)
  · refine ⟨0, Set.mem_insert 0 _, 0, Metric.mem_closedBall_self hε.le, by simp⟩
  · by_cases hn : n < N
    · refine ⟨v1 n, Set.mem_insert_of_mem 0 ⟨n, by simpa using hn, rfl⟩,
        0, Metric.mem_closedBall_self hε.le, by simp⟩
    · refine ⟨0, Set.mem_insert 0 _, v1 n, ?_, by simp⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_v1]
      have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hn)
        linarith
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hle
      rw [one_div] at hN
      linarith

private lemma H1_not_pLimited : ¬ IsPLimited (𝕜 := ℝ) 1 H1 := by
  intro hlim
  obtain ⟨α, hα, hbound⟩ := hlim coordCLM coordCLM_weakStar
  have hα_sum : Summable (fun n : ℕ => ‖α n‖) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp hα
    simpa using h
  have hle : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ ‖α n‖ := by
    intro n
    have hb := hbound (v1 n) (Set.mem_insert_of_mem 0 ⟨n, rfl⟩) n
    have hev : coordCLM n (v1 n) = ((n : ℝ) + 1)⁻¹ := by
      change (lp.single 1 (ULift.up n) (((n : ℝ) + 1)⁻¹) : ULift ℕ → ℝ) (ULift.up n) = _
      simp [lp.single_apply]
    rw [hev, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
    exact hb.trans (le_abs_self (α n))
  have hharm : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hα_sum
  have hharm' : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine hharm.congr fun n => ?_
    simp
  exact Real.not_summable_natCast_inv hharm'

end OMA.S_mo_495103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495103.main) := by
  intro h
  exact OMA.S_mo_495103.H1_not_pLimited
    (h ℝ OMA.S_mo_495103.X1 1 le_rfl (by simp) OMA.S_mo_495103.H1
      OMA.S_mo_495103.H1_bounded OMA.S_mo_495103.H1_approx)
