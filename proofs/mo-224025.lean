import OMAStatements.S_mo_224025

namespace CircleCounterexample

open OMA.S_mo_224025

def points (t : ℝ) : Fin 6 → ℝ × ℝ :=
  ![(3, 4), (-3, 4), (3, -4), (-3, -4), (t, 0), (-t, 0)]

noncomputable def near (t : ℝ) : ℝ := Real.sqrt ((t - 3)^2 + 16)
noncomputable def far (t : ℝ) : ℝ := Real.sqrt ((t + 3)^2 + 16)
noncomputable def balance (t : ℝ) : ℝ := 24 - 2*t - (near t + far t)

lemma balances : ∃ t, t ∈ Set.Icc (5 : ℝ) 15 ∧ balance t = 0 := by
  have hc : Continuous balance := by
    unfold balance near far
    fun_prop
  have h5 : 0 ≤ balance 5 := by
    have h20 := Real.sq_sqrt (by norm_num : 0 ≤ (20 : ℝ))
    have h80 := Real.sq_sqrt (by norm_num : 0 ≤ (80 : ℝ))
    have hp : Real.sqrt 20 ≤ 14 / 3 := by
      nlinarith [sq_nonneg (Real.sqrt 20 - 14 / 3)]
    have hq : Real.sqrt 80 ≤ 28 / 3 := by
      nlinarith [sq_nonneg (Real.sqrt 80 - 28 / 3)]
    norm_num [balance, near, far]
    linarith
  have h15 : balance 15 ≤ 0 := by
    unfold balance near far
    linarith [Real.sqrt_nonneg ((15 - 3)^2 + 16),
      Real.sqrt_nonneg ((15 + 3)^2 + 16)]
  exact intermediate_value_Icc' (by norm_num : (5 : ℝ) ≤ 15) hc.continuousOn ⟨h15, h5⟩

lemma injective_points {t : ℝ} (ht : 5 ≤ t) : Function.Injective (points t) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [points, Prod.mk.injEq] at h ⊢ <;> linarith

lemma sums {t : ℝ} (ht : 5 ≤ t) (i : Fin 6) :
    distanceSum (points t) i =
      if (i : ℕ) < 4 then 24 + near t + far t else 2*t + 2*near t + 2*far t := by
  have s36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s64 : Real.sqrt 64 = 8 := by rw [show (64 : ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s100 : Real.sqrt 100 = 10 := by rw [show (100 : ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have st : Real.sqrt (t^2 * 4) = 2*t := by
    rw [show t^2 * 4 = (2*t)^2 by ring, Real.sqrt_sq (by linarith)]
  fin_cases i <;>
    norm_num [distanceSum, Fin.sum_univ_succ, points, planeDist, near, far,
      s36, s64, s100] <;>
    ring_nf <;> rw [st] <;> ring

lemma not_concyclic {t : ℝ} (ht : 5 ≤ t) (heq : balance t = 0) :
    ¬ ∃ (c : ℝ × ℝ) (r : ℝ), 0 < r ∧ ∀ i, planeDist (points t i) c = r := by
  rintro ⟨⟨x, y⟩, r, _, h⟩
  have hs (i : Fin 6) :
      ((points t i).1 - x)^2 + ((points t i).2 - y)^2 = r^2 := by
    rw [← h i]
    exact (Real.sq_sqrt (by positivity)).symm
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h4 := hs 4
  change (3 - x)^2 + (4 - y)^2 = r^2 at h0
  change (-3 - x)^2 + (4 - y)^2 = r^2 at h1
  change (3 - x)^2 + (-4 - y)^2 = r^2 at h2
  change (t - x)^2 + (0 - y)^2 = r^2 at h4
  have hx : x = 0 := by nlinarith [h0, h1]
  have hy : y = 0 := by nlinarith [h0, h2]
  simp [hx, hy] at h0 h4
  have ht' : t = 5 := by nlinarith [sq_nonneg (t - 5)]
  subst t
  have h20 := Real.sq_sqrt (by norm_num : 0 ≤ (20 : ℝ))
  have h80 := Real.sq_sqrt (by norm_num : 0 ≤ (80 : ℝ))
  have hp : Real.sqrt 20 < 14 / 3 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Real.sqrt_nonneg 20)]
  have hq : Real.sqrt 80 < 28 / 3 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Real.sqrt_nonneg 80)]
  norm_num [balance, near, far] at heq
  linarith

end CircleCounterexample

open CircleCounterexample in
set_option maxHeartbeats 600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224025.main) := by
  intro h
  obtain ⟨t, ht, hbal⟩ := balances
  have hs (i : Fin 6) : OMA.S_mo_224025.distanceSum (points t) i =
      24 + near t + far t := by
    rw [sums ht.1]
    split_ifs
    · rfl
    · unfold balance at hbal
      linarith
  exact not_concyclic ht.1 hbal
    (h 6 (points t) (injective_points ht.1) (fun i j _ => (hs i).trans (hs j).symm))
