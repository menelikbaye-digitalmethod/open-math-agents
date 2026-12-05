import OMAStatements.S_mo_156595
import Mathlib.Data.Nat.Choose.Cast

open Filter OMA.S_mo_156595
open scoped Topology

private lemma tri_bound (m t s : ℕ) (hm : 0 < m) (htri : TriRep m t s) :
    |(TriCount t s : ℝ) - (Real.sqrt (2 * (m : ℝ))) ^ 3 / 6| ≤ 12 * (m : ℝ) := by
  rcases htri with ⟨hm_eq, hst⟩
  have ht2 : 2 ≤ t := by
    rcases t with _ | _ | t
    · omega
    · have hs0 : s = 0 := by omega
      subst hs0
      simp at hm_eq
      omega
    · omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hS_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hS_lt_T : (s : ℝ) + 1 ≤ (t : ℝ) := by
    have : s + 1 ≤ t := hst
    exact_mod_cast this
  have hs_choose2 := Nat.cast_choose_two ℝ s
  have ht_choose3 : 6 * (t.choose 3 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
    have h : (t.choose 3 : ℝ) * 3 = (t.choose 2 : ℝ) * ((t - 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq t 2
    rw [Nat.cast_choose_two, Nat.cast_sub ht2, Nat.cast_ofNat] at h
    nlinarith only [h]
  have hm_real : 2 * (m : ℝ) = (t : ℝ) * ((t : ℝ) - 1) + 2 * (s : ℝ) := by
    have hR : (m : ℝ) = (t.choose 2 : ℝ) + s := by exact_mod_cast hm_eq
    rw [Nat.cast_choose_two] at hR
    linarith only [hR]
  have htc_real : 6 * (TriCount t s : ℝ) =
      (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) + 3 * ((s : ℝ) * ((s : ℝ) - 1)) := by
    unfold TriCount
    push_cast
    linarith only [ht_choose3, hs_choose2]
  set r : ℝ := Real.sqrt (2 * (m : ℝ))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_low : (t : ℝ) - 1 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hr_high : r ≤ (t : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hr3_low : ((t : ℝ) - 1) ^ 3 ≤ r ^ 3 :=
    pow_le_pow_left₀ (by linarith) hr_low 3
  have hr3_high : r ^ 3 ≤ ((t : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ hr_nonneg hr_high 3
  have hs_choose2_nonneg : (0 : ℝ) ≤ (s.choose 2 : ℝ) := Nat.cast_nonneg _
  have hs_prod_nonneg : 0 ≤ (s : ℝ) * ((s : ℝ) - 1) := by linarith
  have hs_prod_le : (s : ℝ) * ((s : ℝ) - 1) ≤ (t : ℝ) ^ 2 := by nlinarith
  have hT_sq_le_m : (t : ℝ) ^ 2 ≤ 4 * (m : ℝ) := by nlinarith
  have h6_diff : |6 * (TriCount t s : ℝ) - r ^ 3| ≤ 72 * (m : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  have h_eq : |(TriCount t s : ℝ) - r ^ 3 / 6| =
      |6 * (TriCount t s : ℝ) - r ^ 3| / 6 := by
    have hmul : (TriCount t s : ℝ) - r ^ 3 / 6 =
        (6 * (TriCount t s : ℝ) - r ^ 3) / 6 := by ring
    rw [hmul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [h_eq]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_156595.main := by
  refine ⟨tri_bound, ?_⟩
  intro T S hTS
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((6 / ε) ^ 2)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm_pos : 0 < m := le_trans (le_max_right N 1) hm
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hN_le_m : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hm
  have h6ε_lt : (6 / ε) ^ 2 < 2 * (m : ℝ) := by linarith
  set r : ℝ := Real.sqrt (2 * (m : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by linarith)
  have hr_gt : 6 / ε < r := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 / ε)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h6ε_lt
  have h_div_lt : 6 / r < ε := by
    rw [div_lt_iff₀ hr_pos]
    have h1 := (div_lt_iff₀ hε).mp hr_gt
    linarith
  have hb := tri_bound m (T m) (S m) hm_pos (hTS m)
  have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
  have h_dist : dist ((TriCount (T m) (S m) : ℝ) / r ^ 3) (1 / 6 : ℝ) ≤ 6 / r := by
    rw [Real.dist_eq]
    have heq : (TriCount (T m) (S m) : ℝ) / r ^ 3 - 1 / 6 =
        ((TriCount (T m) (S m) : ℝ) - r ^ 3 / 6) / r ^ 3 := by
      field_simp
    rw [heq, abs_div, abs_of_pos hr3_pos]
    have hnum : |(TriCount (T m) (S m) : ℝ) - r ^ 3 / 6| / r ^ 3 ≤
        12 * (m : ℝ) / r ^ 3 := div_le_div_of_nonneg_right hb hr3_pos.le
    have hsimp : 12 * (m : ℝ) / r ^ 3 = 6 / r := by
      have hr3 : r ^ 3 = 2 * (m : ℝ) * r := by
        calc r ^ 3 = r ^ 2 * r := by ring
          _ = 2 * (m : ℝ) * r := by rw [hr_sq]
      rw [hr3]
      field_simp
      ring
    linarith
  exact lt_of_le_of_lt h_dist h_div_lt
