import OMAStatements.S_mo_371363
import Mathlib

namespace OMA.P_mo_371363

private lemma main_proof :
    ∀ d : ℕ, 1 ≤ d →
      ∃ c : ℝ, 0 < c ∧
        ∀ (X : Set (EuclideanSpace ℝ (Fin d))), Bornology.IsBounded X →
          ∀ n : ℕ, 1 ≤ n →
            ∃ (r : ℝ) (centers : Fin n → EuclideanSpace ℝ (Fin d)),
              0 ≤ r ∧
              r ≤ c * Metric.diam X / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ∧
              X ⊆ ⋃ i : Fin n, Metric.closedBall (centers i) r := by
  intro d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine ⟨2 * Real.sqrt (d : ℝ), by positivity, ?_⟩
  intro X hX n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let ℓ : ℝ := Metric.diam X
  have hℓ_nonneg : 0 ≤ ℓ := Metric.diam_nonneg
  let npow : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hnpow_pos : 0 < npow := Real.rpow_pos_of_pos hn_pos _
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, fun _ => 0, le_rfl, by positivity, Set.empty_subset _⟩
  · by_cases hℓ0 : ℓ = 0
    · refine ⟨0, fun _ => x₀, le_rfl, ?_, ?_⟩
      · change 0 ≤ 2 * Real.sqrt (d : ℝ) * ℓ / npow
        rw [hℓ0]
        simp
      · intro x hx
        refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
        rw [Metric.mem_closedBall]
        have hdist : dist x x₀ ≤ ℓ := Metric.dist_le_diam_of_mem hX hx hx₀
        linarith
    · have hℓ_pos : 0 < ℓ := lt_of_le_of_ne hℓ_nonneg (Ne.symm hℓ0)
      have h1_le_npow : (1 : ℝ) ≤ npow := by
        exact Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
      let m : ℕ := Nat.floor npow
      have hm_ge1 : 1 ≤ m := Nat.le_floor (by simpa using h1_le_npow)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm_le_npow : (m : ℝ) ≤ npow := Nat.floor_le hnpow_pos.le
      have hnpow_lt : npow < (m : ℝ) + 1 := Nat.lt_floor_add_one npow
      have hnpow_le_2m : npow ≤ 2 * (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge1
        linarith
      have hmd_le_n : m ^ d ≤ n := by
        have hpow_le : ((m : ℝ) ^ d) ≤ npow ^ d :=
          pow_le_pow_left₀ hm_pos.le hm_le_npow d
        have hnpow_pow : npow ^ d = (n : ℝ) := by
          change ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        have hcast : ((m ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
          rw [Nat.cast_pow]
          linarith
        exact Nat.cast_le.mp hcast
      let e : (Fin d → Fin m) ≃ Fin (m ^ d) :=
        Fintype.equivFinOfCardEq (by simp)
      let gridPt : (Fin d → Fin m) → EuclideanSpace ℝ (Fin d) :=
        fun g => WithLp.toLp 2 (fun j => x₀ j - ℓ + (2 * (g j : ℝ) + 1) * ℓ / (m : ℝ))
      let centers : Fin n → EuclideanSpace ℝ (Fin d) :=
        fun i => if hi : i.1 < m ^ d then gridPt (e.symm ⟨i.1, hi⟩) else x₀
      let r : ℝ := Real.sqrt (d : ℝ) * ℓ / (m : ℝ)
      refine ⟨r, centers, by positivity, ?_, ?_⟩
      · have hinv : (1 : ℝ) / (m : ℝ) ≤ 2 / npow := by
          rw [div_le_div_iff₀ hm_pos hnpow_pos]
          linarith
        have hr_eq : r = Real.sqrt (d : ℝ) * ℓ * (1 / (m : ℝ)) := by
          dsimp [r]
          ring
        have hrhs_eq :
            2 * Real.sqrt (d : ℝ) * ℓ / npow = Real.sqrt (d : ℝ) * ℓ * (2 / npow) := by
          ring
        change r ≤ 2 * Real.sqrt (d : ℝ) * ℓ / npow
        rw [hr_eq, hrhs_eq]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      · intro x hx
        have hdist_x₀ : dist x x₀ ≤ ℓ := Metric.dist_le_diam_of_mem hX hx hx₀
        let t : Fin d → ℝ := fun j => (m : ℝ) * (x j - (x₀ j - ℓ)) / (2 * ℓ)
        let g : Fin d → Fin m := fun j => ⟨min (m - 1) (Nat.floor (t j)), by omega⟩
        let i : Fin n := ⟨(e g).1, lt_of_lt_of_le (e g).2 hmd_le_n⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [Metric.mem_closedBall]
        have hci : centers i = gridPt g := by
          dsimp [centers, i]
          rw [if_pos (e g).2, e.symm_apply_apply]
        rw [hci, dist_eq_norm, EuclideanSpace.norm_eq]
        have hcoord : ∀ j : Fin d, ‖(x - gridPt g) j‖ ^ 2 ≤ (ℓ / (m : ℝ)) ^ 2 := by
          intro j
          have hxj_diff : |x j - x₀ j| ≤ ℓ := by
            have h1 : ‖(x - x₀) j‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) j
            rw [← dist_eq_norm] at h1
            have h2 : ‖(x - x₀) j‖ = |x j - x₀ j| := Real.norm_eq_abs _
            linarith
          have hxj_bounds : -ℓ ≤ x j - x₀ j ∧ x j - x₀ j ≤ ℓ := abs_le.mp hxj_diff
          have ht_nonneg : 0 ≤ t j := by
            dsimp [t]
            have hnum : 0 ≤ x j - (x₀ j - ℓ) := by linarith
            positivity
          have ht_le_m : t j ≤ (m : ℝ) := by
            dsimp [t]
            rw [div_le_iff₀ (by positivity)]
            have hnum : x j - (x₀ j - ℓ) ≤ 2 * ℓ := by linarith
            nlinarith
          have hkj_le : ((g j : ℕ) : ℝ) ≤ t j := by
            have h1 : (g j : ℕ) ≤ Nat.floor (t j) := Nat.min_le_right _ _
            exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le ht_nonneg)
          have ht_le_kj : t j ≤ ((g j : ℕ) : ℝ) + 1 := by
            by_cases hfl : Nat.floor (t j) ≤ m - 1
            · have hg_eq : (g j : ℕ) = Nat.floor (t j) := min_eq_right hfl
              rw [hg_eq]
              exact (Nat.lt_floor_add_one (t j)).le
            · have hg_eq : (g j : ℕ) = m - 1 := min_eq_left (by omega)
              rw [hg_eq]
              have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                have h1 : (m - 1) + 1 = m := by omega
                exact_mod_cast h1
              linarith
          have habs_t : |t j - (((g j : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hdiff_eq :
              x j - (gridPt g) j = (2 * ℓ / (m : ℝ)) * (t j - (((g j : ℕ) : ℝ) + 1 / 2)) := by
            have hgp : (gridPt g) j = x₀ j - ℓ + (2 * ((g j : ℕ) : ℝ) + 1) * ℓ / (m : ℝ) := rfl
            rw [hgp]
            dsimp [t]
            field_simp [hm_pos.ne', hℓ_pos.ne']
            ring
          have habs_coord : |x j - (gridPt g) j| ≤ ℓ / (m : ℝ) := by
            rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
            calc
              2 * ℓ / (m : ℝ) * |t j - (((g j : ℕ) : ℝ) + 1 / 2)|
                  ≤ 2 * ℓ / (m : ℝ) * (1 / 2) :=
                mul_le_mul_of_nonneg_left habs_t (by positivity)
              _ = ℓ / (m : ℝ) := by ring
          have hnorm_eq : ‖(x - gridPt g) j‖ = |x j - (gridPt g) j| := Real.norm_eq_abs _
          rw [hnorm_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_coord 2
        have hsum :
            ∑ j : Fin d, ‖(x - gridPt g) j‖ ^ 2 ≤ (d : ℝ) * (ℓ / (m : ℝ)) ^ 2 := by
          calc
            ∑ j : Fin d, ‖(x - gridPt g) j‖ ^ 2
                ≤ ∑ _j : Fin d, (ℓ / (m : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun j _ => hcoord j
            _ = (d : ℝ) * (ℓ / (m : ℝ)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        calc
          Real.sqrt (∑ j : Fin d, ‖(x - gridPt g) j‖ ^ 2)
              ≤ Real.sqrt ((d : ℝ) * (ℓ / (m : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hsum
          _ = Real.sqrt (d : ℝ) * (ℓ / (m : ℝ)) := by
            rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq (by positivity)]
          _ = r := by
            dsimp [r]
            ring

end OMA.P_mo_371363

theorem OMA.solution : type_of% @OMA.S_mo_371363.main :=
  OMA.P_mo_371363.main_proof
