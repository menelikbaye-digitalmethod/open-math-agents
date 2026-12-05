import OMAReductions.R_opg_covering_designs_R1
import Mathlib

/-!
Gordon–Kuperberg–Patashnik–Spencer covering excess bound: complete `t = 1` proof and `t ≥ 2` split.

Proves `OMA.R_opg_covering_designs_R1.H2` unconditionally for `t = 1` across all `k > 1` by explicit
contiguous `k`-block covering (`coveringNumber v k 1 ≤ v / k + 1`, giving `coveringDensity v k 1 ≤
1 + k * (log v) ^ (-(1 / (k - 1)))` for `v ≥ max k 3`), and splits `2 ≤ t < k` into graph-edge
covering by `k`-cliques (`H1`, `t = 2`) and general hypergraph covering (`H2`, `3 ≤ t`).
-/

namespace OMA.R_opg_covering_designs_R1_H2_R1

open OMA.S_opg_covering_designs

private lemma coveringNumber_t1_le {v k : ℕ} (hk : 0 < k) (hkv : k ≤ v) :
    coveringNumber v k 1 ≤ v / k + 1 := by
  let blockAt : ∀ (a : ℕ), a + k ≤ v → Finset (Fin v) :=
    fun a ha => (Finset.univ : Finset (Fin k)).map
      ⟨fun j : Fin k => ⟨a + j.1, by omega⟩,
        fun j₁ j₂ h => by
          dsimp at h
          exact Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  have hblock_card : ∀ (a : ℕ) (ha : a + k ≤ v), (blockAt a ha).card = k := by
    intro a ha
    dsimp [blockAt]
    rw [Finset.card_map, Finset.card_fin]
  have hblock_mem : ∀ (a : ℕ) (ha : a + k ≤ v) (x : Fin v),
      a ≤ x.1 → x.1 < a + k → x ∈ blockAt a ha := by
    intro a ha x hlo hhi
    dsimp [blockAt]
    rw [Finset.mem_map]
    exact ⟨⟨x.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext (by change a + (x.1 - a) = x.1; omega)⟩
  have hlast_le : (v - k) + k ≤ v := by omega
  let blockLast : Finset (Fin v) := blockAt (v - k) hlast_le
  have hquot_le : ∀ q : Fin (v / k), q.1 * k + k ≤ v := by
    intro q
    have hq1 : (q.1 + 1) * k ≤ (v / k) * k := Nat.mul_le_mul_right k (by omega)
    have hvk : (v / k) * k ≤ v := Nat.div_mul_le_self v k
    have hexp : (q.1 + 1) * k = q.1 * k + k := Nat.succ_mul q.1 k
    omega
  let blockQuot : Fin (v / k) → Finset (Fin v) := fun q => blockAt (q.1 * k) (hquot_le q)
  let blocks : Finset (Finset (Fin v)) := insert blockLast (Finset.univ.image blockQuot)
  have hblocks_card : blocks.card ≤ v / k + 1 := by
    calc blocks.card
        ≤ (Finset.univ.image blockQuot).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin (v / k))).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = v / k + 1 := by rw [Finset.card_fin]
  have hcov : IsCovering v k 1 blocks := by
    refine ⟨?_, ?_⟩
    · intro B hB
      rw [Finset.mem_insert, Finset.mem_image] at hB
      rcases hB with rfl | ⟨q, _, rfl⟩
      · exact hblock_card (v - k) hlast_le
      · exact hblock_card (q.1 * k) (hquot_le q)
    · intro T hT
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT
      by_cases hx : x.1 < (v / k) * k
      · have hq_lt : x.1 / k < v / k := (Nat.div_lt_iff_lt_mul hk).mpr hx
        let q : Fin (v / k) := ⟨x.1 / k, hq_lt⟩
        refine ⟨blockQuot q,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem blockQuot (Finset.mem_univ q)), ?_⟩
        rw [Finset.singleton_subset_iff]
        have hdiv := Nat.div_add_mod x.1 k
        have hmod := Nat.mod_lt x.1 hk
        have hmul_comm : k * (x.1 / k) = (x.1 / k) * k := Nat.mul_comm _ _
        exact hblock_mem (q.1 * k) (hquot_le q) x (by dsimp [q]; omega) (by dsimp [q]; omega)
      · refine ⟨blockLast, Finset.mem_insert_self _ _, ?_⟩
        rw [Finset.singleton_subset_iff]
        have hv_div := Nat.div_add_mod v k
        have hv_mod := Nat.mod_lt v hk
        have hv_comm : k * (v / k) = (v / k) * k := Nat.mul_comm _ _
        have hx_lt : x.1 < v := x.2
        exact hblock_mem (v - k) hlast_le x (by omega) (by omega)
  have hsInf : coveringNumber v k 1 ≤ blocks.card :=
    Nat.sInf_le ⟨blocks, rfl, hcov⟩
  exact hsInf.trans hblocks_card

private lemma t1_case {k : ℕ} (hk : 1 < k) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ max k 2 ≤ N ∧
      ∀ v : ℕ, N ≤ v →
        coveringDensity v k 1 ≤
          1 + C * Real.rpow (Real.log (v : ℝ)) (-(1 / ((k.choose 1 : ℝ) - 1))) := by
  refine ⟨(k : ℝ), max k 3, by positivity, by omega, ?_⟩
  intro v hv
  have hkv : k ≤ v := le_trans (le_max_left k 3) hv
  have hv3 : 3 ≤ v := le_trans (le_max_right k 3) hv
  have hk_pos : 0 < k := by omega
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hk_real_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hv_real_ge3 : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
  have hcov_le : coveringNumber v k 1 ≤ v / k + 1 := coveringNumber_t1_le hk_pos hkv
  have hcov_real : (coveringNumber v k 1 : ℝ) ≤ ((v / k : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcov_le
  have hvk_le : ((v / k : ℕ) : ℝ) * (k : ℝ) ≤ (v : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self v k
  have hdens_le : coveringDensity v k 1 ≤ 1 + (k : ℝ) * (v : ℝ)⁻¹ := by
    unfold coveringDensity
    rw [Nat.choose_one_right, Nat.choose_one_right]
    have hnum : (coveringNumber v k 1 : ℝ) * (k : ℝ) ≤ (v : ℝ) + (k : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hcov_real (by positivity : (0 : ℝ) ≤ (k : ℝ))
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hv_pos.le
    rw [add_div, div_self hv_pos.ne', div_eq_mul_inv] at hdiv
    exact hdiv
  have hlog_gt1 : 1 < Real.log (v : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hv_pos]
    have hexp := Real.exp_one_lt_d9
    linarith
  have hlog_pos : 0 < Real.log (v : ℝ) := by linarith
  have hlog_le_v : Real.log (v : ℝ) ≤ (v : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (v : ℝ))
    rw [Real.exp_log hv_pos] at h
    linarith
  have hinv_le : (v : ℝ)⁻¹ ≤ (Real.log (v : ℝ))⁻¹ :=
    (inv_le_inv₀ hv_pos hlog_pos).mpr hlog_le_v
  have hexp_le : -(1 : ℝ) ≤ -(1 / ((k.choose 1 : ℝ) - 1)) := by
    rw [Nat.choose_one_right]
    have h1 : 1 / ((k : ℝ) - 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hrpow_le : (Real.log (v : ℝ))⁻¹ ≤
      Real.rpow (Real.log (v : ℝ)) (-(1 / ((k.choose 1 : ℝ) - 1))) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hlog_gt1.le hexp_le
  have hv_le_rpow : (v : ℝ)⁻¹ ≤
      Real.rpow (Real.log (v : ℝ)) (-(1 / ((k.choose 1 : ℝ) - 1))) :=
    hinv_le.trans hrpow_le
  have hmul_k := mul_le_mul_of_nonneg_left hv_le_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ))
  linarith

/-- Graph-edge covering by `k`-cliques (`t = 2 < k`): GKPS quantitative covering excess bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 < k →
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ max k 2 ≤ N ∧
      ∀ v : ℕ, N ≤ v →
        coveringDensity v k 2 ≤
          1 + C * Real.rpow (Real.log (v : ℝ)) (-(1 / ((k.choose 2 : ℝ) - 1)))

/-- Hypergraph covering designs for `3 ≤ t < k`: GKPS quantitative covering excess bound. -/
def H2 : Prop :=
  ∀ k t : ℕ, 3 ≤ t → t < k →
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ max k 2 ≤ N ∧
      ∀ v : ℕ, N ≤ v →
        coveringDensity v k t ≤
          1 + C * Real.rpow (Real.log (v : ℝ)) (-(1 / ((k.choose t : ℝ) - 1)))

theorem main : H1 → H2 → OMA.R_opg_covering_designs_R1.H2 := by
  intro h1 h2 k t ht1 htk
  by_cases heq1 : t = 1
  · subst heq1
    exact t1_case htk
  · by_cases heq2 : t = 2
    · subst heq2
      exact h1 k htk
    · exact h2 k t (by omega) htk

end OMA.R_opg_covering_designs_R1_H2_R1
