import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2
import Mathlib

/-!
# Pigeonhole Color-Class Reduction and Interval Uniformity Dichotomy

To establish a quasipolynomial multicolor van der Waerden bound, we first settle
the single-color case `r = 1` unconditionally once `N > k` and apply pigeonhole
over `Fin r` for `r ≥ 2` to extract a color class `A ⊆ Finset.range N` of
cardinality at least `N / r`. We then split the resulting dense progression
existence problem along the local interval uniformity dichotomy: `H1` treats sets
whose intersection with every interval of length `M ≥ N / (2 * r)` has density
at most `2 / r`, while `H2` treats sets admitting a local density increment
above `2 / r` on such an interval.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∃ t M : ℕ, N ≤ 2 * r * M ∧ 2 * M < r * (A ∩ Finset.Icc t (t + M)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

lemma exists_dense_color_class {N r : ℕ} (hr : 0 < r) (color : ℕ → Fin r) :
    ∃ c : Fin r, N ≤ r * ((Finset.range N).filter (fun x => color x = c)).card := by
  classical
  have hsum : ∑ c : Fin r, ((Finset.range N).filter (fun x => color x = c)).card = N := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp [Finset.card_range]
  obtain ⟨c, _, hcmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin r => ((Finset.range N).filter (fun x => color x = c)).card)
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨c, ?_⟩
  calc N
      = ∑ c' : Fin r, ((Finset.range N).filter (fun x => color x = c')).card := hsum.symm
    _ ≤ ∑ _c' : Fin r, ((Finset.range N).filter (fun x => color x = c)).card :=
        Finset.sum_le_sum fun c' _ => hcmax c' (Finset.mem_univ c')
    _ = r * ((Finset.range N).filter (fun x => color x = c)).card := by
        simp

lemma mono_of_one_color {k N D : ℕ} {K : ℝ} (hk : 4 ≤ k)
    (hK : Real.log (k : ℝ) + 1 ≤ K)
    (hNlog : K * (2 + Real.log (1 : ℝ)) ^ D ≤ Real.log (N : ℝ))
    (color : ℕ → Fin 1) :
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
      ∀ i : Fin k, color (a + i.val * d) = color a := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hklog_nn : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK_nn : 0 ≤ K := by linarith
  have hpow1 : (1 : ℝ) ≤ (2 + Real.log (1 : ℝ)) ^ D := by
    rw [Real.log_one, add_zero]
    exact one_le_pow₀ (by norm_num)
  have hlog_gt : Real.log (k : ℝ) < Real.log (N : ℝ) := by
    have h1 : K * 1 ≤ K * (2 + Real.log (1 : ℝ)) ^ D :=
      mul_le_mul_of_nonneg_left hpow1 hK_nn
    linarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, Real.log_zero] at hlog_gt
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hkltN_real : (k : ℝ) < (N : ℝ) := by
    rw [← Real.exp_log hkpos, ← Real.exp_log hNpos]
    exact Real.exp_lt_exp.mpr hlog_gt
  have hkltN : k < N := by exact_mod_cast hkltN_real
  refine ⟨0, 1, zero_lt_one, by omega, fun i => Subsingleton.elim _ _⟩

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H2 := by
  classical
  intro h1 h2 k hk
  obtain ⟨K1, D1, hK1, hD1, force1⟩ := h1 k hk
  obtain ⟨K2, D2, hK2, hD2, force2⟩ := h2 k hk
  let K : ℝ := max (max K1 K2) (Real.log (k : ℝ) + 1)
  let D : ℕ := max D1 D2
  have hK_ge1 : 1 ≤ K := hK1.trans ((le_max_left K1 K2).trans (le_max_left _ _))
  have hD_pos : 0 < D := lt_of_lt_of_le hD1 (le_max_left D1 D2)
  refine ⟨K, D, hK_ge1, hD_pos, ?_⟩
  intro N r hr hNlog color
  by_cases hr1 : r = 1
  · subst hr1
    exact mono_of_one_color hk (le_max_right (max K1 K2) (Real.log (k : ℝ) + 1))
      (by simpa using hNlog) color
  · have hr2 : 2 ≤ r := by omega
    have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hr)
    have hbase_ge1 : (1 : ℝ) ≤ 2 + Real.log (r : ℝ) := by linarith
    have hK1_le : K1 ≤ K := (le_max_left K1 K2).trans (le_max_left _ _)
    have hK2_le : K2 ≤ K := (le_max_right K1 K2).trans (le_max_left _ _)
    have hpow1_le : (2 + Real.log (r : ℝ)) ^ D1 ≤ (2 + Real.log (r : ℝ)) ^ D :=
      pow_le_pow_right₀ hbase_ge1 (le_max_left D1 D2)
    have hpow2_le : (2 + Real.log (r : ℝ)) ^ D2 ≤ (2 + Real.log (r : ℝ)) ^ D :=
      pow_le_pow_right₀ hbase_ge1 (le_max_right D1 D2)
    have hNlog1 : K1 * (2 + Real.log (r : ℝ)) ^ D1 ≤ Real.log (N : ℝ) :=
      (mul_le_mul hK1_le hpow1_le (by positivity) (by linarith)).trans hNlog
    have hNlog2 : K2 * (2 + Real.log (r : ℝ)) ^ D2 ≤ Real.log (N : ℝ) :=
      (mul_le_mul hK2_le hpow2_le (by positivity) (by linarith)).trans hNlog
    obtain ⟨c, hc⟩ := exists_dense_color_class hr color
    let A : Finset ℕ := (Finset.range N).filter (fun x => color x = c)
    have hAsub : A ⊆ Finset.range N := Finset.filter_subset _ _
    have hAP : ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A := by
      by_cases hunif : ∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M
      · exact force1 N r hr2 hNlog1 A hAsub hc hunif
      · push Not at hunif
        exact force2 N r hr2 hNlog2 A hAsub hc hunif
    obtain ⟨a, d, hd, hend, hmem⟩ := hAP
    have hc0 : color a = c := by
      have hm0 := (Finset.mem_filter.mp (hmem ⟨0, by omega⟩)).2
      simpa using hm0
    refine ⟨a, d, hd, hend, fun i => ?_⟩
    rw [(Finset.mem_filter.mp (hmem i)).2, hc0]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3
