import OMAStatements.S_mo_258557
import Mathlib

open MeasureTheory
open scoped Pointwise

namespace OMA.P_mo_258557

open OMA.S_mo_258557

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A positively homogeneous gauge, positive away from zero. -/
structure Gauge where
  M : E2 → ℝ
  hom : ∀ c : ℝ, 0 ≤ c → ∀ x, M (c • x) = c * M x
  pos : ∀ x, x ≠ 0 → 0 < M x
  cont : Continuous M

lemma Gauge.pos_sph (G : Gauge) (ω : Sph 2) : 0 < G.M ω := by
  apply G.pos
  intro h
  have := ω.2
  simp [h] at this

noncomputable def Gauge.rad (G : Gauge) : Sph 2 → ℝ := fun ω => 1 / G.M ω

lemma Gauge.mem_iff (G : Gauge) (x : E2) : x ∈ starDomain G.rad ↔ G.M x < 1 := by
  constructor
  · rintro ⟨ω, r, hr, hrf, rfl⟩
    rw [G.hom r hr]
    have hp := G.pos_sph ω
    unfold Gauge.rad at hrf
    rw [lt_div_iff₀ hp] at hrf
    linarith
  · intro hx
    by_cases h0 : x = 0
    · subst h0
      let e : E2 := EuclideanSpace.single 0 1
      have he : e ∈ Sph 2 := by simp [e]
      refine ⟨⟨e, he⟩, 0, le_refl _, ?_, by simp⟩
      unfold Gauge.rad
      have := G.pos_sph ⟨e, he⟩
      positivity
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
      have he : ‖x‖⁻¹ • x ∈ Sph 2 := by
        simp [norm_smul, hn.ne']
      refine ⟨⟨‖x‖⁻¹ • x, he⟩, ‖x‖, hn.le, ?_, ?_⟩
      · unfold Gauge.rad
        simp only
        rw [G.hom _ (inv_nonneg.mpr hn.le)]
        have hp := G.pos x h0
        rw [lt_div_iff₀ (by positivity)]
        field_simp
        linarith
      · simp [smul_smul, hn.ne']

lemma Gauge.rad_pos (G : Gauge) (ω : Sph 2) : 0 < G.rad ω := by
  unfold Gauge.rad
  have := G.pos_sph ω
  positivity

lemma Gauge.rad_cont (G : Gauge) : Continuous G.rad := by
  unfold Gauge.rad
  apply Continuous.div continuous_const (G.cont.comp continuous_subtype_val)
  intro ω
  exact (G.pos_sph ω).ne'

lemma vol_box (a b : ℝ) :
    volume {x : E2 | |x 0| < a ∧ |x 1| < b} = ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 * b) := by
  have hs : {x : E2 | |x 0| < a ∧ |x 1| < b} = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun i : Fin 2 => Set.Ioo (-(![a, b] i)) (![a, b] i)) := by
    ext x
    simp [Fin.forall_fin_two, abs_lt]
  rw [hs, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv,
    Real.volume_pi_Ioo]
  rw [Fin.prod_univ_two]
  congr 1
  · simp only [Matrix.cons_val_zero]
    ring_nf
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    ring_nf

lemma abs_smul_coord (c : ℝ) (hc : 0 ≤ c) (x : E2) (i : Fin 2) : |(c • x) i| = c * |x i| := by
  simp [abs_mul, abs_of_nonneg hc]

lemma ne_zero_coord (x : E2) (h : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  ext i
  fin_cases i <;> simp [hc.1, hc.2]

def GA : Gauge where
  M x := max |x 0| (256 * |x 1|)
  hom c hc x := by
    simp only [abs_smul_coord c hc]
    rw [mul_max_of_nonneg _ _ hc]
    congr 1
    ring
  pos x h := by
    rcases ne_zero_coord x h with h0 | h1
    · exact lt_max_of_lt_left (abs_pos.mpr h0)
    · exact lt_max_of_lt_right (by have := abs_pos.mpr h1; linarith)
  cont := by fun_prop

def GB : Gauge where
  M x := max (256 * |x 0|) |x 1|
  hom c hc x := by
    simp only [abs_smul_coord c hc]
    rw [mul_max_of_nonneg _ _ hc]
    congr 1
    ring
  pos x h := by
    rcases ne_zero_coord x h with h0 | h1
    · exact lt_max_of_lt_left (by have := abs_pos.mpr h0; linarith)
    · exact lt_max_of_lt_right (abs_pos.mpr h1)
  cont := by fun_prop

lemma setA : starDomain GA.rad = {x : E2 | |x 0| < 1 ∧ |x 1| < 1 / 256} := by
  ext x
  rw [GA.mem_iff]
  simp only [GA, max_lt_iff, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma setB : starDomain GB.rad = {x : E2 | |x 0| < 1 / 256 ∧ |x 1| < 1} := by
  ext x
  rw [GB.mem_iff]
  simp only [GB, max_lt_iff, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma box_sub_add : {x : E2 | |x 0| < 1 ∧ |x 1| < 1} ⊆ starDomain GA.rad + starDomain GB.rad := by
  rintro x ⟨h0, h1⟩
  rw [Set.mem_add]
  refine ⟨EuclideanSpace.single 0 (x 0), ?_, EuclideanSpace.single 1 (x 1), ?_, ?_⟩
  · rw [setA]; simp [h0]
  · rw [setB]; simp [h1]
  · ext i
    fin_cases i <;> simp

lemma star_mono {f g : Sph 2 → ℝ} (hg : ∀ ω, 0 < g ω) : starDomain f ⊆ starDomain (f + g) := by
  rintro x ⟨ω, r, hr, hrf, rfl⟩
  exact ⟨ω, r, hr, by simp only [Pi.add_apply]; linarith [hg ω], rfl⟩

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_258557.main) := by
  intro h
  have key := h 2 (by norm_num) GA.rad GB.rad GA.rad_pos GB.rad_pos GA.rad_cont GB.rad_cont
  have hA : volume (starDomain GA.rad) = ENNReal.ofReal (1 / 64) := by
    rw [setA, vol_box, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hB : volume (starDomain GB.rad) = ENNReal.ofReal (1 / 64) := by
    rw [setB, vol_box, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hAB : ENNReal.ofReal 4 ≤ volume (starDomain GA.rad + starDomain GB.rad) := by
    have := measure_mono (μ := volume) box_sub_add
    rw [vol_box, ← ENNReal.ofReal_mul (by norm_num)] at this
    norm_num at this ⊢
    exact this
  have hAoB : ENNReal.ofReal (1 / 64) ≤ volume (starDomain (GA.rad + GB.rad)) := by
    rw [← hA]
    exact measure_mono (star_mono GB.rad_pos)
  rw [hA, hB] at key
  have lower : (ENNReal.ofReal 4 ^ (1 / ((2 : ℕ) : ℝ)) * ENNReal.ofReal (1 / 64) ^ (1 / ((2 : ℕ) : ℝ)))
      ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 / 64) ^ (1 / ((2 : ℕ) : ℝ)) +
        ENNReal.ofReal (1 / 64) ^ (1 / ((2 : ℕ) : ℝ)) := by
    refine le_trans ?_ key
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply mul_le_mul'
    · exact ENNReal.rpow_le_rpow hAB (by norm_num)
    · exact ENNReal.rpow_le_rpow hAoB (by norm_num)
  have e4 : ENNReal.ofReal 4 ^ (1 / ((2 : ℕ) : ℝ)) = ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, show (1 / ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ)⁻¹ by
      norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  have e64 : ENNReal.ofReal (1 / 64) ^ (1 / ((2 : ℕ) : ℝ)) = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    congr 1
    rw [show (1 / 64 : ℝ) = (1 / 8) ^ (2 : ℕ) by norm_num, show (1 / ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ)⁻¹ by
      norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  have e14 : ENNReal.ofReal (1 / 4) ^ (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    congr 1
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℕ) by norm_num, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by
      norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  rw [e4, e64, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    at lower
  norm_num at lower
  rw [e14] at lower
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at lower
  norm_num at lower

end OMA.P_mo_258557

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258557.main) :=
  OMA.P_mo_258557.disproof_aux
