import OMAStatements.S_arxiv_2411_11864
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Disproof of Oertel's Conjecture on Mixed-Integer Halfspace Depth

We disprove `OMA.S_arxiv_2411_11864.main` by constructing an explicit parametric rational polytope
inspired by the three-halfspace origin-cluster mechanism of Hongyu Cheng and Phillip Kerger.
-/

open MeasureTheory
open scoped BigOperators Pointwise

namespace OMA.S_arxiv_2411_11864.Disproof

/-! ### Stage 1: Volume Lemmas -/

def stdSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1}

lemma isClosed_stdSimplex (d : ℕ) : IsClosed (stdSimplex d) := by
  have h1 : IsClosed {y : Fin d → ℝ | ∀ j, 0 ≤ y j} := by
    have : {y : Fin d → ℝ | ∀ j, 0 ≤ y j} = ⋂ j : Fin d, {y | 0 ≤ y j} := by
      ext y; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed {y : Fin d → ℝ | ∑ j, y j ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
  exact h1.inter h2

lemma measurableSet_stdSimplex (d : ℕ) : MeasurableSet (stdSimplex d) :=
  (isClosed_stdSimplex d).measurableSet

lemma volume_stdSimplex (d : ℕ) :
    volume (stdSimplex d) = ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
  induction d with
  | zero =>
    have h : stdSimplex 0 = Set.univ := by
      ext y
      simp [stdSimplex]
    rw [h]
    have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
      ext y; simp
    rw [h1, volume_pi, Measure.pi_pi]
    simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let T : Set (ℝ × (Fin d → ℝ)) :=
      {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ (1 - p.1) • stdSimplex d}
    have hT_eq : e '' stdSimplex (d + 1) = T := by
      ext p
      simp only [Set.mem_image, e, T, Set.mem_ofPred_eq, Set.mem_Icc, stdSimplex]
      constructor
      · rintro ⟨y, ⟨hy0, hsum⟩, rfl⟩
        simp only [MeasurableEquiv.piFinSuccAbove_apply]
        have hy00 : 0 ≤ y 0 := hy0 0
        have hsum_succ : ∑ j : Fin d, y j.succ ≤ 1 - y 0 := by
          rw [Fin.sum_univ_succ] at hsum
          linarith
        have hy01 : y 0 ≤ 1 := by
          have hnonneg : 0 ≤ ∑ j : Fin d, y j.succ := Finset.sum_nonneg fun j _ => hy0 j.succ
          linarith
        refine ⟨⟨hy00, hy01⟩, ?_⟩
        by_cases h1 : 1 - y 0 = 0
        · refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, ?_⟩
          ext j
          have hle : ∑ k : Fin d, y k.succ ≤ 0 := by linarith
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hy0 k.succ)).mp
            (le_antisymm hle (Finset.sum_nonneg fun k _ => hy0 k.succ)) j (Finset.mem_univ j)
          simp [h1, Fin.tail, hzero]
        · have hpos : 0 < 1 - y 0 := lt_of_le_of_ne (sub_nonneg.mpr hy01) (Ne.symm h1)
          refine ⟨(1 - y 0)⁻¹ • (fun j : Fin d => y j.succ), ⟨?_, ?_⟩, ?_⟩
          · intro j
            exact mul_nonneg (inv_nonneg.mpr hpos.le) (hy0 j.succ)
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            rw [inv_mul_le_iff₀ hpos]
            simpa using hsum_succ
          · ext j
            simp [smul_eq_mul, hpos.ne', Fin.tail]
      · rintro ⟨⟨hx0, hx1⟩, t, ⟨ht0, htsum⟩, ht_eq⟩
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        have hp2 : ∀ j : Fin d, p.2 j = (1 - p.1) * t j := fun j =>
          (congrFun ht_eq j).symm
        have he0 : e.symm p 0 = p.1 := by
          simp [e]
        have he_succ : ∀ j : Fin d, e.symm p j.succ = p.2 j := fun j => by
          simp [e]
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [he0] using hx0
          · rw [he_succ j, hp2 j]
            exact mul_nonneg (sub_nonneg.mpr hx1) (ht0 j)
        · rw [Fin.sum_univ_succ, he0]
          simp_rw [he_succ, hp2, ← Finset.mul_sum]
          nlinarith [sub_nonneg.mpr hx1]
    have hT_meas : MeasurableSet T := by
      rw [← hT_eq]
      exact e.measurableEmbedding.measurableSet_image.mpr (measurableSet_stdSimplex (d + 1))
    have hvol_eq : volume (stdSimplex (d + 1)) = volume T := by
      rw [← hT_eq]
      have hsymm : volume (e ⁻¹' (e '' stdSimplex (d + 1))) = volume (e '' stdSimplex (d + 1)) := by
        rw [hT_eq]
        exact hmp.measure_preimage hT_meas.nullMeasurableSet
      simpa [e.preimage_image] using hsymm
    rw [hvol_eq]
    have hprod : (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume := by
      rw [Measure.volume_eq_prod]
    rw [hprod, Measure.prod_apply hT_meas]
    have hsec : ∀ x : ℝ,
        volume (Prod.mk x ⁻¹' T) =
          (Set.Icc (0 : ℝ) 1).indicator
            (fun t => ENNReal.ofReal ((1 - t) ^ d / (d.factorial : ℝ))) x := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have hpre_x : Prod.mk x ⁻¹' T = (1 - x) • stdSimplex d := by
          ext y
          simp only [Set.mem_preimage, T, Set.mem_ofPred_eq]
          exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
        rw [hpre_x, Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr hx.2)]
        rw [ih, Module.finrank_fin_fun]
        rw [← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hx.2) d)]
        congr 1
        ring
      · rw [Set.indicator_of_notMem hx]
        have hpre_x : Prod.mk x ⁻¹' T = ∅ := by
          ext y
          simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hx h.1
        rw [hpre_x, measure_empty]
    simp_rw [hsec]
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
    have hint : Continuous (fun t : ℝ => (1 - t) ^ d / (d.factorial : ℝ)) :=
      ((continuous_const.sub continuous_id).pow d).div_const _
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        (fun t : ℝ => (1 - t) ^ d / (d.factorial : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) d) (Nat.cast_nonneg _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint.integrableOn_Icc hnonneg]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ d) 1]
    simp only [sub_zero, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero d), one_pow]
    have hfac : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hfac]
    have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hdf, hd1]

def scaleVec (k : ℕ) : Fin (k + 2) → ℝ :=
  fun j => if j.val < 2 then 4 else 1

lemma scaleVec_pos (k : ℕ) (j : Fin (k + 2)) : 0 < scaleVec k j := by
  dsimp [scaleVec]
  split_ifs <;> norm_num

def baseSimplex (k : ℕ) : Set (Fin (k + 2) → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ ∑ j, scaleVec k j * y j ≤ 1}

lemma isClosed_baseSimplex (k : ℕ) : IsClosed (baseSimplex k) := by
  have h1 : IsClosed {y : Fin (k + 2) → ℝ | ∀ j, 0 ≤ y j} := by
    have : {y : Fin (k + 2) → ℝ | ∀ j, 0 ≤ y j} = ⋂ j : Fin (k + 2), {y | 0 ≤ y j} := by
      ext y; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed {y : Fin (k + 2) → ℝ | ∑ j, scaleVec k j * y j ≤ 1} :=
    isClosed_le
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
      continuous_const
  exact h1.inter h2

lemma measurableSet_baseSimplex (k : ℕ) : MeasurableSet (baseSimplex k) :=
  (isClosed_baseSimplex k).measurableSet

lemma volume_baseSimplex (k : ℕ) :
    volume (baseSimplex k) = ENNReal.ofReal (1 / (16 * ((k + 2).factorial : ℝ))) := by
  let L : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ) :=
    { toFun := fun t j => (scaleVec k j)⁻¹ * t j
      map_add' := fun x y => by ext j; simp [mul_add]
      map_smul' := fun c x => by ext j; simp; ring }
  have himg : baseSimplex k = L '' stdSimplex (k + 2) := by
    ext y
    simp only [Set.mem_image, baseSimplex, stdSimplex, LinearMap.coe_mk, AddHom.coe_mk, L]
    constructor
    · rintro ⟨hy0, hsum⟩
      refine ⟨fun j => scaleVec k j * y j, ⟨?_, ?_⟩, ?_⟩
      · intro j
        exact mul_nonneg (scaleVec_pos k j).le (hy0 j)
      · exact hsum
      · ext j
        have hs : scaleVec k j ≠ 0 := (scaleVec_pos k j).ne'
        field_simp [hs]
    · rintro ⟨t, ⟨ht0, htsum⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro j
        exact mul_nonneg (inv_nonneg.mpr (scaleVec_pos k j).le) (ht0 j)
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) htsum
        have hs : scaleVec k j ≠ 0 := (scaleVec_pos k j).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [himg, Measure.addHaar_image_linearMap]
  have hmat : LinearMap.toMatrix' L = Matrix.diagonal (fun j => (scaleVec k j)⁻¹) := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, L, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hdet : LinearMap.det L = 1 / 16 := by
    rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]
    have hsplit := Fin.prod_univ_succ (fun j : Fin (k + 2) => (scaleVec k j)⁻¹)
    have hsplit2 := Fin.prod_univ_succ (fun j : Fin (k + 1) => (scaleVec k j.succ)⁻¹)
    rw [hsplit, hsplit2]
    have h0 : scaleVec k 0 = 4 := by simp [scaleVec]
    have h1 : scaleVec k (Fin.succ 0) = 4 := by simp [scaleVec]
    have htail : ∀ j : Fin k, scaleVec k j.succ.succ = 1 := fun j => by
      simp [scaleVec]
    simp_rw [h0, h1, htail, inv_one, Finset.prod_const_one]
    norm_num
  rw [hdet, volume_stdSimplex (k + 2)]
  have hpos : (0 : ℝ) ≤ |(1 / 16 : ℝ)| := abs_nonneg _
  rw [← ENNReal.ofReal_mul hpos]
  congr 1
  norm_num
  ring

lemma volume_baseSimplex_pos (k : ℕ) : 0 < (volume (baseSimplex k)).toReal := by
  rw [volume_baseSimplex, ENNReal.toReal_ofReal (by positivity)]
  positivity

lemma volume_baseSimplex_ne_top (k : ℕ) : volume (baseSimplex k) ≠ ⊤ := by
  rw [volume_baseSimplex]
  exact ENNReal.ofReal_ne_top

def originBox (k : ℕ) : Set (Fin (k + 2) → ℝ) :=
  {y | y 0 ∈ Set.Icc (-5 : ℝ) 5 ∧ y 1 ∈ Set.Icc (-5 : ℝ) 5 ∧
    (fun j : Fin k => y j.succ.succ) ∈ (7 / 10 : ℝ) • stdSimplex k}

lemma volume_originBox (k : ℕ) :
    volume (originBox k) = ENNReal.ofReal (100 * (7 / 10 : ℝ) ^ k / (k.factorial : ℝ)) := by
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hmp0 : MeasurePreserving e0 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0
  have hmp1 : MeasurePreserving e1 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let S1 : Set (Fin (k + 1) → ℝ) :=
    {y | y 0 ∈ Set.Icc (-5 : ℝ) 5 ∧ (fun j : Fin k => y j.succ) ∈ (7 / 10 : ℝ) • stdSimplex k}
  have hpre0 : originBox k = e0 ⁻¹' (Set.Icc (-5 : ℝ) 5 ×ˢ S1) := by
    ext y
    simp only [originBox, S1, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, e0,
      MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  have hpre1 : S1 = e1 ⁻¹' (Set.Icc (-5 : ℝ) 5 ×ˢ ((7 / 10 : ℝ) • stdSimplex k)) := by
    ext y
    simp only [S1, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, e1,
      MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  have hsmul_meas : MeasurableSet ((7 / 10 : ℝ) • stdSimplex k) :=
    ((isClosed_stdSimplex k).smul_of_ne_zero (by norm_num : (7 / 10 : ℝ) ≠ 0)).measurableSet
  have hS1_meas : MeasurableSet S1 := by
    rw [hpre1]
    exact (measurableSet_Icc.prod hsmul_meas).preimage e1.measurable
  rw [hpre0, hmp0.measure_preimage (measurableSet_Icc.prod hS1_meas).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  rw [hpre1, hmp1.measure_preimage (measurableSet_Icc.prod hsmul_meas).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  rw [Real.volume_Icc, Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 7 / 10)]
  rw [Module.finrank_fin_fun, volume_stdSimplex k]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (7 / 10 : ℝ) ^ k)]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (5 : ℝ) - (-5 : ℝ))]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (5 : ℝ) - (-5 : ℝ))]
  congr 1
  ring

lemma toReal_volume_originBox (k : ℕ) :
    (volume (originBox k)).toReal =
      (1600 * (k + 2 : ℝ) * (k + 1 : ℝ) * (7 / 10 : ℝ) ^ k) * (volume (baseSimplex k)).toReal := by
  rw [volume_originBox, volume_baseSimplex]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℝ) * (k + 1 : ℝ)) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring
  rw [hfac]
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hkfac]
  ring

/-! ### Stage 2: Combinatorics, Polytope Properties, and Nonempty Interior -/

def cubeSet (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => ({0, 1} : Finset ℤ))

lemma mem_cubeSet {n : ℕ} {z : Fin n → ℤ} :
    z ∈ cubeSet n ↔ ∀ i, z i = 0 ∨ z i = 1 := by
  simp [cubeSet, Fintype.mem_piFinset]

lemma card_cubeSet (n : ℕ) : (cubeSet n).card = 2 ^ n := by
  simp [cubeSet, Fintype.card_piFinset]

lemma zero_mem_cubeSet (n : ℕ) : (0 : Fin n → ℤ) ∈ cubeSet n := by
  rw [mem_cubeSet]
  intro i
  left
  rfl

def heavySet (m : ℕ) : Finset (Fin (3 + m) → ℤ) :=
  (cubeSet (3 + m)).erase 0

lemma mem_heavySet {m : ℕ} {z : Fin (3 + m) → ℤ} :
    z ∈ heavySet m ↔ z ≠ 0 ∧ ∀ i, z i = 0 ∨ z i = 1 := by
  simp [heavySet, mem_cubeSet]

lemma card_heavySet (m : ℕ) : (heavySet m).card = 2 ^ (3 + m) - 1 := by
  rw [heavySet, Finset.card_erase_of_mem (zero_mem_cubeSet (3 + m)), card_cubeSet]

def pairPt (c : Fin 3) (m : ℕ) (j : Fin m) : Fin (3 + m) → ℤ :=
  fun i => if i.val = c.val ∨ i.val = 3 + j.val then 1 else 0

lemma pairPt_mem_heavySet (c : Fin 3) (m : ℕ) (j : Fin m) :
    pairPt c m j ∈ heavySet m := by
  rw [mem_heavySet]
  refine ⟨?_, fun i => ?_⟩
  · intro h0
    have := congrFun h0 ⟨c.val, by omega⟩
    simp [pairPt] at this
  · dsimp [pairPt]
    split_ifs <;> simp

lemma pairPt_inj (c c' : Fin 3) (m : ℕ) (j j' : Fin m)
    (h : pairPt c m j = pairPt c' m j') : c = c' ∧ j = j' := by
  have hc : pairPt c' m j' ⟨c.val, by omega⟩ = 1 := by
    rw [← h]
    simp [pairPt]
  have hj : pairPt c' m j' ⟨3 + j.val, by omega⟩ = 1 := by
    rw [← h]
    simp [pairPt]
  simp only [pairPt] at hc hj
  split_ifs at hc with h1
  · have hc_eq : c.val = c'.val := by omega
    have hc' : c = c' := Fin.ext hc_eq
    split_ifs at hj with h2
    · have hj_eq : j.val = j'.val := by omega
      exact ⟨hc', Fin.ext hj_eq⟩
    · simp at hj
  · simp at hc

lemma sum_pairPt (c : Fin 3) (m : ℕ) (j : Fin m) :
    ∑ i : Fin (3 + m), (pairPt c m j i : ℝ) = 2 := by
  let ic : Fin (3 + m) := ⟨c.val, by omega⟩
  let ij : Fin (3 + m) := ⟨3 + j.val, by omega⟩
  have hdisj : ic ≠ ij := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [ic, ij] at hval
    omega
  have hfun : (fun i : Fin (3 + m) => (pairPt c m j i : ℝ)) =
      fun i => (if i = ic then (1 : ℝ) else 0) + (if i = ij then (1 : ℝ) else 0) := by
    ext i
    dsimp [pairPt]
    by_cases h1 : i = ic
    · have hne : ic ≠ ij := hdisj
      simp [h1, hne, ic]
    · by_cases h2 : i = ij
      · have hne : ij ≠ ic := hdisj.symm
        simp [h2, hne, ij]
      · have h1v : i.val ≠ c.val := fun hv => h1 (Fin.ext hv)
        have h2v : i.val ≠ 3 + j.val := fun hv => h2 (Fin.ext hv)
        simp [h1, h2, h1v, h2v]
  rw [hfun, Finset.sum_add_distrib]
  simp
  norm_num

def pairGroup (c : Fin 3) (m : ℕ) : Finset (Fin (3 + m) → ℤ) :=
  Finset.univ.image (pairPt c m)

lemma card_pairGroup (c : Fin 3) (m : ℕ) : (pairGroup c m).card = m := by
  rw [pairGroup, Finset.card_image_of_injective _ (fun j j' h => (pairPt_inj c c m j j' h).2)]
  simp

lemma pairGroup_disjoint (c c' : Fin 3) (m : ℕ) (h : c ≠ c') :
    Disjoint (pairGroup c m) (pairGroup c' m) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hp' with ⟨j', _, hjj'⟩
  exact h (pairPt_inj c' c m j' j hjj').1.symm

def pairSet (m : ℕ) : Finset (Fin (3 + m) → ℤ) :=
  pairGroup 0 m ∪ pairGroup 1 m ∪ pairGroup 2 m

lemma pairSet_subset_heavySet (m : ℕ) : pairSet m ⊆ heavySet m := by
  intro p hp
  simp only [pairSet, Finset.mem_union, pairGroup, Finset.mem_image, Finset.mem_univ,
    true_and] at hp
  rcases hp with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩ <;> exact pairPt_mem_heavySet _ m j

lemma card_pairSet (m : ℕ) : (pairSet m).card = 3 * m := by
  have h01 : Disjoint (pairGroup 0 m) (pairGroup 1 m) :=
    pairGroup_disjoint 0 1 m (by decide)
  have h02 : Disjoint (pairGroup 0 m) (pairGroup 2 m) :=
    pairGroup_disjoint 0 2 m (by decide)
  have h12 : Disjoint (pairGroup 1 m) (pairGroup 2 m) :=
    pairGroup_disjoint 1 2 m (by decide)
  rw [pairSet, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩)]
  rw [Finset.card_union_of_disjoint h01, card_pairGroup, card_pairGroup, card_pairGroup]
  ring

def negPairGroup (c : Fin 3) (m : ℕ) : Finset (Fin (3 + m) → ℤ) :=
  (pairGroup c m).image (- ·)

def negPairSet (m : ℕ) : Finset (Fin (3 + m) → ℤ) :=
  (pairSet m).image (- ·)

lemma negPairSet_eq_union (m : ℕ) :
    negPairSet m = negPairGroup 0 m ∪ negPairGroup 1 m ∪ negPairGroup 2 m := by
  simp only [negPairSet, negPairGroup, pairSet, Finset.image_union]

lemma card_negPairGroup (c : Fin 3) (m : ℕ) : (negPairGroup c m).card = m := by
  rw [negPairGroup, Finset.card_image_of_injective _ neg_injective, card_pairGroup]

lemma card_negPairSet (m : ℕ) : (negPairSet m).card = 3 * m := by
  rw [negPairSet, Finset.card_image_of_injective _ neg_injective, card_pairSet]

lemma mem_negPairSet_vals {m : ℕ} {z : Fin (3 + m) → ℤ} (hz : z ∈ negPairSet m) :
    (∃ c j, z = -pairPt c m j) ∧ (∀ i, z i = 0 ∨ z i = -1) ∧ z ≠ 0 := by
  rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
  simp only [pairSet, Finset.mem_union, pairGroup, Finset.mem_image, Finset.mem_univ,
    true_and] at hp
  have hc : ∃ c j, p = pairPt c m j := by
    rcases hp with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨0, j, rfl⟩
    · exact ⟨1, j, rfl⟩
    · exact ⟨2, j, rfl⟩
  rcases hc with ⟨c, j, rfl⟩
  refine ⟨⟨c, j, rfl⟩, fun i => ?_, ?_⟩
  · dsimp [pairPt]
    by_cases h : i.val = c.val ∨ i.val = 3 + j.val
    · simp [h]
    · simp [h]
  · intro h0
    have := congrFun h0 ⟨c.val, by omega⟩
    simp [pairPt] at this

lemma disjoint_heavySet_negPairSet (m : ℕ) : Disjoint (heavySet m) (negPairSet m) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_heavySet] at hz1
  obtain ⟨⟨c, j, rfl⟩, hvals, _⟩ := mem_negPairSet_vals hz2
  have hc := hz1.2 ⟨c.val, by omega⟩
  simp [pairPt] at hc

lemma zero_notMem_heavySet (m : ℕ) : (0 : Fin (3 + m) → ℤ) ∉ heavySet m := by
  simp [heavySet]

lemma zero_notMem_negPairSet (m : ℕ) : (0 : Fin (3 + m) → ℤ) ∉ negPairSet m := by
  intro h
  exact (mem_negPairSet_vals h).2.2 rfl

noncomputable def baseVertex (k : ℕ) : Fin (k + 3) → (Fin (k + 2) → ℝ) :=
  Fin.cases 0 (fun j => (scaleVec k j)⁻¹ • Pi.single j 1)

lemma baseVertex_mem_baseSimplex (k : ℕ) (idx : Fin (k + 3)) :
    baseVertex k idx ∈ baseSimplex k := by
  refine Fin.cases ?_ (fun j => ?_) idx
  · simp [baseSimplex, baseVertex]
  · refine ⟨fun i => ?_, ?_⟩
    · dsimp [baseVertex]
      by_cases hij : i = j
      · subst hij; simp [(scaleVec_pos k i).le]
      · simp [Pi.single_eq_of_ne hij]
    · dsimp [baseVertex]
      have hsum : ∑ i : Fin (k + 2), scaleVec k i * ((scaleVec k j)⁻¹ * (Pi.single j (1 : ℝ) : Fin (k + 2) → ℝ) i) = 1 := by
        have : ∀ i : Fin (k + 2),
            scaleVec k i * ((scaleVec k j)⁻¹ * (Pi.single j (1 : ℝ) : Fin (k + 2) → ℝ) i) =
              if i = j then 1 else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij
            have hs := (scaleVec_pos k i).ne'
            simp [hs]
          · simp [hij]
        simp_rw [this]
        simp
      simpa using hsum.le

lemma baseSimplex_eq_convexHull (k : ℕ) :
    baseSimplex k = convexHull ℝ (Set.range (baseVertex k)) := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨hy0, hsum⟩
    let s := ∑ j : Fin (k + 2), scaleVec k j * y j
    let w : Fin (k + 3) → ℝ := Fin.cases (1 - s) (fun j => scaleVec k j * y j)
    have hw_nonneg : ∀ idx ∈ Finset.univ, 0 ≤ w idx := by
      intro idx _
      refine Fin.cases ?_ (fun j => ?_) idx
      · dsimp [w, s]
        linarith
      · dsimp [w]
        exact mul_nonneg (scaleVec_pos k j).le (hy0 j)
    have hw_sum : ∑ idx : Fin (k + 3), w idx = 1 := by
      rw [Fin.sum_univ_succ]
      dsimp [w, s]
      ring
    have hcm : Finset.univ.centerMass w (baseVertex k) = y := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      rw [Fin.sum_univ_succ]
      simp only [w, baseVertex, Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add]
      ext i
      rw [Finset.sum_apply]
      have hterm : ∀ j : Fin (k + 2),
          ((scaleVec k j * y j) • ((scaleVec k j)⁻¹ • Pi.single j (1 : ℝ))) i =
            if j = i then y i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          have hs := (scaleVec_pos k j).ne'
          simp [smul_eq_mul]
          field_simp [hs]
        · simp [hji]
      simp_rw [hterm]
      simp
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull _ hw_nonneg (by rw [hw_sum]; norm_num)
      (fun idx _ => Set.mem_range_self idx)
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨idx, rfl⟩
      exact baseVertex_mem_baseSimplex k idx
    · rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      refine ⟨fun j => add_nonneg (mul_nonneg ha.le (hx.1 j)) (mul_nonneg hb.le (hy.1 j)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsplit : ∑ j : Fin (k + 2), scaleVec k j * (a * x j + b * y j) =
          a * (∑ j, scaleVec k j * x j) + b * (∑ j, scaleVec k j * y j) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (scaleVec k _) a,
          mul_comm (scaleVec k _) b, mul_assoc, ← Finset.mul_sum]
      rw [hsplit]
      nlinarith [hx.2, hy.2]

noncomputable def shift2 : Bool → Bool → Bool → ℝ × ℝ
  | false, false, false => (0, 0)
  | true,  false, false => (23 / 5, -12 / 5)
  | false, true,  false => (-12 / 5, 23 / 5)
  | false, false, true  => (-12 / 5, -12 / 5)
  | true,  true,  false => (12 / 5, 12 / 5)
  | true,  false, true  => (12 / 5, -23 / 5)
  | false, true,  true  => (-23 / 5, 12 / 5)
  | true,  true,  true  => (0, 0)

noncomputable def shiftVec {m : ℕ} (k : ℕ) (z : Fin (3 + m) → ℤ) : Fin (k + 2) → ℝ :=
  fun j =>
    let q := shift2 (decide (z ⟨0, by omega⟩ = 1)) (decide (z ⟨1, by omega⟩ = 1))
      (decide (z ⟨2, by omega⟩ = 1))
    if j.val = 0 then q.1 else if j.val = 1 then q.2 else 0

lemma shift2_bounds (b0 b1 b2 : Bool) :
    (shift2 b0 b1 b2).1 ∈ Set.Icc (-23 / 5 : ℝ) (23 / 5) ∧
    (shift2 b0 b1 b2).2 ∈ Set.Icc (-23 / 5 : ℝ) (23 / 5) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [shift2] <;> constructor <;> norm_num

lemma shiftVec_coord_bounds {m : ℕ} (k : ℕ) (z : Fin (3 + m) → ℤ) (j : Fin (k + 2)) :
    shiftVec k z j ∈ Set.Icc (-23 / 5 : ℝ) (23 / 5) := by
  dsimp [shiftVec]
  have hb := shift2_bounds (decide (z ⟨0, by omega⟩ = 1)) (decide (z ⟨1, by omega⟩ = 1))
    (decide (z ⟨2, by omega⟩ = 1))
  split_ifs
  · exact hb.1
  · exact hb.2
  · exact ⟨by norm_num, by norm_num⟩

lemma shiftVec_tail_zero {m : ℕ} (k : ℕ) (z : Fin (3 + m) → ℤ) (j : Fin k) :
    shiftVec k z j.succ.succ = 0 := by
  simp [shiftVec]

def heavyFiber {m : ℕ} (k : ℕ) (z : Fin (3 + m) → ℤ) : Set (Fin (k + 2) → ℝ) :=
  shiftVec k z +ᵥ baseSimplex k

def lightFiber (k : ℕ) : Set (Fin (k + 2) → ℝ) :=
  (1 / 10 : ℝ) • baseSimplex k

def vertexSet (m k : ℕ) : Set (Point (3 + m) (k + 2)) :=
  (⋃ z ∈ heavySet m, ⋃ idx : Fin (k + 3), {mixedPoint z (shiftVec k z + baseVertex k idx)}) ∪
  (⋃ z ∈ negPairSet m, ⋃ idx : Fin (k + 3), {mixedPoint z ((1 / 10 : ℝ) • baseVertex k idx)})

lemma finite_vertexSet (m k : ℕ) : (vertexSet m k).Finite := by
  refine Set.Finite.union ?_ ?_
  · exact (heavySet m).finite_toSet.biUnion fun _ _ => Set.finite_iUnion fun _ => Set.finite_singleton _
  · exact (negPairSet m).finite_toSet.biUnion fun _ _ => Set.finite_iUnion fun _ => Set.finite_singleton _

def counterBody (m k : ℕ) : Set (Point (3 + m) (k + 2)) :=
  convexHull ℝ (vertexSet m k)

lemma isCompact_counterBody (m k : ℕ) : IsCompact (counterBody m k) :=
  (finite_vertexSet m k).isCompact_convexHull ℝ

lemma convex_counterBody (m k : ℕ) : Convex ℝ (counterBody m k) :=
  convex_convexHull ℝ _

lemma heavyFiber_subset_counterBody {m k : ℕ} {z : Fin (3 + m) → ℤ} (hz : z ∈ heavySet m) :
    ∀ y ∈ heavyFiber k z, mixedPoint z y ∈ counterBody m k := by
  intro y hy
  rcases hy with ⟨t, ht, rfl⟩
  rw [baseSimplex_eq_convexHull] at ht
  let f : (Fin (k + 2) → ℝ) →ᵃ[ℝ] Point (3 + m) (k + 2) :=
    { toFun := fun t' => mixedPoint z (shiftVec k z + t')
      linear :=
        { toFun := fun t' => (0, t')
          map_add' := fun a b => by ext <;> simp
          map_smul' := fun c a => by ext <;> simp }
      map_vadd' := fun p v => by
        ext i
        · simp [mixedPoint]
        · simp [mixedPoint, add_comm, add_left_comm] }
  have himg := f.image_convexHull (Set.range (baseVertex k))
  have hmem : mixedPoint z (shiftVec k z +ᵥ t) ∈ f '' convexHull ℝ (Set.range (baseVertex k)) :=
    ⟨t, ht, rfl⟩
  rw [himg] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
  refine Set.mem_union_left _ ?_
  exact Set.mem_iUnion₂.mpr ⟨z, hz, Set.mem_iUnion.mpr ⟨idx, rfl⟩⟩

lemma lightFiber_subset_counterBody {m k : ℕ} {z : Fin (3 + m) → ℤ} (hz : z ∈ negPairSet m) :
    ∀ y ∈ lightFiber k, mixedPoint z y ∈ counterBody m k := by
  intro y hy
  rcases hy with ⟨t, ht, rfl⟩
  rw [baseSimplex_eq_convexHull] at ht
  let f : (Fin (k + 2) → ℝ) →ᵃ[ℝ] Point (3 + m) (k + 2) :=
    { toFun := fun t' => mixedPoint z ((1 / 10 : ℝ) • t')
      linear :=
        { toFun := fun t' => (0, (1 / 10 : ℝ) • t')
          map_add' := fun a b => by ext i <;> simp [mul_add]
          map_smul' := fun c a => by ext i <;> simp [mul_left_comm] }
      map_vadd' := fun p v => by
        ext i
        · simp [mixedPoint]
        · simp [mixedPoint] }
  have himg := f.image_convexHull (Set.range (baseVertex k))
  have hmem : mixedPoint z ((1 / 10 : ℝ) • t) ∈ f '' convexHull ℝ (Set.range (baseVertex k)) :=
    ⟨t, ht, rfl⟩
  rw [himg] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
  refine Set.mem_union_right _ ?_
  exact Set.mem_iUnion₂.mpr ⟨z, hz, Set.mem_iUnion.mpr ⟨idx, rfl⟩⟩

lemma baseSimplex_coord_bounds (k : ℕ) {t : Fin (k + 2) → ℝ} (ht : t ∈ baseSimplex k) :
    (t 0 ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
    (t 1 ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
    (∀ j : Fin k, t j.succ.succ ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : Fin (k + 2), t j ∈ Set.Icc (0 : ℝ) 1) := by
  rcases ht with ⟨ht0, hsum⟩
  have hsingle : ∀ j : Fin (k + 2), scaleVec k j * t j ≤ 1 := by
    intro j
    exact le_trans
      (Finset.single_le_sum (fun i _ => mul_nonneg (scaleVec_pos k i).le (ht0 i)) (Finset.mem_univ j))
      hsum
  have h0 : t 0 ≤ 1 / 4 := by
    have := hsingle 0
    simp [scaleVec] at this
    linarith
  have h1 : t 1 ≤ 1 / 4 := by
    have := hsingle 1
    simp [scaleVec] at this
    linarith
  refine ⟨⟨ht0 0, h0⟩, ⟨ht0 1, h1⟩, fun j => ?_, fun j => ?_⟩
  · have := hsingle j.succ.succ
    have hs : scaleVec k j.succ.succ = 1 := by simp [scaleVec]
    rw [hs, one_mul] at this
    exact ⟨ht0 _, this⟩
  · have := hsingle j
    have hs : 1 ≤ scaleVec k j := by dsimp [scaleVec]; split_ifs <;> norm_num
    exact ⟨ht0 j, le_trans (le_mul_of_one_le_left (ht0 j) hs) this⟩

lemma vertexSet_y_mem_Icc (m k : ℕ) :
    ∀ p ∈ vertexSet m k, ∀ j : Fin (k + 2), p.2 j ∈ Set.Icc (-5 : ℝ) 5 := by
  intro p hp j
  simp only [vertexSet, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at hp
  rcases hp with ⟨z, _, idx, rfl⟩ | ⟨z, _, idx, rfl⟩
  · have hb := baseSimplex_coord_bounds k (baseVertex_mem_baseSimplex k idx)
    have hs := shiftVec_coord_bounds k z j
    simp only [mixedPoint, Pi.add_apply]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq]
      have h0 := hb.1
      have hs0 := shiftVec_coord_bounds k z 0
      constructor <;> linarith [hs0.1, hs0.2, h0.1, h0.2]
    · by_cases hj1 : j.val = 1
      · have hj_eq : j = 1 := Fin.ext hj1
        rw [hj_eq]
        have h1 := hb.2.1
        have hs1 := shiftVec_coord_bounds k z 1
        constructor <;> linarith [hs1.1, hs1.2, h1.1, h1.2]
      · have hsz : shiftVec k z j = 0 := by simp [shiftVec, hj0, hj1]
        rw [hsz, zero_add]
        have hbv := hb.2.2.2 j
        constructor <;> linarith [hbv.1, hbv.2]
  · have hb := baseSimplex_coord_bounds k (baseVertex_mem_baseSimplex k idx)
    have hj := hb.2.2.2 j
    simp only [mixedPoint, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith [hj.1, hj.2]

lemma counterBody_y_mem_Icc (m k : ℕ) :
    ∀ p ∈ counterBody m k, ∀ j : Fin (k + 2), p.2 j ∈ Set.Icc (-5 : ℝ) 5 := by
  intro p hp j
  have hconv : Convex ℝ {q : Point (3 + m) (k + 2) | ∀ j, q.2 j ∈ Set.Icc (-5 : ℝ) 5} := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab i
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Set.mem_Icc] at hx hy ⊢
    constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  exact convexHull_min (fun q hq j => vertexSet_y_mem_Icc m k q hq j) hconv hp j

lemma interior_counterBody_nonempty (m k : ℕ) (hm : 1 ≤ m) :
    (interior (counterBody m k)).Nonempty := by
  let pstar : Fin (3 + m) → ℤ := pairPt 0 m ⟨0, hm⟩
  have hpstar_heavy : pstar ∈ heavySet m := pairPt_mem_heavySet 0 m ⟨0, hm⟩
  have hpstar_neg : -pstar ∈ negPairSet m := by
    rw [negPairSet]
    refine Finset.mem_image.mpr ⟨pstar, ?_, rfl⟩
    simp only [pairSet, Finset.mem_union, pairGroup, Finset.mem_image, Finset.mem_univ, true_and]
    left; left
    exact ⟨⟨0, hm⟩, rfl⟩
  let e : Fin (3 + m) → (Fin (3 + m) → ℤ) := fun i => Pi.single i 1
  have he_heavy : ∀ i, e i ∈ heavySet m := by
    intro i
    rw [mem_heavySet]
    refine ⟨?_, fun j => ?_⟩
    · intro h0
      have := congrFun h0 i
      simp [e] at this
    · dsimp [e]
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
  let t0 : (Fin (3 + m) → ℝ) → ℝ := fun x => 1 - ∑ i, x i
  let w : (Fin (3 + m) → ℝ) → ℝ := fun x => 1 - (9 / 20 : ℝ) * t0 x
  let c : (Fin (3 + m) → ℝ) → (Fin (k + 2) → ℝ) :=
    fun x => (t0 x / 2) • shiftVec k pstar + ∑ i, x i • shiftVec k (e i)
  let U : Set (Point (3 + m) (k + 2)) :=
    {p | (∀ i, 0 < p.1 i) ∧ ∑ i, p.1 i < 1 ∧
      (∀ j, 0 < ((w p.1)⁻¹ • (p.2 - c p.1)) j) ∧
      ∑ j, scaleVec k j * ((w p.1)⁻¹ • (p.2 - c p.1)) j < 1}
  have hcont_t0 : Continuous (fun p : Point (3 + m) (k + 2) => t0 p.1) :=
    continuous_const.sub (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)
  have hcont_w : Continuous (fun p : Point (3 + m) (k + 2) => w p.1) :=
    continuous_const.sub (continuous_const.mul hcont_t0)
  have hcont_c : Continuous (fun p : Point (3 + m) (k + 2) => c p.1) := by
    refine Continuous.add ((hcont_t0.div_const 2).smul continuous_const) ?_
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul continuous_const
  have hw_pos : ∀ p : Point (3 + m) (k + 2), (∀ i, 0 < p.1 i) → ∑ i, p.1 i < 1 →
      11 / 20 < w p.1 := by
    intro p hp1 hp2
    have hsum_pos : 0 < ∑ i, p.1 i :=
      Finset.sum_pos (fun i _ => hp1 i) Finset.univ_nonempty
    dsimp [w, t0]
    linarith
  let U1 : Set (Point (3 + m) (k + 2)) :=
    {p | (∀ i, 0 < p.1 i) ∧ ∑ i, p.1 i < 1}
  have hU1_open : IsOpen U1 := by
    have ha : IsOpen (⋂ i : Fin (3 + m), {p : Point (3 + m) (k + 2) | 0 < p.1 i}) :=
      isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
    have ha' : {p : Point (3 + m) (k + 2) | ∀ i, 0 < p.1 i} =
        ⋂ i : Fin (3 + m), {p : Point (3 + m) (k + 2) | 0 < p.1 i} := by
      ext p; simp
    have hb : IsOpen {p : Point (3 + m) (k + 2) | ∑ i, p.1 i < 1} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst) continuous_const
    rw [← ha'] at ha
    exact ha.inter hb
  let q : Point (3 + m) (k + 2) → Fin (k + 2) → ℝ :=
    fun p => (w p.1)⁻¹ • (p.2 - c p.1)
  have hcontOn_q : ContinuousOn q U1 := by
    have h1 : ContinuousOn (fun p : Point (3 + m) (k + 2) => (w p.1)⁻¹) U1 :=
      hcont_w.continuousOn.inv₀ fun p hp => by linarith [hw_pos p hp.1 hp.2]
    exact h1.smul (continuous_snd.continuousOn.sub hcont_c.continuousOn)
  have hU_open : IsOpen U := by
    have hU_eq : U = U1 ∩ q ⁻¹'
        ({y : Fin (k + 2) → ℝ | (∀ j, 0 < y j) ∧ ∑ j, scaleVec k j * y j < 1}) := by
      ext p
      simp only [U, U1, q, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, h2⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨h1, h2, h3, h4⟩
    have hS_open : IsOpen {y : Fin (k + 2) → ℝ | (∀ j, 0 < y j) ∧ ∑ j, scaleVec k j * y j < 1} := by
      have ha : IsOpen (⋂ j : Fin (k + 2), {y : Fin (k + 2) → ℝ | 0 < y j}) :=
        isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
      have ha' : {y : Fin (k + 2) → ℝ | ∀ j, 0 < y j} =
          ⋂ j : Fin (k + 2), {y : Fin (k + 2) → ℝ | 0 < y j} := by
        ext y; simp
      have hb : IsOpen {y : Fin (k + 2) → ℝ | ∑ j, scaleVec k j * y j < 1} :=
        isOpen_lt (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
          continuous_const
      rw [← ha'] at ha
      exact ha.inter hb
    rw [hU_eq]
    exact hcontOn_q.isOpen_inter_preimage hU1_open hS_open
  have hU_sub : U ⊆ counterBody m k := by
    rintro ⟨x, y⟩ ⟨hx_pos, hx_sum, hy'_pos, hy'_sum⟩
    let y' : Fin (k + 2) → ℝ := (w x)⁻¹ • (y - c x)
    have hy'_mem : y' ∈ baseSimplex k := ⟨fun j => (hy'_pos j).le, hy'_sum.le⟩
    have hw_ne : w x ≠ 0 := by
      have := hw_pos (x, y) hx_pos hx_sum
      linarith
    have hy_eq : y = c x + w x • y' := by
      dsimp [y']
      rw [smul_smul, mul_inv_cancel₀ hw_ne, one_smul]
      abel
    have hp0_mem : mixedPoint (0 : Fin (3 + m) → ℤ)
        ((1 / 2 : ℝ) • shiftVec k pstar + (11 / 20 : ℝ) • y') ∈ counterBody m k := by
      have h1 : mixedPoint pstar (shiftVec k pstar + y') ∈ counterBody m k :=
        heavyFiber_subset_counterBody hpstar_heavy _ ⟨y', hy'_mem, rfl⟩
      have h2 : mixedPoint (-pstar) ((1 / 10 : ℝ) • y') ∈ counterBody m k :=
        lightFiber_subset_counterBody hpstar_neg _ ⟨y', hy'_mem, rfl⟩
      have hcomb := (convex_counterBody m k) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hcomb using 1
      ext i
      · simp [mixedPoint]
      · simp [mixedPoint, smul_add, smul_smul]
        ring
    have hpi_mem : ∀ i : Fin (3 + m),
        mixedPoint (e i) (shiftVec k (e i) + y') ∈ counterBody m k :=
      fun i => heavyFiber_subset_counterBody (he_heavy i) _ ⟨y', hy'_mem, rfl⟩
    let idxFin := Option (Fin (3 + m))
    let pts : idxFin → Point (3 + m) (k + 2) := fun a =>
      Option.elim a (mixedPoint 0 ((1 / 2 : ℝ) • shiftVec k pstar + (11 / 20 : ℝ) • y'))
        (fun i => mixedPoint (e i) (shiftVec k (e i) + y'))
    let wt : idxFin → ℝ := fun a => Option.elim a (t0 x) x
    have hwt_nonneg : ∀ a ∈ (Finset.univ : Finset idxFin), 0 ≤ wt a := by
      intro a _
      cases a with
      | none => dsimp [wt, t0]; linarith
      | some i => exact (hx_pos i).le
    have hwt_sum : ∑ a : idxFin, wt a = 1 := by
      rw [Fintype.sum_option]
      dsimp [wt, t0]
      ring
    have hcm : Finset.univ.centerMass wt pts = (x, y) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum, Fintype.sum_option]
      ext i
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
        have hnone : (wt none • (pts none).1) i = 0 := by simp [wt, pts, mixedPoint]
        have hsome : ∀ j : Fin (3 + m), (wt (some j) • (pts (some j)).1) i =
            if j = i then x i else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp [wt, pts, mixedPoint, e]
          · simp [wt, pts, mixedPoint, e, hji]
        rw [hnone, zero_add]
        simp_rw [hsome]
        simp
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
        dsimp [wt, pts, mixedPoint]
        rw [hy_eq]
        have h1 : t0 x • ((1 / 2 : ℝ) • shiftVec k pstar + (11 / 20 : ℝ) • y') +
            ∑ j : Fin (3 + m), x j • (shiftVec k (e j) + y') =
            ((t0 x / 2) • shiftVec k pstar + ∑ j, x j • shiftVec k (e j)) +
            ((11 / 20 : ℝ) * t0 x + ∑ j, x j) • y' := by
          simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
          ext r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hcoef : (11 / 20 : ℝ) * t0 x + ∑ j, x j = w x := by
          dsimp [w, t0]
          ring
        have hsum_eq : t0 x • ((1 / 2 : ℝ) • shiftVec k pstar + (11 / 20 : ℝ) • y') +
            ∑ j : Fin (3 + m), x j • (shiftVec k (e j) + y') = c x + w x • y' := by
          rw [h1, hcoef]
        exact congrFun hsum_eq i
    have hmem_hull : Finset.univ.centerMass wt pts ∈ counterBody m k := by
      refine (convex_counterBody m k).centerMass_mem hwt_nonneg (by rw [hwt_sum]; norm_num) ?_
      intro a _
      cases a with
      | none => exact hp0_mem
      | some i => exact hpi_mem i
    rwa [hcm] at hmem_hull
  have hU_nonempty : U.Nonempty := by
    let xstar : Fin (3 + m) → ℝ := fun _ => 1 / (3 + m + 1 : ℝ)
    let y'star : Fin (k + 2) → ℝ := fun j => (scaleVec k j)⁻¹ * (1 / (k + 3 : ℝ))
    let ystar : Fin (k + 2) → ℝ := c xstar + w xstar • y'star
    refine ⟨(xstar, ystar), ?_⟩
    have hx_pos : ∀ i, 0 < xstar i := fun _ => by positivity
    have hx_sum : ∑ i : Fin (3 + m), xstar i < 1 := by
      simp only [xstar, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hden : (0 : ℝ) < (3 + m + 1 : ℝ) := by positivity
      rw [mul_one_div, div_lt_one hden]
      push_cast
      linarith
    have hw_ne : w xstar ≠ 0 := by
      linarith [hw_pos (xstar, ystar) hx_pos hx_sum]
    have hq_eq : (w xstar)⁻¹ • (ystar - c xstar) = y'star := by
      dsimp [ystar]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hw_ne, one_smul]
    refine ⟨hx_pos, hx_sum, ?_, ?_⟩
    · rw [hq_eq]
      intro j
      exact mul_pos (inv_pos.mpr (scaleVec_pos k j)) (by positivity)
    · rw [hq_eq]
      have hterm : ∀ j : Fin (k + 2), scaleVec k j * y'star j = 1 / (k + 3 : ℝ) := by
        intro j
        dsimp [y'star]
        have hs := (scaleVec_pos k j).ne'
        field_simp [hs]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hden : (0 : ℝ) < (k + 3 : ℝ) := by positivity
      rw [mul_one_div, div_lt_one hden]
      push_cast
      linarith
  rcases hU_nonempty with ⟨p, hp⟩
  exact ⟨p, mem_interior.mpr ⟨U, hU_sub, hU_open, hp⟩⟩

/-! ### Stage 3: Exact Fiber Characterization & Total Mixed Volume -/

lemma mem_counterBody_rep {m k : ℕ} {p : Point (3 + m) (k + 2)} (hp : p ∈ counterBody m k) :
    ∃ (ι : Type) (t : Finset ι) (w : ι → ℝ) (q : ι → Point (3 + m) (k + 2)),
      (∀ a ∈ t, 0 ≤ w a) ∧ ∑ a ∈ t, w a = 1 ∧ (∀ a ∈ t, q a ∈ vertexSet m k) ∧
      t.centerMass w q = p := by
  rw [counterBody, convexHull_eq] at hp
  exact hp

lemma vertexSet_z_coord_range {m k : ℕ} {q : Point (3 + m) (k + 2)} (hq : q ∈ vertexSet m k) :
    ∃ z : Fin (3 + m) → ℤ, (z ∈ heavySet m ∨ z ∈ negPairSet m) ∧
      (∀ i, q.1 i = (z i : ℝ)) ∧
      (z ∈ heavySet m → q.2 ∈ heavyFiber k z) ∧
      (z ∈ negPairSet m → q.2 ∈ lightFiber k) := by
  simp only [vertexSet, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at hq
  rcases hq with ⟨z, hz, idx, rfl⟩ | ⟨z, hz, idx, rfl⟩
  · refine ⟨z, Or.inl hz, fun _ => rfl, ?_, ?_⟩
    · intro _
      exact ⟨baseVertex k idx, baseVertex_mem_baseSimplex k idx, rfl⟩
    · intro hz'
      exact False.elim (Finset.disjoint_left.mp (disjoint_heavySet_negPairSet m) hz hz')
  · refine ⟨z, Or.inr hz, fun _ => rfl, ?_, ?_⟩
    · intro hz'
      exact False.elim (Finset.disjoint_left.mp (disjoint_heavySet_negPairSet m) hz' hz)
    · intro _
      exact ⟨baseVertex k idx, baseVertex_mem_baseSimplex k idx, rfl⟩

lemma counterBody_fst_mem_Icc {m k : ℕ} {p : Point (3 + m) (k + 2)} (hp : p ∈ counterBody m k)
    (i : Fin (3 + m)) : p.1 i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hconv : Convex ℝ {q : Point (3 + m) (k + 2) | ∀ i, q.1 i ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab j
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Set.mem_Icc] at hx hy ⊢
    constructor <;> nlinarith [(hx j).1, (hx j).2, (hy j).1, (hy j).2]
  have hsub : vertexSet m k ⊆ {q : Point (3 + m) (k + 2) | ∀ i, q.1 i ∈ Set.Icc (-1 : ℝ) 1} := by
    intro q hq j
    obtain ⟨z, hz_mem, hq1, _, _⟩ := vertexSet_z_coord_range hq
    rw [hq1 j]
    rcases hz_mem with hz | hz
    · rw [mem_heavySet] at hz
      rcases hz.2 j with h0 | h1
      · simp [h0]
      · simp [h1]
    · obtain ⟨_, hvals, _⟩ := mem_negPairSet_vals hz
      rcases hvals j with h0 | h1
      · simp [h0]
      · simp [h1]
  exact convexHull_min hsub hconv hp i

lemma mixedPoint_mem_counterBody_z_mem {m k : ℕ} {z : Fin (3 + m) → ℤ} {y : Fin (k + 2) → ℝ}
    (hy : mixedPoint z y ∈ counterBody m k) :
    z ∈ heavySet m ∨ z ∈ negPairSet m ∨ z = 0 := by
  have hbound : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1 := by
    intro i
    have hb := counterBody_fst_mem_Icc hy i
    simp only [mixedPoint, Set.mem_Icc] at hb
    have h1 : (-1 : ℤ) ≤ z i := by exact_mod_cast hb.1
    have h2 : z i ≤ (1 : ℤ) := by exact_mod_cast hb.2
    omega
  by_cases hz0 : z = 0
  · exact Or.inr (Or.inr hz0)
  · obtain ⟨ι, t, w, q, hw0, hw1, hq_mem, hcm⟩ := mem_counterBody_rep hy
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    by_cases hpos : ∃ i, z i = 1
    · rcases hpos with ⟨i0, hi0⟩
      have hi0_eq : ∑ a ∈ t, w a * (q a).1 i0 = 1 := by
        have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 i0) hcm
        simpa [mixedPoint, hi0, Finset.sum_apply, Prod.fst_sum] using this
      have hq_le : ∀ a ∈ t, (q a).1 i0 ≤ 1 := fun a ha =>
        (counterBody_fst_mem_Icc (subset_convexHull ℝ (vertexSet m k) (hq_mem a ha)) i0).2
      have h_force : ∀ a ∈ t, w a ≠ 0 → (q a).1 i0 = 1 := by
        intro a ha hwa
        have hwa_pos : 0 < w a := lt_of_le_of_ne (hw0 a ha) (Ne.symm hwa)
        by_contra hne
        have hlt : (q a).1 i0 < 1 := lt_of_le_of_ne (hq_le a ha) hne
        have hsum_lt : ∑ b ∈ t, w b * (q b).1 i0 < ∑ b ∈ t, w b * 1 := by
          refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hq_le b hb) (hw0 b hb)) ?_
          exact ⟨a, ha, mul_lt_mul_of_pos_left hlt hwa_pos⟩
        simp only [mul_one, hw1] at hsum_lt
        linarith
      left
      rw [mem_heavySet]
      refine ⟨hz0, fun i => ?_⟩
      rcases hbound i with hm1 | h0 | h1
      · exfalso
        have hi_eq : ∑ a ∈ t, w a * (q a).1 i = -1 := by
          have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 i) hcm
          simpa [mixedPoint, hm1, Finset.sum_apply, Prod.fst_sum] using this
        have hq_nonneg : ∀ a ∈ t, w a ≠ 0 → 0 ≤ (q a).1 i := by
          intro a ha hwa
          obtain ⟨z', hz', hq1, _, _⟩ := vertexSet_z_coord_range (hq_mem a ha)
          have h1 := h_force a ha hwa
          rw [hq1 i0] at h1
          have hz'1 : z' i0 = 1 := by exact_mod_cast h1
          rcases hz' with hz'h | hz'l
          · rw [mem_heavySet] at hz'h
            rw [hq1 i]
            rcases hz'h.2 i with h0' | h1'
            · simp [h0']
            · simp [h1']
          · obtain ⟨_, hvals, _⟩ := mem_negPairSet_vals hz'l
            rcases hvals i0 with h0' | hm1' <;> omega
        have hsum_nonneg : 0 ≤ ∑ a ∈ t, w a * (q a).1 i := by
          refine Finset.sum_nonneg fun a ha => ?_
          by_cases hwa : w a = 0
          · simp [hwa]
          · exact mul_nonneg (hw0 a ha) (hq_nonneg a ha hwa)
        linarith
      · exact Or.inl h0
      · exact Or.inr h1
    · push Not at hpos
      have hle0 : ∀ i, z i ≤ 0 := by
        intro i
        rcases hbound i with hm1 | h0 | h1
        · omega
        · omega
        · exact False.elim (hpos i h1)
      have hneg1 : ∃ i, z i = -1 := by
        by_contra hno
        push Not at hno
        apply hz0
        ext i
        have hli := hle0 i
        have hbi := hbound i
        have hni := hno i
        change z i = 0
        omega
      rcases hneg1 with ⟨i0, hi0⟩
      have hi0_eq : ∑ a ∈ t, w a * (q a).1 i0 = -1 := by
        have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 i0) hcm
        simpa [mixedPoint, hi0, Finset.sum_apply, Prod.fst_sum] using this
      have hq_ge : ∀ a ∈ t, -1 ≤ (q a).1 i0 := fun a ha =>
        (counterBody_fst_mem_Icc (subset_convexHull ℝ (vertexSet m k) (hq_mem a ha)) i0).1
      have h_force : ∀ a ∈ t, w a ≠ 0 → (q a).1 i0 = -1 := by
        intro a ha hwa
        have hwa_pos : 0 < w a := lt_of_le_of_ne (hw0 a ha) (Ne.symm hwa)
        by_contra hne
        have hgt : -1 < (q a).1 i0 := lt_of_le_of_ne (hq_ge a ha) (Ne.symm hne)
        have hsum_gt : -∑ b ∈ t, w b < ∑ b ∈ t, w b * (q b).1 i0 := by
          rw [← Finset.sum_neg_distrib]
          have hmul : (fun b => -w b) = fun b => w b * (-1 : ℝ) := funext fun b => by ring
          simp_rw [hmul]
          refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hq_ge b hb) (hw0 b hb)) ?_
          exact ⟨a, ha, mul_lt_mul_of_pos_left hgt hwa_pos⟩
        rw [hw1] at hsum_gt
        linarith
      have hactive_neg : ∀ a ∈ t, w a ≠ 0 → ∃ c j, (q a).1 = fun i => ((-pairPt c m j i : ℤ) : ℝ) := by
        intro a ha hwa
        obtain ⟨z', hz', hq1, _, _⟩ := vertexSet_z_coord_range (hq_mem a ha)
        have h1 := h_force a ha hwa
        rw [hq1 i0] at h1
        have hz'1 : z' i0 = -1 := by exact_mod_cast h1
        rcases hz' with hz'h | hz'l
        · rw [mem_heavySet] at hz'h
          rcases hz'h.2 i0 with h0' | h1' <;> omega
        · obtain ⟨⟨c, j, rfl⟩, _, _⟩ := mem_negPairSet_vals hz'l
          exact ⟨c, j, funext hq1⟩
      have hsum_top : ∑ c : Fin 3, (z ⟨c.val, by omega⟩ : ℝ) = -1 := by
        have hfst : ∀ c : Fin 3, (z ⟨c.val, by omega⟩ : ℝ) =
            ∑ a ∈ t, w a * (q a).1 ⟨c.val, by omega⟩ := by
          intro c
          have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 ⟨c.val, by omega⟩) hcm
          simpa [mixedPoint, Finset.sum_apply, Prod.fst_sum] using this.symm
        simp_rw [hfst]
        rw [Finset.sum_comm]
        have hterm : ∀ a ∈ t, ∑ c : Fin 3, w a * (q a).1 ⟨c.val, by omega⟩ = -w a := by
          intro a ha
          by_cases hwa : w a = 0
          · simp [hwa]
          · obtain ⟨c0, j0, hqa⟩ := hactive_neg a ha hwa
            rw [← Finset.mul_sum, hqa]
            have hsumc : ∑ c : Fin 3, ((-pairPt c0 m j0 ⟨c.val, by omega⟩ : ℤ) : ℝ) = -1 := by
              have hfun : (fun c : Fin 3 => ((-pairPt c0 m j0 ⟨c.val, by omega⟩ : ℤ) : ℝ)) =
                  fun c => if c = c0 then -1 else 0 := by
                ext c
                dsimp [pairPt]
                by_cases hcc0 : c = c0
                · subst hcc0; simp
                · have hne1 : c.val ≠ c0.val := fun h => hcc0 (Fin.ext h)
                  have hne2 : c.val ≠ 3 + j0.val := by omega
                  simp [hne1, hne2, hcc0]
              rw [hfun]
              simp
            rw [hsumc]
            ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hw1]
      have hsum_bot : ∑ j : Fin m, (z ⟨3 + j.val, by omega⟩ : ℝ) = -1 := by
        have hfst : ∀ j : Fin m, (z ⟨3 + j.val, by omega⟩ : ℝ) =
            ∑ a ∈ t, w a * (q a).1 ⟨3 + j.val, by omega⟩ := by
          intro j
          have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 ⟨3 + j.val, by omega⟩) hcm
          simpa [mixedPoint, Finset.sum_apply, Prod.fst_sum] using this.symm
        simp_rw [hfst]
        rw [Finset.sum_comm]
        have hterm : ∀ a ∈ t, ∑ j : Fin m, w a * (q a).1 ⟨3 + j.val, by omega⟩ = -w a := by
          intro a ha
          by_cases hwa : w a = 0
          · simp [hwa]
          · obtain ⟨c0, j0, hqa⟩ := hactive_neg a ha hwa
            rw [← Finset.mul_sum, hqa]
            have hsumj : ∑ j : Fin m, ((-pairPt c0 m j0 ⟨3 + j.val, by omega⟩ : ℤ) : ℝ) = -1 := by
              have hfun : (fun j : Fin m => ((-pairPt c0 m j0 ⟨3 + j.val, by omega⟩ : ℤ) : ℝ)) =
                  fun j => if j = j0 then -1 else 0 := by
                ext j
                dsimp [pairPt]
                by_cases hjj0 : j = j0
                · subst hjj0; simp
                · have hne1 : 3 + j.val ≠ c0.val := by omega
                  have hne2 : j.val ≠ j0.val := fun hv => hjj0 (Fin.ext hv)
                  have hne' : j ≠ j0 := hjj0
                  simp [hne1, hne2, hne']
              rw [hfun]
              simp
            rw [hsumj]
            ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, hw1]
      have hex_top : ∃ c : Fin 3, z ⟨c.val, by omega⟩ = -1 := by
        by_contra hno
        push Not at hno
        have hzero : ∀ c : Fin 3, (z ⟨c.val, by omega⟩ : ℝ) = 0 := by
          intro c
          have h1 := hle0 ⟨c.val, by omega⟩
          have h2 := hbound ⟨c.val, by omega⟩
          have h3 := hno c
          have hz_eq : z ⟨c.val, by omega⟩ = 0 := by omega
          simp [hz_eq]
        simp [hzero] at hsum_top
      have hex_bot : ∃ j : Fin m, z ⟨3 + j.val, by omega⟩ = -1 := by
        by_contra hno
        push Not at hno
        have hzero : ∀ j : Fin m, (z ⟨3 + j.val, by omega⟩ : ℝ) = 0 := by
          intro j
          have h1 := hle0 ⟨3 + j.val, by omega⟩
          have h2 := hbound ⟨3 + j.val, by omega⟩
          have h3 := hno j
          have hz_eq : z ⟨3 + j.val, by omega⟩ = 0 := by omega
          simp [hz_eq]
        simp [hzero] at hsum_bot
      rcases hex_top with ⟨c0, hc0⟩
      rcases hex_bot with ⟨j0, hj0⟩
      have huniq_top : ∀ c : Fin 3, c ≠ c0 → z ⟨c.val, by omega⟩ = 0 := by
        intro c hne
        by_contra hnz
        have hm1 : z ⟨c.val, by omega⟩ = -1 := by
          have := hle0 ⟨c.val, by omega⟩
          have := hbound ⟨c.val, by omega⟩
          omega
        have hsum_le : ∑ c' : Fin 3, (z ⟨c'.val, by omega⟩ : ℝ) ≤ -2 := by
          have hpair : ∑ c' ∈ ({c, c0} : Finset (Fin 3)), (z ⟨c'.val, by omega⟩ : ℝ) = -2 := by
            rw [Finset.sum_pair hne, hm1, hc0]
            norm_num
          have hadd := (Finset.sum_sdiff (Finset.subset_univ ({c, c0} : Finset (Fin 3)))
            (f := fun c' : Fin 3 => (z ⟨c'.val, by omega⟩ : ℝ))).symm
          have hsdiff_le : ∑ c' ∈ Finset.univ \ ({c, c0} : Finset (Fin 3)),
              (z ⟨c'.val, by omega⟩ : ℝ) ≤ 0 :=
            Finset.sum_nonpos fun c' _ => Int.cast_nonpos.mpr (hle0 _)
          linarith
        linarith
      have huniq_bot : ∀ j : Fin m, j ≠ j0 → z ⟨3 + j.val, by omega⟩ = 0 := by
        intro j hne
        by_contra hnz
        have hm1 : z ⟨3 + j.val, by omega⟩ = -1 := by
          have := hle0 ⟨3 + j.val, by omega⟩
          have := hbound ⟨3 + j.val, by omega⟩
          omega
        have hsum_le : ∑ j' : Fin m, (z ⟨3 + j'.val, by omega⟩ : ℝ) ≤ -2 := by
          have hpair : ∑ j' ∈ ({j, j0} : Finset (Fin m)), (z ⟨3 + j'.val, by omega⟩ : ℝ) = -2 := by
            rw [Finset.sum_pair hne, hm1, hj0]
            norm_num
          have hadd := (Finset.sum_sdiff (Finset.subset_univ ({j, j0} : Finset (Fin m)))
            (f := fun j' : Fin m => (z ⟨3 + j'.val, by omega⟩ : ℝ))).symm
          have hsdiff_le : ∑ j' ∈ Finset.univ \ ({j, j0} : Finset (Fin m)),
              (z ⟨3 + j'.val, by omega⟩ : ℝ) ≤ 0 :=
            Finset.sum_nonpos fun j' _ => Int.cast_nonpos.mpr (hle0 _)
          linarith
        linarith
      have hz_eq : z = -pairPt c0 m j0 := by
        ext i
        by_cases hi3 : i.val < 3
        · let c : Fin 3 := ⟨i.val, hi3⟩
          have hi_eq : i = ⟨c.val, by omega⟩ := Fin.ext rfl
          rw [hi_eq]
          by_cases hcc0 : c = c0
          · subst hcc0; simp [pairPt, hc0]
          · have hne : c.val ≠ c0.val := fun h => hcc0 (Fin.ext h)
            have hne2 : c.val ≠ 3 + j0.val := by omega
            simp [pairPt, hne, hne2, huniq_top c hcc0]
        · let j : Fin m := ⟨i.val - 3, by omega⟩
          have hi_eq : i = ⟨3 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi_eq]
          by_cases hjj0 : j = j0
          · have hj_eq : (⟨3 + j.val, by omega⟩ : Fin (3 + m)) = ⟨3 + j0.val, by omega⟩ :=
              Fin.ext (congrArg (fun x : Fin m => 3 + x.val) hjj0)
            rw [hj_eq]; simp [pairPt, hj0]
          · have hne1 : 3 + j.val ≠ c0.val := by omega
            have hne2 : j.val ≠ j0.val := fun hv => hjj0 (Fin.ext hv)
            simp [pairPt, hne1, hne2, huniq_bot j hjj0]
      right; left
      rw [hz_eq, negPairSet]
      refine Finset.mem_image.mpr ⟨pairPt c0 m j0, ?_, rfl⟩
      simp only [pairSet, Finset.mem_union, pairGroup, Finset.mem_image, Finset.mem_univ, true_and]
      fin_cases c0
      · exact Or.inl (Or.inl ⟨j0, rfl⟩)
      · exact Or.inl (Or.inr ⟨j0, rfl⟩)
      · exact Or.inr ⟨j0, rfl⟩

lemma fiber_eq_empty_of_not_mem {m k : ℕ} {z : Fin (3 + m) → ℤ}
    (h1 : z ∉ heavySet m) (h2 : z ∉ negPairSet m) (h3 : z ≠ 0) :
    {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k} = ∅ := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hy
  rcases mixedPoint_mem_counterBody_z_mem hy with ha | hb | hc
  · exact h1 ha
  · exact h2 hb
  · exact h3 hc

lemma fiber_heavy {m k : ℕ} {z : Fin (3 + m) → ℤ} (hz : z ∈ heavySet m) :
    {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k} = heavyFiber k z := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy
    obtain ⟨ι, t, w, q, hw0, hw1, hq_mem, hcm⟩ := mem_counterBody_rep hy
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    -- Fix `i0` with `z i0 = 1`; every active vertex must satisfy `(q a).1 i0 = 1` and thus lie in
    -- `heavySet m`, which then forces `(q a).1 = z` on every coordinate by extremality.
    have hz_ne := (mem_heavySet.mp hz).1
    have hzi : ∃ i0, z i0 = 1 := by
      by_contra hno
      push Not at hno
      apply hz_ne
      ext i
      rcases (mem_heavySet.mp hz).2 i with h0 | h1
      · exact h0
      · exact False.elim (hno i h1)
    rcases hzi with ⟨i0, hi0⟩
    have hi0_eq : ∑ a ∈ t, w a * (q a).1 i0 = 1 := by
      have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 i0) hcm
      simpa [mixedPoint, hi0, Finset.sum_apply, Prod.fst_sum] using this
    have hq_le : ∀ a ∈ t, (q a).1 i0 ≤ 1 := fun a ha =>
      (counterBody_fst_mem_Icc (subset_convexHull ℝ (vertexSet m k) (hq_mem a ha)) i0).2
    have h_active_heavy : ∀ a ∈ t, w a ≠ 0 → (q a).1 = fun i => (z i : ℝ) := by
      intro a ha hwa
      have hwa_pos : 0 < w a := lt_of_le_of_ne (hw0 a ha) (Ne.symm hwa)
      have h_all_heavy : ∀ b ∈ t, w b ≠ 0 → ∃ z' ∈ heavySet m, (q b).1 = fun i => (z' i : ℝ) := by
        intro b hb hwb
        have hwb_pos : 0 < w b := lt_of_le_of_ne (hw0 b hb) (Ne.symm hwb)
        have hqbi0 : (q b).1 i0 = 1 := by
          by_contra hne
          have hlt : (q b).1 i0 < 1 := lt_of_le_of_ne (hq_le b hb) hne
          have hsum_lt : ∑ c ∈ t, w c * (q c).1 i0 < ∑ c ∈ t, w c * 1 := by
            refine Finset.sum_lt_sum (fun c hc => mul_le_mul_of_nonneg_left (hq_le c hc) (hw0 c hc)) ?_
            exact ⟨b, hb, mul_lt_mul_of_pos_left hlt hwb_pos⟩
          simp only [mul_one, hw1] at hsum_lt
          linarith
        obtain ⟨z', hz', hq1, _, _⟩ := vertexSet_z_coord_range (hq_mem b hb)
        rw [hq1 i0] at hqbi0
        have hz'i0 : z' i0 = 1 := by exact_mod_cast hqbi0
        rcases hz' with hz'h | hz'l
        · exact ⟨z', hz'h, funext hq1⟩
        · obtain ⟨_, hvals, _⟩ := mem_negPairSet_vals hz'l
          rcases hvals i0 with h0' | hm1' <;> omega
      ext i
      have hi_eq : ∑ b ∈ t, w b * (q b).1 i = (z i : ℝ) := by
        have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 i) hcm
        simpa [mixedPoint, Finset.sum_apply, Prod.fst_sum] using this
      rcases (mem_heavySet.mp hz).2 i with h0 | h1
      · have hq_ge0 : ∀ b ∈ t, w b ≠ 0 → 0 ≤ (q b).1 i := by
          intro b hb hwb
          obtain ⟨z', hz'h, hqb⟩ := h_all_heavy b hb hwb
          rw [hqb]
          rcases (mem_heavySet.mp hz'h).2 i with h0' | h1'
          · simp [h0']
          · simp [h1']
        have hq_nonneg_term : ∀ b ∈ t, 0 ≤ w b * (q b).1 i := by
          intro b hb
          by_cases hwb : w b = 0
          · simp [hwb]
          · exact mul_nonneg (hw0 b hb) (hq_ge0 b hb hwb)
        rw [h0, Int.cast_zero] at hi_eq
        have hzero_term := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => hq_nonneg_term b hb)).mp hi_eq a ha
        rcases mul_eq_zero.mp hzero_term with hwa0 | hqa0
        · exact False.elim (hwa hwa0)
        · rw [hqa0, h0, Int.cast_zero]
      · have hq_le1 : ∀ b ∈ t, (q b).1 i ≤ 1 := fun b hb =>
          (counterBody_fst_mem_Icc (subset_convexHull ℝ (vertexSet m k) (hq_mem b hb)) i).2
        by_contra hne
        have hlt : (q a).1 i < 1 := lt_of_le_of_ne (hq_le1 a ha) (by simpa [h1] using hne)
        have hsum_lt : ∑ b ∈ t, w b * (q b).1 i < ∑ b ∈ t, w b * 1 := by
          refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hq_le1 b hb) (hw0 b hb)) ?_
          exact ⟨a, ha, mul_lt_mul_of_pos_left hlt hwa_pos⟩
        simp only [mul_one, hw1] at hsum_lt
        rw [h1, Int.cast_one] at hi_eq
        linarith
    have h_active_y : ∀ a ∈ t, w a ≠ 0 → (q a).2 ∈ heavyFiber k z := by
      intro a ha hwa
      have hq1 := h_active_heavy a ha hwa
      obtain ⟨z', hz', hq1', hhf, _⟩ := vertexSet_z_coord_range (hq_mem a ha)
      have hz'_eq : z' = z := by
        ext i
        exact Int.cast_inj.mp ((hq1' i).symm.trans (congrFun hq1 i))
      subst hz'_eq
      rcases hz' with hz'h | hz'l
      · exact hhf hz'h
      · exact False.elim (Finset.disjoint_left.mp (disjoint_heavySet_negPairSet m) hz hz'l)
    have hy_eq : ∑ a ∈ t, w a • (q a).2 = y := by
      have := congrArg Prod.snd hcm
      simpa [mixedPoint, Finset.sum_apply, Prod.snd_sum] using this
    have hconv_hf : Convex ℝ (heavyFiber k z) := by
      have hb : Convex ℝ (baseSimplex k) := by
        rw [baseSimplex_eq_convexHull]
        exact convex_convexHull ℝ _
      exact hb.vadd (shiftVec k z)
    let y0 : Fin (k + 2) → ℝ := shiftVec k z
    have hy0_mem : y0 ∈ heavyFiber k z := ⟨0, ⟨fun _ => le_rfl, by simp⟩, by simp [y0]⟩
    let q2 : ι → (Fin (k + 2) → ℝ) := fun a => if w a = 0 then y0 else (q a).2
    have hq2_mem : ∀ a ∈ t, q2 a ∈ heavyFiber k z := by
      intro a ha
      dsimp [q2]
      split_ifs with hwa
      · exact hy0_mem
      · exact h_active_y a ha hwa
    have hy_eq2 : t.centerMass w q2 = y := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, ← hy_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [q2]
      split_ifs with hwa
      · simp [hwa]
      · rfl
    rw [← hy_eq2]
    exact hconv_hf.centerMass_mem hw0 (by rw [hw1]; norm_num) hq2_mem
  · exact heavyFiber_subset_counterBody hz y

lemma fiber_light {m k : ℕ} {z : Fin (3 + m) → ℤ} (hz : z ∈ negPairSet m) :
    {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k} = lightFiber k := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy
    obtain ⟨ι, t, w, q, hw0, hw1, hq_mem, hcm⟩ := mem_counterBody_rep hy
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    obtain ⟨⟨c0, j0, hz_eq⟩, hvals, hz_ne⟩ := mem_negPairSet_vals hz
    have hc0 : z ⟨c0.val, by omega⟩ = -1 := by rw [hz_eq]; simp [pairPt]
    have hj0 : z ⟨3 + j0.val, by omega⟩ = -1 := by rw [hz_eq]; simp [pairPt]
    let ic0 : Fin (3 + m) := ⟨c0.val, by omega⟩
    let ij0 : Fin (3 + m) := ⟨3 + j0.val, by omega⟩
    have hic0_eq : ∑ a ∈ t, w a * (q a).1 ic0 = -1 := by
      have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 ic0) hcm
      simpa [mixedPoint, ic0, hc0, Finset.sum_apply, Prod.fst_sum] using this
    have hij0_eq : ∑ a ∈ t, w a * (q a).1 ij0 = -1 := by
      have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 ij0) hcm
      simpa [mixedPoint, ij0, hj0, Finset.sum_apply, Prod.fst_sum] using this
    have hq_ge : ∀ i a, a ∈ t → -1 ≤ (q a).1 i := fun i a ha =>
      (counterBody_fst_mem_Icc (subset_convexHull ℝ (vertexSet m k) (hq_mem a ha)) i).1
    have h_active_light : ∀ a ∈ t, w a ≠ 0 → (q a).1 = fun i => (z i : ℝ) := by
      intro a ha hwa
      have hwa_pos : 0 < w a := lt_of_le_of_ne (hw0 a ha) (Ne.symm hwa)
      have hqic0 : (q a).1 ic0 = -1 := by
        by_contra hne
        have hgt : -1 < (q a).1 ic0 := lt_of_le_of_ne (hq_ge ic0 a ha) (Ne.symm hne)
        have hsum_gt : -∑ b ∈ t, w b < ∑ b ∈ t, w b * (q b).1 ic0 := by
          rw [← Finset.sum_neg_distrib]
          have hmul : (fun b => -w b) = fun b => w b * (-1 : ℝ) := funext fun b => by ring
          simp_rw [hmul]
          refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hq_ge ic0 b hb) (hw0 b hb)) ?_
          exact ⟨a, ha, mul_lt_mul_of_pos_left hgt hwa_pos⟩
        rw [hw1] at hsum_gt
        linarith
      have hqij0 : (q a).1 ij0 = -1 := by
        by_contra hne
        have hgt : -1 < (q a).1 ij0 := lt_of_le_of_ne (hq_ge ij0 a ha) (Ne.symm hne)
        have hsum_gt : -∑ b ∈ t, w b < ∑ b ∈ t, w b * (q b).1 ij0 := by
          rw [← Finset.sum_neg_distrib]
          have hmul : (fun b => -w b) = fun b => w b * (-1 : ℝ) := funext fun b => by ring
          simp_rw [hmul]
          refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hq_ge ij0 b hb) (hw0 b hb)) ?_
          exact ⟨a, ha, mul_lt_mul_of_pos_left hgt hwa_pos⟩
        rw [hw1] at hsum_gt
        linarith
      obtain ⟨z', hz', hq1, _, _⟩ := vertexSet_z_coord_range (hq_mem a ha)
      rw [hq1 ic0] at hqic0
      rw [hq1 ij0] at hqij0
      have hz'ic0 : z' ic0 = -1 := by exact_mod_cast hqic0
      have hz'ij0 : z' ij0 = -1 := by exact_mod_cast hqij0
      rcases hz' with hz'h | hz'l
      · rw [mem_heavySet] at hz'h
        rcases hz'h.2 ic0 with h0' | h1' <;> omega
      · obtain ⟨⟨c', j', hz'_eq⟩, _, _⟩ := mem_negPairSet_vals hz'l
        have hc_eq : c' = c0 := by
          have hthis := hz'ic0
          rw [hz'_eq] at hthis
          dsimp [pairPt, ic0] at hthis
          by_cases h1 : c0.val = c'.val
          · exact Fin.ext h1.symm
          · by_cases h2 : c0.val = 3 + j'.val
            · omega
            · simp [h1, h2] at hthis
        have hj_eq : j' = j0 := by
          have hthis := hz'ij0
          rw [hz'_eq] at hthis
          dsimp [pairPt, ij0] at hthis
          by_cases h1 : 3 + j0.val = c'.val
          · omega
          · by_cases h2 : 3 + j0.val = 3 + j'.val
            · exact Fin.ext (by omega)
            · simp [h1] at hthis
              have h2' : 3 + j0.val = 3 + j'.val := by omega
              exact Fin.ext (by omega)
        subst hc_eq hj_eq
        ext i
        rw [hq1 i, hz'_eq, hz_eq]
    have h_active_y : ∀ a ∈ t, w a ≠ 0 → (q a).2 ∈ lightFiber k := by
      intro a ha hwa
      have hq1 := h_active_light a ha hwa
      obtain ⟨z', hz', hq1', _, hlf⟩ := vertexSet_z_coord_range (hq_mem a ha)
      have hz'_eq : z' = z := by
        ext i
        exact Int.cast_inj.mp ((hq1' i).symm.trans (congrFun hq1 i))
      subst hz'_eq
      rcases hz' with hz'h | hz'l
      · exact False.elim (Finset.disjoint_left.mp (disjoint_heavySet_negPairSet m) hz'h hz)
      · exact hlf hz'l
    have hy_eq : ∑ a ∈ t, w a • (q a).2 = y := by
      have := congrArg Prod.snd hcm
      simpa [mixedPoint, Finset.sum_apply, Prod.snd_sum] using this
    have hconv_lf : Convex ℝ (lightFiber k) := by
      have hb : Convex ℝ (baseSimplex k) := by
        rw [baseSimplex_eq_convexHull]
        exact convex_convexHull ℝ _
      exact hb.smul (1 / 10 : ℝ)
    let q2 : ι → (Fin (k + 2) → ℝ) := fun a => if w a = 0 then 0 else (q a).2
    have hq2_mem : ∀ a ∈ t, q2 a ∈ lightFiber k := by
      intro a ha
      dsimp [q2]
      split_ifs with hwa
      · exact ⟨0, ⟨fun _ => le_rfl, by simp⟩, by simp⟩
      · exact h_active_y a ha hwa
    have hy_eq2 : t.centerMass w q2 = y := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, ← hy_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [q2]
      split_ifs with hwa
      · simp [hwa]
      · rfl
    rw [← hy_eq2]
    exact hconv_lf.centerMass_mem hw0 (by rw [hw1]; norm_num) hq2_mem
  · exact lightFiber_subset_counterBody hz y

lemma fiber_origin_subset {m k : ℕ} :
    {y : Fin (k + 2) → ℝ | mixedPoint (0 : Fin (3 + m) → ℤ) y ∈ counterBody m k} ⊆ originBox k := by
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  have h01 : y 0 ∈ Set.Icc (-5 : ℝ) 5 ∧ y 1 ∈ Set.Icc (-5 : ℝ) 5 :=
    ⟨counterBody_y_mem_Icc m k _ hy 0, counterBody_y_mem_Icc m k _ hy 1⟩
  refine ⟨h01.1, h01.2, ?_⟩
  obtain ⟨ι, t, w, q, hw0, hw1, hq_mem, hcm⟩ := mem_counterBody_rep hy
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  -- Split `t` into heavy-vertex indices `th` and light-vertex indices `tl`.
  let isHeavy : ι → Prop := fun a => ∃ z ∈ heavySet m, (q a).1 = fun i => (z i : ℝ)
  have : DecidablePred isHeavy := Classical.decPred _
  let th := t.filter isHeavy
  let tl := t.filter (fun a => ¬ isHeavy a)
  let α : ℝ := ∑ a ∈ th, w a
  let β : ℝ := ∑ a ∈ tl, w a
  have hα_nonneg : 0 ≤ α := Finset.sum_nonneg fun a ha => hw0 a (Finset.mem_filter.mp ha).1
  have hβ_nonneg : 0 ≤ β := Finset.sum_nonneg fun a ha => hw0 a (Finset.mem_filter.mp ha).1
  have hαβ : α + β = 1 := by
    dsimp [α, β, th, tl]
    rw [Finset.sum_filter_add_sum_filter_not, hw1]
  have hcoord_sum : ∀ a ∈ t,
      (isHeavy a → 1 ≤ ∑ i : Fin (3 + m), (q a).1 i) ∧
      (¬ isHeavy a → ∑ i : Fin (3 + m), (q a).1 i = -2) := by
    intro a ha
    obtain ⟨z', hz', hq1, _, _⟩ := vertexSet_z_coord_range (hq_mem a ha)
    constructor
    · intro ha_h
      rcases hz' with hz'h | hz'l
      · rw [mem_heavySet] at hz'h
        have hnz : ∃ i0, z' i0 = 1 := by
          by_contra hno; push Not at hno
          apply hz'h.1; ext i
          rcases hz'h.2 i with h0 | h1; exact h0; exact False.elim (hno i h1)
        rcases hnz with ⟨i0, hi0⟩
        have hnonneg : ∀ i, 0 ≤ (q a).1 i := fun i => by
          rw [hq1 i]
          rcases hz'h.2 i with h0' | h1'
          · simp [h0']
          · simp [h1']
        have h1 : 1 ≤ (q a).1 i0 := by rw [hq1 i0, hi0]; norm_num
        exact le_trans h1 (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i0))
      · exfalso
        obtain ⟨z'', hz''h, hqz''⟩ := ha_h
        have hz_eq : z' = z'' := by
          ext i
          exact Int.cast_inj.mp ((hq1 i).symm.trans (congrFun hqz'' i))
        subst hz_eq
        exact Finset.disjoint_left.mp (disjoint_heavySet_negPairSet m) hz''h hz'l
    · intro hnot
      rcases hz' with hz'h | hz'l
      · exact False.elim (hnot ⟨z', hz'h, funext hq1⟩)
      · obtain ⟨⟨c, j, rfl⟩, _, _⟩ := mem_negPairSet_vals hz'l
        have hfun : (fun i : Fin (3 + m) => (q a).1 i) = fun i => -((pairPt c m j i : ℤ) : ℝ) := by
          ext i
          rw [hq1 i]
          simp
        rw [hfun, Finset.sum_neg_distrib, sum_pairPt]
  have hsum_zero : ∑ i : Fin (3 + m), (∑ a ∈ t, w a * (q a).1 i) = 0 := by
    have h0 : ∀ i : Fin (3 + m), ∑ a ∈ t, w a * (q a).1 i = 0 := by
      intro i
      have := congrArg (fun p : Point (3 + m) (k + 2) => p.1 i) hcm
      simpa [mixedPoint, Finset.sum_apply, Prod.fst_sum] using this
    simp [h0]
  rw [Finset.sum_comm] at hsum_zero
  have hsum_ge : α - 2 * β ≤ ∑ a ∈ t, ∑ i : Fin (3 + m), w a * (q a).1 i := by
    have hsplit : ∑ a ∈ t, ∑ i : Fin (3 + m), w a * (q a).1 i =
        (∑ a ∈ th, w a * ∑ i, (q a).1 i) + (∑ a ∈ tl, w a * ∑ i, (q a).1 i) := by
      have ht_split := (Finset.sum_filter_add_sum_filter_not t isHeavy
        (fun a => ∑ i : Fin (3 + m), w a * (q a).1 i)).symm
      dsimp [th, tl]
      rw [ht_split]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hsplit]
    have h1 : α ≤ ∑ a ∈ th, w a * ∑ i : Fin (3 + m), (q a).1 i := by
      dsimp [α]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_t := (Finset.mem_filter.mp ha).1
      have ha_h := (Finset.mem_filter.mp ha).2
      have hge1 := (hcoord_sum a ha_t).1 ha_h
      calc w a = w a * 1 := (mul_one _).symm
        _ ≤ w a * ∑ i, (q a).1 i := mul_le_mul_of_nonneg_left hge1 (hw0 a ha_t)
    have h2 : -2 * β = ∑ a ∈ tl, w a * ∑ i : Fin (3 + m), (q a).1 i := by
      dsimp [β]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_t := (Finset.mem_filter.mp ha).1
      have ha_nh := (Finset.mem_filter.mp ha).2
      rw [(hcoord_sum a ha_t).2 ha_nh]
      ring
    linarith
  have hα_le : α ≤ 2 / 3 := by linarith
  have hy_eq : ∑ a ∈ t, w a • (q a).2 = y := by
    have := congrArg Prod.snd hcm
    simpa [mixedPoint, Finset.sum_apply, Prod.snd_sum] using this
  have htail_nonneg : ∀ j : Fin k, 0 ≤ y j.succ.succ := by
    intro j
    rw [← hy_eq, Finset.sum_apply]
    refine Finset.sum_nonneg fun a ha => ?_
    obtain ⟨z', hz', _, hhf, hlf⟩ := vertexSet_z_coord_range (hq_mem a ha)
    have hq2_nonneg : 0 ≤ (q a).2 j.succ.succ := by
      rcases hz' with hz'h | hz'l
      · obtain ⟨t', ht', ht'_eq⟩ := hhf hz'h
        have : (q a).2 = shiftVec k z' + t' := ht'_eq.symm
        rw [this, Pi.add_apply, shiftVec_tail_zero]
        linarith [ht'.1 j.succ.succ]
      · obtain ⟨t', ht', ht'_eq⟩ := hlf hz'l
        have : (q a).2 = (1 / 10 : ℝ) • t' := ht'_eq.symm
        rw [this, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (by norm_num) (ht'.1 j.succ.succ)
    exact mul_nonneg (hw0 a ha) hq2_nonneg
  have htail_sum : ∑ j : Fin k, y j.succ.succ ≤ 7 / 10 := by
    rw [← hy_eq]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hsplit : ∑ a ∈ t, ∑ j : Fin k, w a * (q a).2 j.succ.succ =
        (∑ a ∈ th, w a * ∑ j : Fin k, (q a).2 j.succ.succ) +
        (∑ a ∈ tl, w a * ∑ j : Fin k, (q a).2 j.succ.succ) := by
      have ht_split := (Finset.sum_filter_add_sum_filter_not t isHeavy
        (fun a => ∑ j : Fin k, w a * (q a).2 j.succ.succ)).symm
      dsimp [th, tl]
      rw [ht_split]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hsplit]
    have hbase_tail_le : ∀ t' ∈ baseSimplex k, ∑ j : Fin k, t' j.succ.succ ≤ 1 := by
      intro t' ht'
      have hsub : ∑ j : Fin k, t' j.succ.succ = ∑ j : Fin k, scaleVec k j.succ.succ * t' j.succ.succ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : scaleVec k j.succ.succ = 1 := by simp [scaleVec]
        rw [hs, one_mul]
      rw [hsub]
      have hpart_sum : ∑ j : Fin k, scaleVec k j.succ.succ * t' j.succ.succ ≤
          ∑ j : Fin (k + 2), scaleVec k j * t' j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0 : 0 ≤ scaleVec k 0 * t' 0 := mul_nonneg (scaleVec_pos k 0).le (ht'.1 0)
        have h1 : 0 ≤ scaleVec k (Fin.succ 0) * t' (Fin.succ 0) :=
          mul_nonneg (scaleVec_pos k (Fin.succ 0)).le (ht'.1 (Fin.succ 0))
        linarith
      exact le_trans hpart_sum ht'.2
    have h1 : ∑ a ∈ th, w a * ∑ j : Fin k, (q a).2 j.succ.succ ≤ α := by
      dsimp [α]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_t := (Finset.mem_filter.mp ha).1
      obtain ⟨z', hz', hq1, hhf, hlf⟩ := vertexSet_z_coord_range (hq_mem a ha_t)
      have hle1 : ∑ j : Fin k, (q a).2 j.succ.succ ≤ 1 := by
        rcases hz' with hz'h | hz'l
        · obtain ⟨t', ht', ht'_eq⟩ := hhf hz'h
          have : (q a).2 = shiftVec k z' + t' := ht'_eq.symm
          have hfun : (fun j : Fin k => (q a).2 j.succ.succ) = fun j => t' j.succ.succ := by
            ext j; rw [this, Pi.add_apply, shiftVec_tail_zero, zero_add]
          rw [hfun]
          exact hbase_tail_le t' ht'
        · obtain ⟨t', ht', ht'_eq⟩ := hlf hz'l
          have : (q a).2 = (1 / 10 : ℝ) • t' := ht'_eq.symm
          have hfun : (fun j : Fin k => (q a).2 j.succ.succ) = fun j => (1 / 10 : ℝ) * t' j.succ.succ := by
            ext j; rw [this]; rfl
          rw [hfun, ← Finset.mul_sum]
          linarith [hbase_tail_le t' ht']
      calc w a * ∑ j : Fin k, (q a).2 j.succ.succ ≤ w a * 1 :=
            mul_le_mul_of_nonneg_left hle1 (hw0 a ha_t)
        _ = w a := mul_one _
    have h2 : ∑ a ∈ tl, w a * ∑ j : Fin k, (q a).2 j.succ.succ ≤ (1 / 10 : ℝ) * β := by
      dsimp [β]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_t := (Finset.mem_filter.mp ha).1
      have ha_nh := (Finset.mem_filter.mp ha).2
      obtain ⟨z', hz', hq1, _, hlf⟩ := vertexSet_z_coord_range (hq_mem a ha_t)
      have hle10 : ∑ j : Fin k, (q a).2 j.succ.succ ≤ 1 / 10 := by
        rcases hz' with hz'h | hz'l
        · exact False.elim (ha_nh ⟨z', hz'h, funext hq1⟩)
        · obtain ⟨t', ht', ht'_eq⟩ := hlf hz'l
          have : (q a).2 = (1 / 10 : ℝ) • t' := ht'_eq.symm
          have hfun : (fun j : Fin k => (q a).2 j.succ.succ) = fun j => (1 / 10 : ℝ) * t' j.succ.succ := by
            ext j; rw [this]; rfl
          rw [hfun, ← Finset.mul_sum]
          linarith [hbase_tail_le t' ht']
      calc w a * ∑ j : Fin k, (q a).2 j.succ.succ ≤ w a * (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hle10 (hw0 a ha_t)
        _ = (1 / 10 : ℝ) * w a := by ring
    linarith
  refine ⟨(10 / 7 : ℝ) • (fun j : Fin k => y j.succ.succ), ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact mul_nonneg (by norm_num) (htail_nonneg j)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linarith
  · ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma mixedVolume_counterBody_gt {m k : ℕ}
    (hm_vol : 1 < 3 * (m : ℝ) * (1 / 10 : ℝ) ^ (k + 2)) :
    (2 ^ (3 + m) : ℝ) * (volume (baseSimplex k)).toReal < mixedVolume (counterBody m k) := by
  let Z : Finset (Fin (3 + m) → ℤ) := heavySet m ∪ negPairSet m ∪ {0}
  have hsupport : ∀ z : Fin (3 + m) → ℤ, z ∉ Z →
      volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k} = 0 := by
    intro z hz
    simp only [Z, Finset.mem_union, Finset.mem_singleton, not_or] at hz
    rw [fiber_eq_empty_of_not_mem hz.1.1 hz.1.2 hz.2, measure_empty]
  have htsum : (∑' z : Fin (3 + m) → ℤ,
      volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k}) =
      ∑ z ∈ Z, volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k} :=
    tsum_eq_sum hsupport
  have hne_top : ∀ z ∈ Z,
      volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k} ≠ ⊤ := by
    intro z _
    have hsub : {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k} ⊆
        Set.pi Set.univ (fun _ => Set.Icc (-5 : ℝ) 5) := by
      intro y hy j _
      exact counterBody_y_mem_Icc m k _ hy j
    have hbox_ne_top : volume (Set.pi Set.univ (fun _ : Fin (k + 2) => Set.Icc (-5 : ℝ) 5)) ≠ ⊤ := by
      rw [volume_pi, Measure.pi_pi, Real.volume_Icc]
      exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
    exact ne_top_of_le_ne_top hbox_ne_top (measure_mono hsub)
  rw [mixedVolume, htsum, ENNReal.toReal_sum hne_top]
  have hdisj1 : Disjoint (heavySet m) (negPairSet m) := disjoint_heavySet_negPairSet m
  have hdisj2 : Disjoint (heavySet m ∪ negPairSet m) {0} := by
    rw [Finset.disjoint_singleton_right]
    simp [zero_notMem_heavySet m, zero_notMem_negPairSet m]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hheavy_sum : ∑ z ∈ heavySet m,
      (volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k}).toReal =
      ((2 ^ (3 + m) : ℝ) - 1) * (volume (baseSimplex k)).toReal := by
    have hterm : ∀ z ∈ heavySet m,
        (volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k}).toReal =
        (volume (baseSimplex k)).toReal := by
      intro z hz
      rw [fiber_heavy hz, heavyFiber, measure_vadd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_heavySet]
    have hge1 : 1 ≤ 2 ^ (3 + m) := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hlight_sum : ∑ z ∈ negPairSet m,
      (volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k}).toReal =
      (3 * (m : ℝ) * (1 / 10 : ℝ) ^ (k + 2)) * (volume (baseSimplex k)).toReal := by
    have hterm : ∀ z ∈ negPairSet m,
        (volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k}).toReal =
        (1 / 10 : ℝ) ^ (k + 2) * (volume (baseSimplex k)).toReal := by
      intro z hz
      rw [fiber_light hz, lightFiber, Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      rw [Module.finrank_fin_fun, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_negPairSet]
    push_cast
    ring
  have h0_nonneg : 0 ≤ ∑ z ∈ ({0} : Finset (Fin (3 + m) → ℤ)),
      (volume {y : Fin (k + 2) → ℝ | mixedPoint z y ∈ counterBody m k}).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [hheavy_sum, hlight_sum]
  have hpos := volume_baseSimplex_pos k
  nlinarith

/-! ### Stage 4: Halfspace Upper Bounds for All Three Fiber Types -/

lemma mixedVolume_inter_le_sum {m k : ℕ} (w a : Point (3 + m) (k + 2))
    (S : Finset (Fin (3 + m) → ℤ))
    (hsupp : ∀ z' : Fin (3 + m) → ℤ, z' ∉ S →
      {y' : Fin (k + 2) → ℝ | mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w a} = ∅) :
    mixedVolume (counterBody m k ∩ throughPoint w a) =
      ∑ z' ∈ S, (volume {y' : Fin (k + 2) → ℝ |
        mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w a}).toReal := by
  have htsum : (∑' z' : Fin (3 + m) → ℤ,
      volume {y' : Fin (k + 2) → ℝ | mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w a}) =
      ∑ z' ∈ S, volume {y' : Fin (k + 2) → ℝ |
        mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w a} := by
    refine tsum_eq_sum fun z' hz' => ?_
    rw [hsupp z' hz', measure_empty]
  have hne_top : ∀ z' ∈ S,
      volume {y' : Fin (k + 2) → ℝ | mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w a} ≠ ⊤ := by
    intro z' _
    have hsub : {y' : Fin (k + 2) → ℝ | mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w a} ⊆
        Set.pi Set.univ (fun _ => Set.Icc (-5 : ℝ) 5) := by
      intro y' hy' j _
      exact counterBody_y_mem_Icc m k _ hy'.1 j
    have hbox_ne_top : volume (Set.pi Set.univ (fun _ : Fin (k + 2) => Set.Icc (-5 : ℝ) 5)) ≠ ⊤ := by
      rw [volume_pi, Measure.pi_pi, Real.volume_Icc]
      exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
    exact ne_top_of_le_ne_top hbox_ne_top (measure_mono hsub)
  rw [mixedVolume, htsum, ENNReal.toReal_sum hne_top]

lemma simplex_halfspace_bound (k : ℕ) {t : Fin (k + 2) → ℝ} (ht : t ∈ baseSimplex k) :
    ∃ v : Fin (k + 2) → ℝ, (∀ j, |v j| ≤ 4) ∧
      volume {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧ 0 ≤ ∑ j, v j * (t' j - t j)} ≤
        ENNReal.ofReal (((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2)) * volume (baseSimplex k) := by
  by_cases hex : ∃ j0 : Fin (k + 2), 1 / (k + 3 : ℝ) ≤ scaleVec k j0 * t j0
  · rcases hex with ⟨j0, hj0⟩
    refine ⟨Pi.single j0 (1 : ℝ), fun j => ?_, ?_⟩
    · by_cases h : j = j0
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · let α : ℝ := 1 - scaleVec k j0 * t j0
      have hα_nonneg : 0 ≤ α := by
        have hle : scaleVec k j0 * t j0 ≤ ∑ j, scaleVec k j * t j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (scaleVec_pos k j).le (ht.1 j))
            (Finset.mem_univ j0)
        dsimp [α]
        linarith [ht.2]
      have hα_le : α ≤ (k + 2 : ℝ) / (k + 3 : ℝ) := by
        dsimp [α]
        have heq : 1 - 1 / (k + 3 : ℝ) = (k + 2 : ℝ) / (k + 3 : ℝ) := by
          have hd : (k : ℝ) + 3 ≠ 0 := by positivity
          field_simp [hd]
          ring
        linarith
      have hsub : {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧
          0 ≤ ∑ j, (Pi.single j0 (1 : ℝ) : Fin (k + 2) → ℝ) j * (t' j - t j)} ⊆
          (t j0 • Pi.single j0 (1 : ℝ)) +ᵥ (α • baseSimplex k) := by
        rintro t' ⟨ht', hdot⟩
        have hdot' : t j0 ≤ t' j0 := by
          have hterm : ∀ j : Fin (k + 2),
              (Pi.single j0 (1 : ℝ) : Fin (k + 2) → ℝ) j * (t' j - t j) =
                if j = j0 then t' j0 - t j0 else 0 := by
            intro j
            by_cases hj : j = j0
            · subst hj; simp
            · simp [hj]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_pos] at hdot
          linarith
        refine ⟨t' - t j0 • Pi.single j0 (1 : ℝ), ?_, by simp [vadd_eq_add]⟩
        by_cases hα0 : α = 0
        · have hst : scaleVec k j0 * t j0 = 1 := by dsimp [α] at hα0; linarith
          have hst' : scaleVec k j0 * t' j0 = 1 := by
            have h1 : scaleVec k j0 * t j0 ≤ scaleVec k j0 * t' j0 :=
              mul_le_mul_of_nonneg_left hdot' (scaleVec_pos k j0).le
            have h2 : scaleVec k j0 * t' j0 ≤ ∑ j, scaleVec k j * t' j :=
              Finset.single_le_sum (fun j _ => mul_nonneg (scaleVec_pos k j).le (ht'.1 j))
                (Finset.mem_univ j0)
            linarith [ht'.2]
          have ht'j0 : t' j0 = t j0 := by
            have hs := (scaleVec_pos k j0).ne'
            have hzero : scaleVec k j0 * (t' j0 - t j0) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hs)
          have ht'_zero : ∀ j, j ≠ j0 → t' j = 0 := by
            intro j hj
            have hrest_le : ∑ i ∈ Finset.univ.erase j0, scaleVec k i * t' i ≤ 0 := by
              have hsplit := Finset.add_sum_erase Finset.univ (fun i => scaleVec k i * t' i)
                (Finset.mem_univ j0)
              linarith [ht'.2]
            have hrest_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
              mul_nonneg (scaleVec_pos k i).le (ht'.1 i))).mp
              (le_antisymm hrest_le (Finset.sum_nonneg fun i _ =>
                mul_nonneg (scaleVec_pos k i).le (ht'.1 i))) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
            exact (mul_eq_zero.mp hrest_zero).resolve_left (scaleVec_pos k j).ne'
          refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, ?_⟩
          dsimp
          rw [hα0, zero_smul]
          ext j
          simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hj : j = j0
          · subst hj; simp [ht'j0]
          · simp [Pi.single_eq_of_ne hj, ht'_zero j hj]
        · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
          refine ⟨α⁻¹ • (t' - t j0 • Pi.single j0 (1 : ℝ)), ⟨fun j => ?_, ?_⟩, ?_⟩
          · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            refine mul_nonneg (inv_nonneg.mpr hα_pos.le) ?_
            by_cases hj : j = j0
            · subst hj; simp [hdot']
            · simp [Pi.single_eq_of_ne hj, ht'.1 j]
          · have hsum_eq : ∑ j : Fin (k + 2),
                scaleVec k j * (α⁻¹ * (t' j - (t j0 • Pi.single j0 (1 : ℝ)) j)) =
                α⁻¹ * (∑ j, scaleVec k j * t' j - scaleVec k j0 * t j0) := by
              have hterm : ∀ j : Fin (k + 2),
                  scaleVec k j * (α⁻¹ * (t' j - (t j0 • Pi.single j0 (1 : ℝ)) j)) =
                    α⁻¹ * (scaleVec k j * t' j) - α⁻¹ * (if j = j0 then scaleVec k j0 * t j0 else 0) := by
                intro j
                by_cases hj : j = j0
                · subst hj; simp; ring
                · simp [hj]; ring
              simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
                Finset.mem_univ, if_pos]
              ring
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hsum_eq ⊢
            rw [hsum_eq, inv_mul_le_iff₀ hα_pos]
            dsimp [α]
            linarith [ht'.2]
          · dsimp
            rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
      calc volume {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧
              0 ≤ ∑ j, (Pi.single j0 (1 : ℝ) : Fin (k + 2) → ℝ) j * (t' j - t j)}
          ≤ volume ((t j0 • Pi.single j0 (1 : ℝ)) +ᵥ (α • baseSimplex k)) := measure_mono hsub
        _ = ENNReal.ofReal (α ^ (k + 2)) * volume (baseSimplex k) := by
            rw [measure_vadd, Measure.addHaar_smul_of_nonneg _ hα_nonneg, Module.finrank_fin_fun]
        _ ≤ ENNReal.ofReal (((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2)) * volume (baseSimplex k) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hα_nonneg hα_le (k + 2))) (by positivity)
  · push Not at hex
    let s : ℝ := ∑ j : Fin (k + 2), scaleVec k j * t j
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun j _ => mul_nonneg (scaleVec_pos k j).le (ht.1 j)
    have hs_le : s ≤ (k + 2 : ℝ) / (k + 3 : ℝ) := by
      have hsum_lt : s ≤ ∑ _j : Fin (k + 2), (1 / (k + 3 : ℝ)) :=
        Finset.sum_le_sum fun j _ => (hex j).le
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_lt
      have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast] at hsum_lt
      have heq : ((k : ℝ) + 2) * (1 / (k + 3 : ℝ)) = (k + 2 : ℝ) / (k + 3 : ℝ) := by ring
      linarith
    refine ⟨fun j => -scaleVec k j, fun j => ?_, ?_⟩
    · dsimp [scaleVec]
      split_ifs <;> norm_num
    · have hsub : {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧
          0 ≤ ∑ j, (-scaleVec k j) * (t' j - t j)} ⊆ s • baseSimplex k := by
        rintro t' ⟨ht', hdot⟩
        have hst' : ∑ j, scaleVec k j * t' j ≤ s := by
          have hrew : ∑ j, (-scaleVec k j) * (t' j - t j) =
              s - ∑ j, scaleVec k j * t' j := by
            dsimp [s]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        by_cases hs0 : s = 0
        · have ht'0 : ∀ j, t' j = 0 := by
            intro j
            have hle : ∑ i, scaleVec k i * t' i ≤ 0 := by linarith
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
              mul_nonneg (scaleVec_pos k i).le (ht'.1 i))).mp
              (le_antisymm hle (Finset.sum_nonneg fun i _ =>
                mul_nonneg (scaleVec_pos k i).le (ht'.1 i))) j (Finset.mem_univ j)
            exact (mul_eq_zero.mp hzero).resolve_left (scaleVec_pos k j).ne'
          refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, ?_⟩
          dsimp
          rw [hs0, zero_smul]
          ext j; simp [ht'0 j]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
          refine ⟨s⁻¹ • t', ⟨fun j => mul_nonneg (inv_nonneg.mpr hs_pos.le) (ht'.1 j), ?_⟩, ?_⟩
          · simp only [Pi.smul_apply, smul_eq_mul]
            have hsum_eq : ∑ j, scaleVec k j * (s⁻¹ * t' j) = s⁻¹ * ∑ j, scaleVec k j * t' j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hsum_eq, inv_mul_le_iff₀ hs_pos]
            simpa using hst'
          · dsimp
            rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      calc volume {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧
              0 ≤ ∑ j, (-scaleVec k j) * (t' j - t j)}
          ≤ volume (s • baseSimplex k) := measure_mono hsub
        _ = ENNReal.ofReal (s ^ (k + 2)) * volume (baseSimplex k) := by
            rw [Measure.addHaar_smul_of_nonneg _ hs_nonneg, Module.finrank_fin_fun]
        _ ≤ ENNReal.ofReal (((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2)) * volume (baseSimplex k) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs_nonneg hs_le (k + 2))) (by positivity)

lemma heavy_sep {m : ℕ} {z z' : Fin (3 + m) → ℤ} (hz : z ∈ heavySet m)
    (hz' : z' ∈ heavySet m ∪ negPairSet m ∪ {0}) (hne : z' ≠ z) :
    ∑ i : Fin (3 + m), (if z i = 1 then (3 + m + 1 : ℝ) else -1) * ((z' i : ℝ) - (z i : ℝ)) ≤ -1 := by
  let u : Fin (3 + m) → ℝ := fun i => if z i = 1 then (3 + m + 1 : ℝ) else -1
  have hdisagree : ∃ i0, z' i0 ≠ z i0 := by
    by_contra hno
    push Not at hno
    exact hne (funext hno)
  by_cases hneg : ∃ i, z i = 1 ∧ z' i ≠ 1
  · rcases hneg with ⟨i0, hi01, hi0'⟩
    have hz'i0 : (z' i0 : ℝ) - (z i0 : ℝ) ≤ -1 := by
      have hz'i : z' i0 = -1 ∨ z' i0 = 0 ∨ z' i0 = 1 := by
        simp only [Finset.mem_union, Finset.mem_singleton] at hz'
        rcases hz' with (hz'h | hz'l) | rfl
        · rcases (mem_heavySet.mp hz'h).2 i0 with h0 | h1
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr h1)
        · rcases (mem_negPairSet_vals hz'l).2.1 i0 with h0 | hm1
          · exact Or.inr (Or.inl h0)
          · exact Or.inl hm1
        · exact Or.inr (Or.inl rfl)
      rcases hz'i with hm1 | h0 | h1
      · rw [hm1, hi01]; norm_num
      · rw [h0, hi01]; norm_num
      · exact False.elim (hi0' h1)
    have hi0_le : u i0 * ((z' i0 : ℝ) - (z i0 : ℝ)) ≤ -(3 + m + 1 : ℝ) := by
      dsimp [u]
      rw [if_pos hi01]
      have hpos : (0 : ℝ) ≤ 3 + m + 1 := by positivity
      nlinarith
    have hother_le : ∀ i, i ≠ i0 → u i * ((z' i : ℝ) - (z i : ℝ)) ≤ 1 := by
      intro i _
      have hzi : z i = 0 ∨ z i = 1 := (mem_heavySet.mp hz).2 i
      have hz'i : z' i = -1 ∨ z' i = 0 ∨ z' i = 1 := by
        simp only [Finset.mem_union, Finset.mem_singleton] at hz'
        rcases hz' with (hz'h | hz'l) | rfl
        · rcases (mem_heavySet.mp hz'h).2 i with h0 | h1
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr h1)
        · rcases (mem_negPairSet_vals hz'l).2.1 i with h0 | hm1
          · exact Or.inr (Or.inl h0)
          · exact Or.inl hm1
        · exact Or.inr (Or.inl rfl)
      dsimp [u]
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rcases hzi with h0 | h1
      · rcases hz'i with hm1 | h0' | h1'
        · rw [h0, hm1]; norm_num
        · rw [h0, h0']; norm_num
        · rw [h0, h1']; norm_num
      · rcases hz'i with hm1 | h0' | h1'
        · rw [h1, hm1]; simp; linarith
        · rw [h1, h0']; simp; linarith
        · rw [h1, h1']; simp
    have hsum_split := (Finset.add_sum_erase Finset.univ
      (fun i => u i * ((z' i : ℝ) - (z i : ℝ))) (Finset.mem_univ i0)).symm
    have herase_le : ∑ i ∈ Finset.univ.erase i0, u i * ((z' i : ℝ) - (z i : ℝ)) ≤ (3 + m : ℝ) := by
      have hle1 : ∑ i ∈ Finset.univ.erase i0, u i * ((z' i : ℝ) - (z i : ℝ)) ≤
          ∑ _i ∈ Finset.univ.erase i0, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => hother_le i (Finset.mem_erase.mp hi).1
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_fin, nsmul_eq_mul, mul_one] at hle1
      have hle_cast : ((3 + m - 1 : ℕ) : ℝ) ≤ (3 + m : ℝ) := by
        exact_mod_cast Nat.sub_le (3 + m) 1
      linarith
    linarith
  · push Not at hneg
    have hz_all1 : ∀ i, z i = 1 → z' i = 1 := hneg
    have h1_not_zero : ∃ i, z i = 1 := by
      by_contra hno; push Not at hno
      apply (mem_heavySet.mp hz).1; ext i
      rcases (mem_heavySet.mp hz).2 i with h0 | h1
      · exact h0
      · exact False.elim (hno i h1)
    rcases h1_not_zero with ⟨i1, hi1⟩
    have hz'i1 : z' i1 = 1 := hz_all1 i1 hi1
    have hz'_heavy : z' ∈ heavySet m := by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz'
      rcases hz' with (hz'h | hz'l) | rfl
      · exact hz'h
      · obtain ⟨_, hvals, _⟩ := mem_negPairSet_vals hz'l
        rcases hvals i1 with h0 | hm1 <;> omega
      · simp at hz'i1
    rcases hdisagree with ⟨i0, hi0⟩
    have hzi0 : z i0 = 0 := by
      rcases (mem_heavySet.mp hz).2 i0 with h0 | h1
      · exact h0
      · exact False.elim (hi0 (by rw [hz_all1 i0 h1, h1]))
    have hz'i0 : z' i0 = 1 := by
      rcases (mem_heavySet.mp hz'_heavy).2 i0 with h0 | h1
      · exact False.elim (hi0 (by rw [h0, hzi0]))
      · exact h1
    have hnonpos : ∀ i, u i * ((z' i : ℝ) - (z i : ℝ)) ≤ 0 := by
      intro i
      dsimp [u]
      rcases (mem_heavySet.mp hz).2 i with h0 | h1
      · rcases (mem_heavySet.mp hz'_heavy).2 i with h0' | h1'
        · rw [h0, h0']; norm_num
        · rw [h0, h1']; norm_num
      · rw [hz_all1 i h1, h1]; simp
    have hi0_le : u i0 * ((z' i0 : ℝ) - (z i0 : ℝ)) = -1 := by
      dsimp [u]
      rw [hzi0, hz'i0]
      norm_num
    have hsum_le := Finset.single_le_sum (f := fun i => -(u i * ((z' i : ℝ) - (z i : ℝ))))
      (fun i _ => by linarith [hnonpos i]) (Finset.mem_univ i0)
    simp only [Finset.sum_neg_distrib] at hsum_le
    linarith

lemma heavy_point_exists_small_halfspace {m k : ℕ} {z : Fin (3 + m) → ℤ} {y : Fin (k + 2) → ℝ}
    (hz : z ∈ heavySet m) (hy : mixedPoint z y ∈ counterBody m k) :
    ∃ w : Point (3 + m) (k + 2),
      mixedVolume (counterBody m k ∩ throughPoint w (mixedPoint z y)) ≤
        ((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2) * (volume (baseSimplex k)).toReal := by
  have hy_hf : y ∈ heavyFiber k z := by
    rw [← fiber_heavy hz]
    exact hy
  rcases hy_hf with ⟨t, ht, rfl⟩
  obtain ⟨v, hv_bound, hv_vol⟩ := simplex_halfspace_bound k ht
  let u : Fin (3 + m) → ℝ := fun i => if z i = 1 then (3 + m + 1 : ℝ) else -1
  let K : ℝ := 40 * (k + 2 : ℝ) + 1
  let w : Point (3 + m) (k + 2) := (K • u, v)
  refine ⟨w, ?_⟩
  have hsupp : ∀ z' : Fin (3 + m) → ℤ, z' ∉ ({z} : Finset (Fin (3 + m) → ℤ)) →
      {y' : Fin (k + 2) → ℝ | mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z (shiftVec k z +ᵥ t))} = ∅ := by
    intro z' hz'
    rw [Finset.mem_singleton] at hz'
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy'c hy'h
    have hz'_mem : z' ∈ heavySet m ∪ negPairSet m ∪ {0} := by
      rcases mixedPoint_mem_counterBody_z_mem hy'c with ha | hb | hc
      · simp [ha]
      · simp [hb]
      · simp [hc]
    have hsep := heavy_sep hz hz'_mem hz'
    have hdot_y : ∑ j : Fin (k + 2), v j * (y' j - (shiftVec k z +ᵥ t) j) ≤ 40 * (k + 2 : ℝ) := by
      have hterm : ∀ j : Fin (k + 2), v j * (y' j - (shiftVec k z +ᵥ t) j) ≤ 40 := by
        intro j
        have h1 := counterBody_y_mem_Icc m k _ hy'c j
        have h2 := counterBody_y_mem_Icc m k _ hy j
        dsimp [mixedPoint] at h1 h2
        have hdiff : |y' j - (shiftVec k z +ᵥ t) j| ≤ 10 := by
          rw [abs_le, vadd_eq_add, Pi.add_apply]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have habs : v j * (y' j - (shiftVec k z +ᵥ t) j) ≤ |v j| * |y' j - (shiftVec k z +ᵥ t) j| :=
          le_trans (le_abs_self _) (by rw [abs_mul])
        have hvj : |v j| ≤ 4 := hv_bound j
        nlinarith [abs_nonneg (v j), abs_nonneg (y' j - (shiftVec k z +ᵥ t) j)]
      have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
      push_cast at hle
      linarith
    simp only [throughPoint, Set.mem_ofPred_eq, mixedPoint, w, Pi.smul_apply, smul_eq_mul] at hy'h
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hmul_sum : ∑ i : Fin (3 + m), (K * u i) * ((z' i : ℝ) - (z i : ℝ)) =
        K * ∑ i, u i * ((z' i : ℝ) - (z i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul_sum] at hy'h
    dsimp [K] at hy'h
    have hdot_y' : ∑ x : Fin (k + 2), v x * (y' x - (shiftVec k z x + t x)) ≤ 40 * (k + 2 : ℝ) := hdot_y
    nlinarith
  rw [mixedVolume_inter_le_sum w (mixedPoint z (shiftVec k z +ᵥ t)) {z} hsupp, Finset.sum_singleton]
  have hsub : {y' : Fin (k + 2) → ℝ | mixedPoint z y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z (shiftVec k z +ᵥ t))} ⊆
      shiftVec k z +ᵥ {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧ 0 ≤ ∑ j, v j * (t' j - t j)} := by
    intro y' ⟨hy'c, hy'h⟩
    have hy'_hf : y' ∈ heavyFiber k z := by
      rw [← fiber_heavy hz]
      exact hy'c
    rcases hy'_hf with ⟨t', ht', rfl⟩
    refine ⟨t', ⟨ht', ?_⟩, rfl⟩
    simp only [throughPoint, Set.mem_ofPred_eq, mixedPoint, w, Pi.smul_apply, smul_eq_mul,
      sub_self, mul_zero, Finset.sum_const_zero, zero_add] at hy'h
    have heq : ∑ j : Fin (k + 2), v j * ((shiftVec k z +ᵥ t') j - (shiftVec k z +ᵥ t) j) =
        ∑ j, v j * (t' j - t j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [vadd_eq_add]
    rwa [← heq]
  have hle_vol : volume {y' : Fin (k + 2) → ℝ |
      mixedPoint z y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z (shiftVec k z +ᵥ t))} ≤
      ENNReal.ofReal (((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2)) * volume (baseSimplex k) := by
    calc volume _ ≤ volume (shiftVec k z +ᵥ
            {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧ 0 ≤ ∑ j, v j * (t' j - t j)}) :=
          measure_mono hsub
      _ = volume {t' : Fin (k + 2) → ℝ | t' ∈ baseSimplex k ∧ 0 ≤ ∑ j, v j * (t' j - t j)} :=
          measure_vadd _ _ _
      _ ≤ ENNReal.ofReal (((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2)) * volume (baseSimplex k) := hv_vol
  have hne_top : ENNReal.ofReal (((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2)) * volume (baseSimplex k) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_baseSimplex_ne_top k)
  calc (volume {y' : Fin (k + 2) → ℝ |
          mixedPoint z y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z (shiftVec k z +ᵥ t))}).toReal
      ≤ (ENNReal.ofReal (((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2)) * volume (baseSimplex k)).toReal :=
        ENNReal.toReal_mono hne_top hle_vol
    _ = ((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2) * (volume (baseSimplex k)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma light_sep {m : ℕ} {z z' : Fin (3 + m) → ℤ} (hz : z ∈ negPairSet m)
    (hz' : z' ∈ heavySet m ∪ negPairSet m ∪ {0}) (hne : z' ≠ z) :
    ∑ i : Fin (3 + m), (if z i = -1 then -(3 + m + 1 : ℝ) else 1) * ((z' i : ℝ) - (z i : ℝ)) ≤ -1 := by
  let u : Fin (3 + m) → ℝ := fun i => if z i = -1 then -(3 + m + 1 : ℝ) else 1
  have hz_vals := (mem_negPairSet_vals hz).2.1
  have hz_ne := (mem_negPairSet_vals hz).2.2
  have hdisagree : ∃ i0, z' i0 ≠ z i0 := by
    by_contra hno; push Not at hno; exact hne (funext hno)
  have hz'_vals : ∀ i, z' i = -1 ∨ z' i = 0 ∨ z' i = 1 := by
    intro i
    simp only [Finset.mem_union, Finset.mem_singleton] at hz'
    rcases hz' with (hz'h | hz'l) | rfl
    · rcases (mem_heavySet.mp hz'h).2 i with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
    · rcases (mem_negPairSet_vals hz'l).2.1 i with h0 | hm1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl hm1
    · exact Or.inr (Or.inl rfl)
  by_cases hpos : ∃ i, z i = -1 ∧ z' i ≠ -1
  · rcases hpos with ⟨i0, hi0m1, hi0'⟩
    have hz'i0 : 1 ≤ (z' i0 : ℝ) - (z i0 : ℝ) := by
      rcases hz'_vals i0 with hm1 | h0 | h1
      · exact False.elim (hi0' hm1)
      · rw [h0, hi0m1]; norm_num
      · rw [h1, hi0m1]; norm_num
    have hi0_le : u i0 * ((z' i0 : ℝ) - (z i0 : ℝ)) ≤ -(3 + m + 1 : ℝ) := by
      dsimp [u]; rw [if_pos hi0m1]
      have hpos : (0 : ℝ) ≤ 3 + m + 1 := by positivity
      nlinarith
    have hother_le : ∀ i, i ≠ i0 → u i * ((z' i : ℝ) - (z i : ℝ)) ≤ 1 := by
      intro i _
      dsimp [u]
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rcases hz_vals i with h0 | hm1
      · rcases hz'_vals i with hm1' | h0' | h1'
        · rw [h0, hm1']; norm_num
        · rw [h0, h0']; norm_num
        · rw [h0, h1']; norm_num
      · rcases hz'_vals i with hm1' | h0' | h1'
        · rw [hm1, hm1']; simp
        · rw [hm1, h0']; simp; linarith
        · rw [hm1, h1']; simp; linarith
    have hsum_split := (Finset.add_sum_erase Finset.univ
      (fun i => u i * ((z' i : ℝ) - (z i : ℝ))) (Finset.mem_univ i0)).symm
    have herase_le : ∑ i ∈ Finset.univ.erase i0, u i * ((z' i : ℝ) - (z i : ℝ)) ≤ (3 + m : ℝ) := by
      have hle1 : ∑ i ∈ Finset.univ.erase i0, u i * ((z' i : ℝ) - (z i : ℝ)) ≤
          ∑ _i ∈ Finset.univ.erase i0, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => hother_le i (Finset.mem_erase.mp hi).1
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_fin, nsmul_eq_mul, mul_one] at hle1
      have hle_cast : ((3 + m - 1 : ℕ) : ℝ) ≤ (3 + m : ℝ) := by
        exact_mod_cast Nat.sub_le (3 + m) 1
      linarith
    linarith
  · push Not at hpos
    have hz_allm1 : ∀ i, z i = -1 → z' i = -1 := hpos
    have hm1_ex : ∃ i, z i = -1 := by
      by_contra hno; push Not at hno
      apply hz_ne; ext i
      rcases hz_vals i with h0 | hm1
      · exact h0
      · exact False.elim (hno i hm1)
    rcases hm1_ex with ⟨i1, hi1⟩
    have hz'i1 : z' i1 = -1 := hz_allm1 i1 hi1
    have hz'_light : z' ∈ negPairSet m := by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz'
      rcases hz' with (hz'h | hz'l) | rfl
      · rcases (mem_heavySet.mp hz'h).2 i1 with h0 | h1 <;> omega
      · exact hz'l
      · simp at hz'i1
    rcases hdisagree with ⟨i0, hi0⟩
    have hzi0 : z i0 = 0 := by
      rcases hz_vals i0 with h0 | hm1
      · exact h0
      · exact False.elim (hi0 (by rw [hz_allm1 i0 hm1, hm1]))
    have hz'i0 : z' i0 = -1 := by
      rcases (mem_negPairSet_vals hz'_light).2.1 i0 with h0 | hm1
      · exact False.elim (hi0 (by rw [h0, hzi0]))
      · exact hm1
    have hnonpos : ∀ i, u i * ((z' i : ℝ) - (z i : ℝ)) ≤ 0 := by
      intro i
      dsimp [u]
      rcases hz_vals i with h0 | hm1
      · rcases (mem_negPairSet_vals hz'_light).2.1 i with h0' | hm1'
        · rw [h0, h0']; norm_num
        · rw [h0, hm1']; norm_num
      · rw [hz_allm1 i hm1, hm1]; simp
    have hi0_le : u i0 * ((z' i0 : ℝ) - (z i0 : ℝ)) = -1 := by
      dsimp [u]; rw [hzi0, hz'i0]; norm_num
    have hsum_le := Finset.single_le_sum (f := fun i => -(u i * ((z' i : ℝ) - (z i : ℝ))))
      (fun i _ => by linarith [hnonpos i]) (Finset.mem_univ i0)
    simp only [Finset.sum_neg_distrib] at hsum_le
    linarith

lemma light_point_exists_small_halfspace {m k : ℕ} {z : Fin (3 + m) → ℤ} {y : Fin (k + 2) → ℝ}
    (hz : z ∈ negPairSet m) (_hy : mixedPoint z y ∈ counterBody m k) :
    ∃ w : Point (3 + m) (k + 2),
      mixedVolume (counterBody m k ∩ throughPoint w (mixedPoint z y)) ≤
        (1 / 10 : ℝ) ^ (k + 2) * (volume (baseSimplex k)).toReal := by
  let u : Fin (3 + m) → ℝ := fun i => if z i = -1 then -(3 + m + 1 : ℝ) else 1
  let w : Point (3 + m) (k + 2) := (u, 0)
  refine ⟨w, ?_⟩
  have hsupp : ∀ z' : Fin (3 + m) → ℤ, z' ∉ ({z} : Finset (Fin (3 + m) → ℤ)) →
      {y' : Fin (k + 2) → ℝ | mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z y)} = ∅ := by
    intro z' hz'
    rw [Finset.mem_singleton] at hz'
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy'c hy'h
    have hz'_mem : z' ∈ heavySet m ∪ negPairSet m ∪ {0} := by
      rcases mixedPoint_mem_counterBody_z_mem hy'c with ha | hb | hc
      · simp [ha]
      · simp [hb]
      · simp [hc]
    have hsep := light_sep hz hz'_mem hz'
    simp only [throughPoint, Set.mem_ofPred_eq, mixedPoint, w, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero] at hy'h
    linarith
  rw [mixedVolume_inter_le_sum w (mixedPoint z y) {z} hsupp, Finset.sum_singleton]
  have hsub : {y' : Fin (k + 2) → ℝ | mixedPoint z y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z y)} ⊆
      lightFiber k := by
    intro y' hy'
    rw [← fiber_light hz]
    exact hy'.1
  have hle_vol : volume {y' : Fin (k + 2) → ℝ |
      mixedPoint z y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z y)} ≤
      ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k) := by
    calc volume _ ≤ volume (lightFiber k) := measure_mono hsub
      _ = ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k) := by
          rw [lightFiber, Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 10),
            Module.finrank_fin_fun]
  have hne_top : ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_baseSimplex_ne_top k)
  calc (volume {y' : Fin (k + 2) → ℝ |
          mixedPoint z y' ∈ counterBody m k ∩ throughPoint w (mixedPoint z y)}).toReal
      ≤ (ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k)).toReal :=
        ENNReal.toReal_mono hne_top hle_vol
    _ = (1 / 10 : ℝ) ^ (k + 2) * (volume (baseSimplex k)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

def uVec (c : Fin 3) (m : ℕ) : Fin (3 + m) → ℝ :=
  fun i => if i.val < 3 then (if i.val = c.val then -5 else 2) else -1

def vVec (c : Fin 3) (k : ℕ) : Fin (k + 2) → ℝ :=
  fun j =>
    if c = 0 then (if j.val = 0 then 1 else 0)
    else if c = 1 then (if j.val = 1 then 1 else 0)
    else (if j.val = 0 ∨ j.val = 1 then -1 else 0)

lemma vVec_dot_eval (c : Fin 3) (k : ℕ) (y : Fin (k + 2) → ℝ) :
    (c = 0 → ∑ j : Fin (k + 2), vVec c k j * y j = y 0) ∧
    (c = 1 → ∑ j : Fin (k + 2), vVec c k j * y j = y 1) ∧
    (c = 2 → ∑ j : Fin (k + 2), vVec c k j * y j = -(y 0 + y 1)) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · subst hc
    have hfun : (fun j : Fin (k + 2) => vVec 0 k j * y j) =
        fun j => if j = 0 then y 0 else 0 := by
      ext j
      dsimp [vVec]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hjv : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
        simp [hjv, hj0]
    rw [hfun]; simp
  · subst hc
    have hfun : (fun j : Fin (k + 2) => vVec 1 k j * y j) =
        fun j => if j = 1 then y 1 else 0 := by
      ext j
      dsimp [vVec]
      by_cases hj1 : j = 1
      · subst hj1; simp
      · have hjv : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
        simp [hjv, hj1]
    rw [hfun]; simp
  · subst hc
    have h01 : (0 : Fin (k + 2)) ≠ 1 := by simp
    have hfun : (fun j : Fin (k + 2) => vVec 2 k j * y j) =
        fun j => (if j = 0 then -y 0 else 0) + (if j = 1 then -y 1 else 0) := by
      ext j
      dsimp [vVec]
      by_cases hj0 : j = 0
      · have hj1 : j ≠ 1 := by rw [hj0]; exact h01
        subst hj0; simp [hj1]
      · by_cases hj1 : j = 1
        · subst hj1; simp [hj0]
        · have hj0v : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
          have hj1v : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
          simp [hj0v, hj1v, hj0, hj1]
    rw [hfun, Finset.sum_add_distrib]
    simp; ring

lemma sum_vVec_dot_eq_zero (k : ℕ) (y : Fin (k + 2) → ℝ) :
    ∑ c : Fin 3, ∑ j : Fin (k + 2), vVec c k j * y j = 0 := by
  rw [Fin.sum_univ_three]
  rw [(vVec_dot_eval 0 k y).1 rfl, (vVec_dot_eval 1 k y).2.1 rfl, (vVec_dot_eval 2 k y).2.2 rfl]
  ring

lemma uVec_sum_split (c : Fin 3) (m : ℕ) (z : Fin (3 + m) → ℤ) :
    ∑ i : Fin (3 + m), uVec c m i * (z i : ℝ) =
      (∑ d : Fin 3, uVec c m ⟨d.val, by omega⟩ * (z ⟨d.val, by omega⟩ : ℝ)) -
      (∑ j : Fin m, (z ⟨3 + j.val, by omega⟩ : ℝ)) := by
  have heq : ∑ i : Fin (3 + m), uVec c m i * (z i : ℝ) =
      (∑ d : Fin 3, uVec c m ⟨d.val, by omega⟩ * (z ⟨d.val, by omega⟩ : ℝ)) +
      (∑ j : Fin m, uVec c m ⟨3 + j.val, by omega⟩ * (z ⟨3 + j.val, by omega⟩ : ℝ)) := by
    rw [Fin.sum_univ_add]
    congr 1
  rw [heq]
  have htail : ∑ j : Fin m, uVec c m ⟨3 + j.val, by omega⟩ * (z ⟨3 + j.val, by omega⟩ : ℝ) =
      -∑ j : Fin m, (z ⟨3 + j.val, by omega⟩ : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge3 : ¬ (3 + j.val < 3) := by omega
    simp [uVec, hge3]
  rw [htail, sub_eq_add_neg]

lemma heavy_neg_on_covering {m k : ℕ} (c : Fin 3) {z' : Fin (3 + m) → ℤ}
    (hz' : z' ∈ heavySet m) {y' : Fin (k + 2) → ℝ} (hy' : y' ∈ heavyFiber k z') :
    (∑ i : Fin (3 + m), uVec c m i * (z' i : ℝ)) + (∑ j : Fin (k + 2), vVec c k j * y' j) < 0 := by
  rcases hy' with ⟨t', ht', rfl⟩
  have hb := baseSimplex_coord_bounds k ht'
  have hz'_vals := (mem_heavySet.mp hz').2
  have hz'_ne := (mem_heavySet.mp hz').1
  let b0 : Fin (3 + m) := 0
  let b1 : Fin (3 + m) := ⟨1, by omega⟩
  let b2 : Fin (3 + m) := ⟨2, by omega⟩
  have htail_nonneg : 0 ≤ ∑ j : Fin m, (z' ⟨3 + j.val, by omega⟩ : ℝ) := by
    refine Finset.sum_nonneg fun j _ => ?_
    rcases hz'_vals ⟨3 + j.val, by omega⟩ with h0 | h1
    · simp [h0]
    · simp [h1]
  have h_top_zero_tail_ge1 : z' b0 = 0 → z' b1 = 0 → z' b2 = 0 →
      1 ≤ ∑ j : Fin m, (z' ⟨3 + j.val, by omega⟩ : ℝ) := by
    intro h0 h1 h2
    have hex : ∃ j : Fin m, z' ⟨3 + j.val, by omega⟩ = 1 := by
      by_contra hno; push Not at hno
      apply hz'_ne; ext i
      by_cases hi3 : i.val < 3
      · change z' i = 0
        interval_cases hi : i.val
        · have hij : i = b0 := Fin.ext hi
          rw [hij]; exact h0
        · have hij : i = b1 := Fin.ext hi
          rw [hij]; exact h1
        · have hij : i = b2 := Fin.ext hi
          rw [hij]; exact h2
      · let j : Fin m := ⟨i.val - 3, by omega⟩
        have hij : i = ⟨3 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hij]
        rcases hz'_vals ⟨3 + j.val, by omega⟩ with hz0 | hz1
        · exact hz0
        · exact False.elim (hno j hz1)
    rcases hex with ⟨j0, hj0⟩
    have hnonneg : ∀ j : Fin m, 0 ≤ (z' ⟨3 + j.val, by omega⟩ : ℝ) := fun j => by
      rcases hz'_vals ⟨3 + j.val, by omega⟩ with h | h <;> simp [h]
    have h1j : 1 ≤ (z' ⟨3 + j0.val, by omega⟩ : ℝ) := by rw [hj0]; norm_num
    exact le_trans h1j (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ j0))
  rw [uVec_sum_split c m z']
  rw [Fin.sum_univ_three]
  have hb0_eq : (⟨0, by omega⟩ : Fin (3 + m)) = b0 := rfl
  have hshift_eval :
      ((shiftVec k z' +ᵥ t') 0 = (shift2 (decide (z' b0 = 1)) (decide (z' b1 = 1))
        (decide (z' b2 = 1))).1 + t' 0) ∧
      ((shiftVec k z' +ᵥ t') 1 = (shift2 (decide (z' b0 = 1)) (decide (z' b1 = 1))
        (decide (z' b2 = 1))).2 + t' 1) := by
    constructor <;> simp [vadd_eq_add, shiftVec, b0, b1, b2, hb0_eq]
  have ht0 := hb.1
  have ht1 := hb.2.1
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc_cases with rfl | rfl | rfl
  · rw [(vVec_dot_eval 0 k (shiftVec k z' +ᵥ t')).1 rfl, hshift_eval.1]
    rcases hz'_vals b0 with h0 | h0 <;> rcases hz'_vals b1 with h1 | h1 <;>
      rcases hz'_vals b2 with h2 | h2
    · have htail := h_top_zero_tail_ge1 h0 h1 h2
      simp [uVec, shift2, b0, b1, b2, h0, h1, h2]
      linarith [ht0.1, ht0.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2]
  · rw [(vVec_dot_eval 1 k (shiftVec k z' +ᵥ t')).2.1 rfl, hshift_eval.2]
    rcases hz'_vals b0 with h0 | h0 <;> rcases hz'_vals b1 with h1 | h1 <;>
      rcases hz'_vals b2 with h2 | h2
    · have htail := h_top_zero_tail_ge1 h0 h1 h2
      simp [uVec, shift2, b0, b1, b2, h0, h1, h2]
      linarith [ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht1.1, ht1.2]
  · rw [(vVec_dot_eval 2 k (shiftVec k z' +ᵥ t')).2.2 rfl, hshift_eval.1, hshift_eval.2]
    rcases hz'_vals b0 with h0 | h0 <;> rcases hz'_vals b1 with h1 | h1 <;>
      rcases hz'_vals b2 with h2 | h2
    · have htail := h_top_zero_tail_ge1 h0 h1 h2
      simp [uVec, shift2, b0, b1, b2, h0, h1, h2]
      linarith [ht0.1, ht0.2, ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2, ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2, ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2, ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2, ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2, ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2, ht1.1, ht1.2]
    · simp [uVec, shift2, b0, b1, b2, h0, h1, h2]; linarith [ht0.1, ht0.2, ht1.1, ht1.2]

lemma off_group_light_neg {m k : ℕ} (c c' : Fin 3) (hc : c' ≠ c)
    {z' : Fin (3 + m) → ℤ} (hz' : z' ∈ negPairGroup c' m)
    {y' : Fin (k + 2) → ℝ} (hy' : y' ∈ lightFiber k) :
    (∑ i : Fin (3 + m), uVec c m i * (z' i : ℝ)) + (∑ j : Fin (k + 2), vVec c k j * y' j) < 0 := by
  rcases Finset.mem_image.mp hz' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hp with ⟨j0, _, rfl⟩
  rcases hy' with ⟨t', ht', rfl⟩
  have hb := baseSimplex_coord_bounds k ht'
  have hu : ∑ i : Fin (3 + m), uVec c m i * ((-pairPt c' m j0 i : ℤ) : ℝ) = -1 := by
    rw [uVec_sum_split]
    have htop : ∑ d : Fin 3, uVec c m ⟨d.val, by omega⟩ * ((-pairPt c' m j0 ⟨d.val, by omega⟩ : ℤ) : ℝ) = -2 := by
      have hfun : (fun d : Fin 3 => uVec c m ⟨d.val, by omega⟩ * ((-pairPt c' m j0 ⟨d.val, by omega⟩ : ℤ) : ℝ)) =
          fun d => if d = c' then -2 else 0 := by
        ext d
        by_cases hd : d = c'
        · rw [hd]
          have hne : c'.val ≠ c.val := fun hv => hc (Fin.ext hv)
          have h3 : c'.val < 3 := c'.isLt
          simp [uVec, pairPt, h3, hne]
        · have hne1 : d.val ≠ c'.val := fun hv => hd (Fin.ext hv)
          have hne2 : d.val ≠ 3 + j0.val := by omega
          simp [pairPt, hne1, hne2, hd]
      rw [hfun]
      simp
    have hbot : ∑ j : Fin m, ((-pairPt c' m j0 ⟨3 + j.val, by omega⟩ : ℤ) : ℝ) = -1 := by
      have hfun : (fun j : Fin m => ((-pairPt c' m j0 ⟨3 + j.val, by omega⟩ : ℤ) : ℝ)) =
          fun j => if j = j0 then -1 else 0 := by
        ext j
        by_cases hj : j = j0
        · subst hj; simp [pairPt]
        · have hne1 : 3 + j.val ≠ c'.val := by omega
          have hne2 : j.val ≠ j0.val := fun hv => hj (Fin.ext hv)
          simp [pairPt, hne1, hne2, hj]
      rw [hfun]
      simp
    rw [htop, hbot]
    norm_num
  have hu' : ∑ i : Fin (3 + m), uVec c m i * (((-pairPt c' m j0) i : ℤ) : ℝ) = -1 := hu
  rw [hu']
  have ht0 := hb.1
  have ht1 := hb.2.1
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc_cases with rfl | rfl | rfl
  · rw [(vVec_dot_eval 0 k ((1 / 10 : ℝ) • t')).1 rfl]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [ht0.1, ht0.2]
  · rw [(vVec_dot_eval 1 k ((1 / 10 : ℝ) • t')).2.1 rfl]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [ht1.1, ht1.2]
  · rw [(vVec_dot_eval 2 k ((1 / 10 : ℝ) • t')).2.2 rfl]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [ht0.1, ht1.1]

lemma origin_point_exists_small_halfspace {m k : ℕ} {y : Fin (k + 2) → ℝ}
    (_hy : mixedPoint (0 : Fin (3 + m) → ℤ) y ∈ counterBody m k) :
    ∃ w : Point (3 + m) (k + 2),
      mixedVolume (counterBody m k ∩ throughPoint w (mixedPoint (0 : Fin (3 + m) → ℤ) y)) ≤
        ((m : ℝ) * (1 / 10 : ℝ) ^ (k + 2) +
          1600 * (k + 2 : ℝ) * (k + 1 : ℝ) * (7 / 10 : ℝ) ^ k) * (volume (baseSimplex k)).toReal := by
  have hsum0 := sum_vVec_dot_eq_zero k y
  have hex_c : ∃ c : Fin 3, 0 ≤ ∑ j : Fin (k + 2), vVec c k j * y j := by
    by_contra hno
    push Not at hno
    have hlt0 : ∑ c : Fin 3, ∑ j : Fin (k + 2), vVec c k j * y j < 0 :=
      Finset.sum_neg (fun c _ => hno c) Finset.univ_nonempty
    linarith
  rcases hex_c with ⟨c, hc_nonneg⟩
  let w : Point (3 + m) (k + 2) := (uVec c m, vVec c k)
  refine ⟨w, ?_⟩
  let S : Finset (Fin (3 + m) → ℤ) := negPairGroup c m ∪ {0}
  have hsupp : ∀ z' : Fin (3 + m) → ℤ, z' ∉ S →
      {y' : Fin (k + 2) → ℝ | mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)} = ∅ := by
    intro z' hz'
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy'c hy'h
    simp only [throughPoint, Set.mem_ofPred_eq, mixedPoint, w, Pi.zero_apply, Int.cast_zero, sub_zero] at hy'h
    have hneg : (∑ i : Fin (3 + m), uVec c m i * (z' i : ℝ)) +
        (∑ j : Fin (k + 2), vVec c k j * y' j) < 0 := by
      rcases mixedPoint_mem_counterBody_z_mem hy'c with ha | hb | hc0
      · have hy'_hf : y' ∈ heavyFiber k z' := by
          rw [← fiber_heavy ha]
          exact hy'c
        exact heavy_neg_on_covering c ha hy'_hf
      · have hy'_lf : y' ∈ lightFiber k := by
          rw [← fiber_light hb]
          exact hy'c
        rw [negPairSet_eq_union] at hb
        simp only [Finset.mem_union] at hb
        have hnot_c : z' ∉ negPairGroup c m := fun hc' => hz' (Finset.mem_union_left _ hc')
        rcases hb with (hb0 | hb1) | hb2
        · have hne : (0 : Fin 3) ≠ c := by intro h; subst h; exact hnot_c hb0
          exact off_group_light_neg c 0 hne hb0 hy'_lf
        · have hne : (1 : Fin 3) ≠ c := by intro h; subst h; exact hnot_c hb1
          exact off_group_light_neg c 1 hne hb1 hy'_lf
        · have hne : (2 : Fin 3) ≠ c := by intro h; subst h; exact hnot_c hb2
          exact off_group_light_neg c 2 hne hb2 hy'_lf
      · exfalso
        apply hz'
        rw [hc0]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    have hrew : (∑ j : Fin (k + 2), vVec c k j * (y' j - y j)) =
        (∑ j, vVec c k j * y' j) - (∑ j, vVec c k j * y j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew] at hy'h
    linarith
  rw [mixedVolume_inter_le_sum w (mixedPoint 0 y) S hsupp]
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  have hdisj : Disjoint (negPairGroup c m) {0} := by
    rw [Finset.disjoint_singleton_right]
    intro h0
    apply zero_notMem_negPairSet m
    rw [negPairSet_eq_union]
    rcases hc_cases with rfl | rfl | rfl <;> simp [h0]
  dsimp [S]
  rw [Finset.sum_union hdisj, Finset.sum_singleton]
  have h1 : ∑ z' ∈ negPairGroup c m, (volume {y' : Fin (k + 2) → ℝ |
      mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)}).toReal ≤
      ((m : ℝ) * (1 / 10 : ℝ) ^ (k + 2)) * (volume (baseSimplex k)).toReal := by
    have hterm : ∀ z' ∈ negPairGroup c m, (volume {y' : Fin (k + 2) → ℝ |
        mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)}).toReal ≤
        (1 / 10 : ℝ) ^ (k + 2) * (volume (baseSimplex k)).toReal := by
      intro z' hz'
      have hz'_neg : z' ∈ negPairSet m := by
        rw [negPairSet_eq_union]
        rcases hc_cases with rfl | rfl | rfl <;> simp [hz']
      have hsub : {y' : Fin (k + 2) → ℝ |
          mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)} ⊆ lightFiber k := by
        intro y' hy'
        rw [← fiber_light hz'_neg]
        exact hy'.1
      have hle_vol : volume {y' : Fin (k + 2) → ℝ |
          mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)} ≤
          ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k) := by
        calc volume _ ≤ volume (lightFiber k) := measure_mono hsub
          _ = ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k) := by
              rw [lightFiber, Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 10),
                Module.finrank_fin_fun]
      have hne_top : ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_baseSimplex_ne_top k)
      calc (volume {y' : Fin (k + 2) → ℝ |
              mixedPoint z' y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)}).toReal
          ≤ (ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) * volume (baseSimplex k)).toReal :=
            ENNReal.toReal_mono hne_top hle_vol
        _ = (1 / 10 : ℝ) ^ (k + 2) * (volume (baseSimplex k)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hsum_le := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul, card_negPairGroup] at hsum_le
    linarith
  have h2 : (volume {y' : Fin (k + 2) → ℝ |
      mixedPoint 0 y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)}).toReal ≤
      (1600 * (k + 2 : ℝ) * (k + 1 : ℝ) * (7 / 10 : ℝ) ^ k) * (volume (baseSimplex k)).toReal := by
    have hsub : {y' : Fin (k + 2) → ℝ |
        mixedPoint 0 y' ∈ counterBody m k ∩ throughPoint w (mixedPoint 0 y)} ⊆ originBox k :=
      fun y' hy' => fiber_origin_subset hy'.1
    have hbox_ne_top : volume (originBox k) ≠ ⊤ := by
      rw [volume_originBox]
      exact ENNReal.ofReal_ne_top
    have hle := ENNReal.toReal_mono hbox_ne_top (measure_mono hsub)
    rwa [toReal_volume_originBox] at hle
  linarith

/-! ### Stage 5: Final Disproof -/

lemma disproof_param (m k : ℕ) (hm1 : 1 ≤ m)
    (hm_vol : 1 < 3 * (m : ℝ) * (1 / 10 : ℝ) ^ (k + 2))
    (h10 : (1 / 10 : ℝ) ^ (k + 2) < 35 / 100)
    (hcomb : (m : ℝ) * (1 / 10 : ℝ) ^ (k + 2) +
      1600 * (k + 2 : ℝ) * (k + 1 : ℝ) * (7 / 10 : ℝ) ^ k < 35 / 100) :
    ¬ (type_of% @OMA.S_arxiv_2411_11864.main) := by
  intro hmain
  let n : ℕ := 3 + m
  let C : Set (Point n (k + 2)) := counterBody m k
  have hvol_gt : (2 ^ n : ℝ) * (volume (baseSimplex k)).toReal < mixedVolume C :=
    mixedVolume_counterBody_gt hm_vol
  have hvol_pos : 0 < mixedVolume C := by
    have hpos_lhs : 0 < (2 ^ n : ℝ) * (volume (baseSimplex k)).toReal :=
      mul_pos (by positivity) (volume_baseSimplex_pos k)
    linarith
  obtain ⟨hexp, z, y, hzy, hdepth⟩ :=
    hmain n (k + 2) C (isCompact_counterBody m k) (convex_counterBody m k)
      (interior_counterBody_nonempty m k hm1) hvol_pos
  have hexp_inv : (35 / 100 : ℝ) < 1 / Real.exp 1 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    rw [lt_div_iff₀ h0]
    linarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdf_gt : (35 / 100 : ℝ) / (2 : ℝ) ^ n < depthFraction n (k + 2) := by
    have hlt : (35 / 100 : ℝ) / (2 : ℝ) ^ n < 1 / ((2 : ℝ) ^ n * Real.exp 1) := by
      rw [div_eq_mul_inv (35 / 100 : ℝ), one_div, mul_inv, mul_comm ((2 : ℝ) ^ n)⁻¹]
      have hexp_inv' : (35 / 100 : ℝ) < (Real.exp 1)⁻¹ := by simpa [one_div] using hexp_inv
      exact mul_lt_mul_of_pos_right hexp_inv' (inv_pos.mpr h2n_pos)
    exact lt_of_lt_of_le hlt hexp
  have hbound_C : ((35 / 100 : ℝ) / (2 : ℝ) ^ n) * mixedVolume C <
      depthFraction n (k + 2) * mixedVolume C :=
    mul_lt_mul_of_pos_right hdf_gt hvol_pos
  have h35_vs : (35 / 100 : ℝ) * (volume (baseSimplex k)).toReal <
      depthFraction n (k + 2) * mixedVolume C := by
    have hstep1 : (35 / 100 : ℝ) * (volume (baseSimplex k)).toReal <
        ((35 / 100 : ℝ) / (2 : ℝ) ^ n) * mixedVolume C := by
      have hmul := mul_lt_mul_of_pos_left hvol_gt (div_pos (by norm_num : (0 : ℝ) < 35 / 100) h2n_pos)
      have heq : ((35 / 100 : ℝ) / (2 : ℝ) ^ n) * ((2 ^ n : ℝ) * (volume (baseSimplex k)).toReal) =
          (35 / 100 : ℝ) * (volume (baseSimplex k)).toReal := by
        have hne : (2 : ℝ) ^ n ≠ 0 := h2n_pos.ne'
        field_simp [hne]
      linarith [heq]
    linarith
  rcases mixedPoint_mem_counterBody_z_mem hzy with hz_h | hz_l | rfl
  · obtain ⟨w, hw⟩ := heavy_point_exists_small_halfspace hz_h hzy
    have hle := le_trans (hdepth w) hw
    have hgamma : ((k + 2 : ℝ) / (k + 3 : ℝ)) ^ (k + 2) =
        (2 ^ n : ℝ) * depthFraction n (k + 2) := by
      simp only [depthFraction]
      have hne : (2 : ℝ) ^ n ≠ 0 := h2n_pos.ne'
      push_cast
      field_simp [hne]
      ring_nf
    have hle' : (2 ^ n : ℝ) * depthFraction n (k + 2) * (volume (baseSimplex k)).toReal ≥
        depthFraction n (k + 2) * mixedVolume C := by
      rw [← hgamma]
      exact hle
    have hdf_pos : 0 < depthFraction n (k + 2) := by
      have h0 : 0 < (35 / 100 : ℝ) / (2 : ℝ) ^ n := div_pos (by norm_num) h2n_pos
      linarith
    have hmul := mul_lt_mul_of_pos_left hvol_gt hdf_pos
    have heq : depthFraction n (k + 2) * ((2 ^ n : ℝ) * (volume (baseSimplex k)).toReal) =
        (2 ^ n : ℝ) * depthFraction n (k + 2) * (volume (baseSimplex k)).toReal := by ring
    linarith [heq]
  · obtain ⟨w, hw⟩ := light_point_exists_small_halfspace hz_l hzy
    have hle := le_trans (hdepth w) hw
    have hlt := mul_lt_mul_of_pos_right h10 (volume_baseSimplex_pos k)
    linarith
  · obtain ⟨w, hw⟩ := origin_point_exists_small_halfspace hzy
    have hle := le_trans (hdepth w) hw
    have hlt := mul_lt_mul_of_pos_right hcomb (volume_baseSimplex_pos k)
    linarith

theorem disproof_aux : ¬ (type_of% @OMA.S_arxiv_2411_11864.main) := by
  refine disproof_param (34 * 10 ^ 58) 58 ?_ ?_ ?_ ?_
  · exact Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
  · have hm_cast : ((34 * 10 ^ 58 : ℕ) : ℝ) = 34 * (10 : ℝ) ^ 58 := by push_cast; ring
    rw [hm_cast]
    have hpow : (10 : ℝ) ^ 58 * (1 / 10 : ℝ) ^ (58 + 2) = 1 / 100 := by norm_num
    nlinarith [hpow]
  · norm_num
  · have hm_cast : ((34 * 10 ^ 58 : ℕ) : ℝ) = 34 * (10 : ℝ) ^ 58 := by push_cast; ring
    rw [hm_cast]
    have hpow : (10 : ℝ) ^ 58 * (1 / 10 : ℝ) ^ (58 + 2) = 1 / 100 := by norm_num
    have h1 : 34 * (10 : ℝ) ^ 58 * (1 / 10 : ℝ) ^ (58 + 2) = 34 / 100 := by nlinarith [hpow]
    have h2 : 1600 * (58 + 2 : ℝ) * (58 + 1 : ℝ) * (7 / 10 : ℝ) ^ 58 < 1 / 100 := by norm_num
    linarith

end OMA.S_arxiv_2411_11864.Disproof

/-- Disproof of Oertel's conjecture on the mixed-integer halfspace depth (`OMA.S_arxiv_2411_11864.main`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2411_11864.main) :=
  OMA.S_arxiv_2411_11864.Disproof.disproof_aux


