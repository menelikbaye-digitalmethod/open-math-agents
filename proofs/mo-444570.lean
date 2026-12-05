import OMAStatements.S_mo_444570
import Mathlib

open MeasureTheory Set
open OMA.S_mo_444570

private theorem midpoint_inside (c : Plane) (r : ℝ)
    (h₁ : (-1, 0) ∈ Disk c r) (h₂ : (1, 0) ∈ Disk c r) :
    qdist c (0, 0) < r ^ 2 := by
  change qdist c (-1, 0) ≤ r ^ 2 at h₁
  change qdist c (1, 0) ≤ r ^ 2 at h₂
  dsimp [qdist] at *
  nlinarith only [h₁, h₂]

theorem OMA.solution : type_of% @OMA.S_mo_444570.main := by
  rintro ⟨L, hL, hmin⟩
  have hpos : 0 < volume L := by
    rcases hL with ⟨ha, hb, c₁, c₂, r₁, r₂, hr₁, hr₂, rfl⟩
    have hopen (c : Plane) (r : ℝ) : IsOpen {p : Plane | qdist c p < r ^ 2} := by
      apply isOpen_lt _ continuous_const
      unfold qdist
      fun_prop
    let U : Set Plane := {p | qdist c₁ p < r₁ ^ 2} ∩ {p | qdist c₂ p < r₂ ^ 2}
    have hUopen : IsOpen U := (hopen c₁ r₁).inter (hopen c₂ r₂)
    have hmU : (0, 0) ∈ U := ⟨midpoint_inside c₁ r₁ ha.1 hb.1,
      midpoint_inside c₂ r₂ ha.2 hb.2⟩
    have hUpos : 0 < volume U := IsOpen.measure_pos volume hUopen ⟨(0, 0), hmU⟩
    have hsub : U ⊆ Lens c₁ c₂ r₁ r₂ := by
      intro p hp
      change qdist c₁ p < r₁ ^ 2 ∧ qdist c₂ p < r₂ ^ 2 at hp
      change qdist c₁ p ≤ r₁ ^ 2 ∧ qdist c₂ p ≤ r₂ ^ 2
      exact ⟨hp.1.le, hp.2.le⟩
    exact lt_of_lt_of_le hUpos (measure_mono hsub)
  rcases ENNReal.lt_iff_exists_real_btwn.mp hpos with ⟨t, ht0, ht, htL⟩
  have ht' : 0 < t := ENNReal.ofReal_pos.mp ht
  let R : ℝ := 2 / t
  have hR : 0 < R := by dsimp [R]; positivity
  let r : ℝ := Real.sqrt (R ^ 2 + 1)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = R ^ 2 + 1 := Real.sq_sqrt (by positivity)
  let K : Set Plane := Lens (0, R) (0, -R) r r
  have hK : Feasible K := by
    refine ⟨?_, ?_, (0, R), (0, -R), r, r, hr, hr, rfl⟩
    · change qdist (0, R) (-1, 0) ≤ r ^ 2 ∧ qdist (0, -R) (-1, 0) ≤ r ^ 2
      rw [hrsq]
      constructor <;> dsimp [qdist] <;> nlinarith
    · change qdist (0, R) (1, 0) ≤ r ^ 2 ∧ qdist (0, -R) (1, 0) ≤ r ^ 2
      rw [hrsq]
      constructor <;> dsimp [qdist] <;> nlinarith
  let B : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 / (2 * R)) (1 / (2 * R))
  have hKB : K ⊆ B := by
    intro p hp
    change qdist (0, R) p ≤ r ^ 2 ∧ qdist (0, -R) p ≤ r ^ 2 at hp
    rw [hrsq] at hp
    rcases hp with ⟨hp₁, hp₂⟩
    dsimp [qdist] at hp₁ hp₂
    have h₁ : p.1 ^ 2 + p.2 ^ 2 - 2 * R * p.2 ≤ 1 := by nlinarith only [hp₁]
    have h₂ : p.1 ^ 2 + p.2 ^ 2 + 2 * R * p.2 ≤ 1 := by nlinarith only [hp₂]
    have hx : p.1 ^ 2 ≤ 1 := by nlinarith only [sq_nonneg p.2, h₁, h₂]
    have hxa : |p.1| ≤ 1 := by
      rw [← abs_one (α := ℝ), ← sq_le_sq]
      simpa using hx
    have hylo : -1 / (2 * R) ≤ p.2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * R)).2
      nlinarith only [sq_nonneg p.1, sq_nonneg p.2, h₁]
    have hyhi : p.2 ≤ 1 / (2 * R) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * R)).2
      nlinarith only [sq_nonneg p.1, sq_nonneg p.2, h₂]
    exact ⟨abs_le.mp hxa, ⟨hylo, hyhi⟩⟩
  have hBvol : volume B = ENNReal.ofReal t := by
    dsimp [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp [R]
    field_simp
    <;> ring
  exact (not_lt_of_ge (hmin K hK)) (calc
    volume K ≤ volume B := measure_mono hKB
    _ = ENNReal.ofReal t := hBvol
    _ < volume L := htL)
