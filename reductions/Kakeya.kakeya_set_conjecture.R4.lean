import FormalConjectures.Wikipedia.Kakeya
import Mathlib
-- The geometric part (Kakeya maximal bound implies Kakeya set bound) is the Lean formalization by OpenAI
-- (github.com/openai/math, lean/OAI/MeasureTheory/Kakeya, Apache-2.0), ported in proofs/Kakeya.kakeya_set_conjecture.R3.H2
-- (contestant work, credit the author), with its definitions inlined.
-- H1 and H2 are the restricted-type L^1 Kakeya maximal bound for indicators of sets
-- (dimension 2, a Cordoba-type theorem; dimension at least 3, open), which is all the argument uses.
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OMA.R_Kakeya_kakeya_set_conjecture_R4

def H1 : Prop := ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A → volume A ≠ ∞ → (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / volume (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val)) ≤ ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (2 : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val) Set.univ ^ (1 - 1 / (2 : ℝ))

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → volume A ≠ ∞ → (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / volume (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤ ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^ (1 - 1 / (n : ℝ))

theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
end
end
section
end
section
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
theorem isOpen_tube {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) : IsOpen ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
theorem measurableSet_tube {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) := (isOpen_tube δ ω x).measurableSet
theorem mem_tube_iff {n : ℕ} {δ : ℝ} {ω x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ) ↔
      ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), dist y (x + t • ω) < δ := by
  simp [Metric.mem_ball]
theorem center_ball_subset_tube {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :
    Metric.ball x δ ⊆ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ) := by
  intro y hy
  apply mem_tube_iff.mpr
  exact ⟨0, by norm_num, by simpa using hy⟩
theorem tube_subset_ball {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :
    (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ) ⊆ Metric.ball x (δ + ‖ω‖ / 2) := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  have hp : dist (x + t • ω) x ≤ ‖ω‖ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hta : |t| ≤ 1 / 2 := abs_le.mpr ht
    nlinarith [mul_le_mul_of_nonneg_right hta (norm_nonneg ω)]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_lt_of_le hyt hp)
theorem volume_tube_lt_top {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :
    volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) < ∞ :=
  (measure_mono (tube_subset_ball δ ω x)).trans_lt measure_ball_lt_top
theorem volume_tube_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : EuclideanSpace ℝ (Fin n)) :
    0 < volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) :=
  (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono (center_ball_subset_tube δ ω x))
end
section
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
end
end
section
open _root_.MeasureTheory Filter
open scoped ENNReal
noncomputable section
theorem measurableSet_packetCap {n : ℕ} (δ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet ({ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) := by
  have hc : Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ ‖ω - v‖) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet
end
end
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise
noncomputable section
theorem sphereMeasure_packetCap {n : ℕ} (δ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ({ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) =
      (n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • {ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) := by
  have himage : (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) ''
      ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) ⁻¹' {ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) =
      {ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32} := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      simpa only [mem_sphere, dist_zero_right] using hx.1
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_packetCap δ v), Measure.toSphere_apply' _ ((measurableSet_packetCap δ v).preimage measurable_subtype_coe), himage]
  simp
theorem norm_normalize_sub_unit_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} (hx : x ≠ 0) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * ‖‖x‖⁻¹ • x - v‖ ≤ 2 * ‖x - r • v‖ := by
  let u : E := ‖x‖⁻¹ • x
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxnorm]
  have hux : ‖x‖ • u = x := by simp [u, smul_smul, hxnorm]
  have hid : r • (u - v) = (r - ‖x‖) • u + (x - r • v) := by
    rw [sub_smul, hux, smul_sub]
    abel
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hrev : |r - ‖x‖| ≤ ‖x - r • v‖ := by
    simpa only [hnormrv, norm_sub_rev] using abs_norm_sub_norm_le (r • v) x
  calc
    r * ‖‖x‖⁻¹ • x - v‖ = ‖r • (u - v)‖ := by simp [norm_smul, abs_of_pos hr, u]
    _ = ‖(r - ‖x‖) • u + (x - r • v)‖ := by rw [hid]
    _ ≤ ‖(r - ‖x‖) • u‖ + ‖x - r • v‖ := norm_add_le _ _
    _ = |r - ‖x‖| + ‖x - r • v‖ := by simp [norm_smul, hu]
    _ ≤ 2 * ‖x - r • v‖ := by linarith
theorem ball_subset_packetCap_cone {n : ℕ} {δ r : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    (hrlo : 1 / 2 ≤ r) (hrhi : r ≤ 3 / 4) :
    ball (r • v) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • {ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32} := by
  intro x hx
  have hdist : ‖x - r • v‖ < δ / 512 := hx
  have hr : 0 < r := by linarith
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hx0 : x ≠ 0 := by
    intro hx0
    simp only [hx0, zero_sub, norm_neg, hnormrv] at hdist
    linarith
  have hx1 : ‖x‖ < 1 := by
    have ht := norm_add_le (x - r • v) (r • v)
    rw [sub_add_cancel, hnormrv] at ht
    linarith
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx0]
  have hcap : ‖‖x‖⁻¹ • x - v‖ ≤ δ / 32 := by
    have ht := norm_normalize_sub_unit_mul hx0 hv hr
    have hn := norm_nonneg (‖x‖⁻¹ • x - v)
    nlinarith
  refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hx1⟩, ‖x‖⁻¹ • x, ⟨hunit, hcap⟩, ?_⟩
  simp [smul_smul, norm_ne_zero_iff.mpr hx0]
theorem capPacking_count_lower {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    1 / (2 * δ) ≤ (⌊1 / δ⌋₊ : ℝ) := by
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have hfloor : 1 ≤ ⌊1 / δ⌋₊ := Nat.le_floor (by simpa using hge)
  have hfloor' : (1 : ℝ) ≤ (⌊1 / δ⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one (1 / δ)
  have heq : 1 / (2 * δ) = (1 / δ) / 2 := by ring
  rw [heq]
  linarith
theorem capPacking_ball_subset {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    {j : ℕ} (hj : j < ⌊1 / δ⌋₊) :
    ball (((1 / 2 + (j : ℝ) * δ / 4) • v)) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • {ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32} := by
  have hjle : (j : ℝ) ≤ 1 / δ :=
    (Nat.cast_le.mpr hj.le).trans (Nat.floor_le (by positivity))
  have hjmul : (j : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ).mp hjle
  apply ball_subset_packetCap_cone hδ hδone hv
  · have hnonneg : 0 ≤ (j : ℝ) * δ / 4 := by positivity
    linarith
  · linarith
theorem capPacking_balls_disjoint {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (ball (((1 / 2 + (i : ℝ) * δ / 4) • v)) (δ / 512))
      (ball (((1 / 2 + (j : ℝ) * δ / 4) • v)) (δ / 512)) := by
  have hdiff : 1 ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (i : ℝ) < j := by exact_mod_cast h
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (j : ℝ) < i := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith
  have hsep : δ / 4 ≤ dist (((1 / 2 + (i : ℝ) * δ / 4) • v)) (((1 / 2 + (j : ℝ) * δ / 4) • v)) := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have heq : (1 / 2 + (i : ℝ) * δ / 4) - (1 / 2 + (j : ℝ) * δ / 4) =
        ((i : ℝ) - j) * (δ / 4) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
    nlinarith
  apply Metric.ball_disjoint_ball
  linarith
theorem capPacking_measure_le {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (∑ j ∈ Finset.range ⌊1 / δ⌋₊,
      volume (ball (((1 / 2 + (j : ℝ) * δ / 4) • v)) (δ / 512))) ≤
      volume (Ioo (0 : ℝ) 1 • {ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) := by
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ capPacking_balls_disjoint hδ hv hij)
    (fun _ _ ↦ measurableSet_ball)]
  apply measure_mono
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  exact capPacking_ball_subset hδ hδone hv (Finset.mem_range.mp hj) hx
theorem packetCap_measure_lower_floor {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ≥0∞) * (⌊1 / δ⌋₊ : ℝ≥0∞) * ENNReal.ofReal ((δ / 512) ^ n) *
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ({ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) := by
  rw [sphereMeasure_packetCap]
  have h := capPacking_measure_le hδ hδone hv
  simp_rw [(volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_ball_of_pos _
    (show 0 < δ / 512 by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [nsmul_eq_mul, mul_assoc] using hm
theorem packetCap_real_lower_floor {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)).real ({ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) := by
  have h := ENNReal.toReal_mono (measure_ne_top (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) _)
    (packetCap_measure_lower_floor hδ hδone hv)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (δ / 512) ^ n by positivity), Measure.real] using h
theorem packetCap_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)).real ({ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ δ / 32}) := by
  have hfloor := capPacking_count_lower hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by
    rw [div_pow, hp]
    field_simp
  rw [heq] at hmono
  exact hmono.trans (packetCap_real_lower_floor hδ hδone hv)
theorem packetCap_lower_coefficient_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 * 512 ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
      measure_ball_lt_top.ne
  positivity
theorem capCover_count_upper {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (⌊1 / δ⌋₊ + 1 : ℝ) ≤ 2 / δ := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have heq : 2 / δ = 2 * (1 / δ) := by ring
  rw [heq]
  linarith
end
end
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise
noncomputable section
theorem preimage_add_tube_center {n : ℕ} (δ : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    (fun y ↦ x + y) ⁻¹' (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ) = (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t_tb • v) δ) := by
  ext y
  simp only [mem_preimage, mem_tube_iff, zero_add, dist_add_left, Set.mem_iUnion, Metric.mem_ball, exists_prop]
theorem volume_tube_center_eq {n : ℕ} (δ : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ)) = volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t_tb • v) δ)) := by
  have h := measure_preimage_add (volume : Measure (EuclideanSpace ℝ (Fin n))) x ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ))
  rw [preimage_add_tube_center] at h
  exact h.symm
theorem tube_subset_ball_cover {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ) ⊆ ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1),
      ball (x + ((j : ℝ) * δ - 1 / 2) • v) (2 * δ) := by
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_tube_iff.mp hy
  let r : ℝ := t + 1 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [ht.1]
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [ht.2]
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hr1 hδ.le))
  have hjlo : (j : ℝ) * δ ≤ r :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr0 hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  have hdist : dist (x + t • v) (x + ((j : ℝ) * δ - 1 / 2) • v) < δ := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have hlo : 0 ≤ t - ((j : ℝ) * δ - 1 / 2) := by dsimp [r] at hjlo; linarith
    rw [abs_of_nonneg hlo]
    dsimp [r] at hjhi
    linarith
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
    (dist_triangle y (x + t • v) _).trans_lt (by linarith)⟩
theorem volume_tube_upper_floor {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ)) ≤ ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h := (measure_mono (tube_subset_ball_cover hδ hv x)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) _ _)
  simp_rw [(volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  simpa [nsmul_eq_mul, mul_assoc] using h
theorem volume_tube_real_upper_floor {n : ℕ} {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    volume.real ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ)) ≤ (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hfin : ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono hfin (volume_tube_upper_floor hδ hv x)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using h
theorem volume_tube_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    volume.real ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ)) ≤
      (2 ^ (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * δ ^ (n - 1) := by
  have hfloor := capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ENNReal.toReal_nonneg
  have hmono : (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      (2 ^ (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (volume_tube_real_upper_floor hδ hv x).trans (hmono.trans_eq heq)
end
end
section
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
theorem lowerSemicontinuous_lintegral_family
    {P α : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [MeasurableSpace α] {μ : Measure α} (F : P → α → ℝ≥0∞)
    (hm : ∀ p, AEMeasurable (F p) μ) (hl : ∀ a, LowerSemicontinuous (fun p ↦ F p a)) :
    LowerSemicontinuous (fun p ↦ ∫⁻ a, F p a ∂μ) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  calc
    (∫⁻ a, F p a ∂μ) ≤ ∫⁻ a, liminf (fun p ↦ F p a) (𝓝 p) ∂μ :=
      lintegral_mono fun a ↦ (hl a).le_liminf p
    _ ≤ liminf (fun p ↦ ∫⁻ a, F p a ∂μ) (𝓝 p) := lintegral_liminf_le' hm
theorem isOpen_tube_parameter_set {n : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsOpen {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | y ∈ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t_tb • z.1) δ)} := by
  have heq : {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | y ∈ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t_tb • z.1) δ)} =
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | dist y (z.2 + t • z.1) < δ} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_ball]
  rw [heq]
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const
theorem lowerSemicontinuous_tubeMass {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    LowerSemicontinuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (∫⁻ y_tm in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t_tb • z.1) δ), ‖f y_tm‖ₑ)) := by
  let F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z y ↦ ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t_tb • z.1) δ)).indicator (fun y ↦ ‖f y‖ₑ) y
  have hm (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : AEMeasurable (F z) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hf.enorm.indicator (measurableSet_tube _ _ _)
  have hl (y : EuclideanSpace ℝ (Fin n)) : LowerSemicontinuous (fun z ↦ F z y) := by
    change LowerSemicontinuous
      ({z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | y ∈ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t_tb • z.1) δ)}.indicator (fun _ ↦ ‖f y‖ₑ))
    exact (isOpen_tube_parameter_set δ y).lowerSemicontinuous_indicator bot_le
  have h := lowerSemicontinuous_lintegral_family F hm hl
  convert h using 1
  funext z
  exact (lintegral_indicator (measurableSet_tube _ _ _) _).symm
theorem lowerSemicontinuous_iSup_slices {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (F : P × X → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    LowerSemicontinuous (fun p ↦ ⨆ x : X, F (p, x)) := by
  have hs (x : X) : LowerSemicontinuous (fun p : P ↦ F (p, x)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  exact lowerSemicontinuous_iSup hs
theorem lowerSemicontinuous_sup_tubeMass {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    LowerSemicontinuous (fun v ↦ ⨆ x : EuclideanSpace ℝ (Fin n), (∫⁻ y_tm in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ), ‖f y_tm‖ₑ)) := by
  exact lowerSemicontinuous_iSup_slices (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (∫⁻ y_tm in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t_tb • z.1) δ), ‖f y_tm‖ₑ))
    (lowerSemicontinuous_tubeMass δ f hf)
theorem lowerSemicontinuous_volume_tube {n : ℕ} (δ : ℝ) :
    LowerSemicontinuous (fun v : EuclideanSpace ℝ (Fin n) ↦ volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t_tb • v) δ))) := by
  have h := (lowerSemicontinuous_tubeMass δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℂ))
    aestronglyMeasurable_const).comp
      (show Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (v, (0 : EuclideanSpace ℝ (Fin n)))) by fun_prop)
  simpa [Function.comp_def] using h
theorem measurable_kakeyaMaximal {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Measurable ((fun ω ↦ (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ), ‖f y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ)))) := by
  have heq : (fun ω ↦ (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ), ‖f y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ))) = fun v ↦
      (⨆ x : EuclideanSpace ℝ (Fin n), (∫⁻ y_tm in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ), ‖f y_tm‖ₑ)) / volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t_tb • v) δ)) := by
    funext v
    change (⨆ x : EuclideanSpace ℝ (Fin n), (∫⁻ y_tm in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ), ‖f y_tm‖ₑ) / volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • v) δ))) = _
    simp_rw [volume_tube_center_eq]
    exact (ENNReal.iSup_div _ _).symm
  rw [heq]
  exact (lowerSemicontinuous_sup_tubeMass δ f hf).measurable.div
    (lowerSemicontinuous_volume_tube δ).measurable
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
theorem line_ball_times_subset_interval {n : ℕ} {δ : ℝ} {ω x y : EuclideanSpace ℝ (Fin n)}
    (hω : ‖ω‖ = 1) :
    {t : ℝ | y ∈ Metric.ball (x + t • ω) δ} ⊆
      Set.Ioo (inner ℝ (y - x) ω - δ) (inner ℝ (y - x) ω + δ) := by
  intro t ht
  change y ∈ Metric.ball (x + t • ω) δ at ht
  have he : inner ℝ (y - (x + t • ω)) ω = inner ℝ (y - x) ω - t := by
    rw [show y - (x + t • ω) = (y - x) - t • ω by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
    ring
  have h := abs_real_inner_le_norm (y - (x + t • ω)) ω
  rw [he, hω, mul_one] at h
  have ha : |inner ℝ (y - x) ω - t| < δ := h.trans_lt (by
    simpa only [Metric.mem_ball, dist_eq_norm] using ht)
  obtain ⟨hleft, hright⟩ := abs_lt.mp ha
  exact ⟨by linarith, by linarith⟩
theorem line_ball_occupancy {n : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    {ω x : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    volume E * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) ≤
      ENNReal.ofReal (2 * δ) * volume (A ∩ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {z | z.1 ∈ E ∧ z.2 ∈ Metric.ball (x + z.1 • ω) δ}
  have hS : MeasurableSet S := by
    apply (hE.preimage measurable_fst).inter
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun t y ↦ S.indicator (fun _ ↦ 1) (t, y)
  have hF : Measurable (Function.uncurry F) := measurable_const.indicator hS
  have hfirst (t : ℝ) : (∫⁻ y, F t y) =
      E.indicator (fun _ ↦ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)) t := by
    by_cases ht : t ∈ E
    · have heq : F t = (Metric.ball (x + t • ω) δ).indicator (fun _ ↦ 1) := by
        funext y
        simp [F, S, Set.indicator, ht]
      rw [heq, lintegral_indicator measurableSet_ball]
      simp [ht, Measure.addHaar_ball_center]
    · have heq : F t = 0 := by funext y; simp [F, S, Set.indicator, ht]
      simp [heq, ht]
  have hsecond (y : EuclideanSpace ℝ (Fin n)) : (∫⁻ t, F t y) ≤
      (A ∩ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y := by
    by_cases hy : y ∈ A ∩ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)
    · rw [Set.indicator_of_mem hy]
      calc
        (∫⁻ t, F t y) ≤ ∫⁻ t, (Set.Ioo (inner ℝ (y - x) ω - δ)
            (inner ℝ (y - x) ω + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
          apply lintegral_mono
          intro t
          by_cases ht : (t, y) ∈ S
          · have hi := line_ball_times_subset_interval hω ht.2
            simp [F, ht, hi]
          · simp [F, ht]
        _ = ENNReal.ofReal (2 * δ) := by
          rw [lintegral_indicator measurableSet_Ioo]
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
            Real.volume_Ioo]
          congr 1
          ring
    · have heq : (fun t ↦ F t y) = 0 := by
        funext t
        have ht : (t, y) ∉ S := by
          intro ht
          exact hy ⟨hthick t ht.1 ht.2, mem_tube_iff.mpr ⟨t, hEI ht.1, ht.2⟩⟩
        simp [F, ht]
      rw [heq, Set.indicator_of_notMem hy]
      change (∫⁻ t : ℝ, (0 : ℝ≥0∞)) ≤ 0
      simp
  calc
    volume E * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) = ∫⁻ t, ∫⁻ y, F t y := by
      simp_rw [hfirst]
      rw [lintegral_indicator hE]
      simp [mul_comm]
    _ = ∫⁻ y, ∫⁻ t, F t y := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ y, (A ∩ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y :=
      lintegral_mono hsecond
    _ = _ := by rw [lintegral_indicator (hA.inter (measurableSet_tube _ _ _))]; simp
theorem lineOccupancyConstant_pos (n : ℕ) : 0 < (1 / 2 ^ (n + 2) : ℝ) := by
  positivity
theorem scaled_occupancy_average_le {e b t a d c : ℝ≥0∞}
    (ht : t ≠ 0) (ht' : t ≠ ∞) (hd : d ≠ 0) (hd' : d ≠ ∞)
    (hocc : e * b ≤ d * a) (hscale : d * c * t ≤ b) : c * e ≤ a / t := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht')).mpr
  apply (ENNReal.mul_le_mul_iff_right hd hd').mp
  calc
    d * (c * e * t) = e * (d * c * t) := by ring
    _ ≤ e * b := mul_le_mul' le_rfl hscale
    _ ≤ d * a := hocc
theorem lineOccupancyConstant_volume_bound {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (2 * δ) * ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) := by
  have hvol : volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) ≤ ENNReal.ofReal
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * δ ^ (n - 1)) := by
    calc
      _ = ENNReal.ofReal (volume.real ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ))) :=
        (ENNReal.ofReal_toReal (volume_tube_lt_top _ _ _).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (volume_tube_real_upper hn hδ hδone hω x)
  have hpow : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 * δ) * (1 / 2 ^ (n + 2) : ℝ) *
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * δ ^ (n - 1)) =
      δ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hpow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (2 * δ) * ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * ENNReal.ofReal
        ((2 ^ (n + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * δ ^ (n - 1)) := by gcongr
    _ = ENNReal.ofReal (δ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * δ),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (lineOccupancyConstant_pos n).le), heq]
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ) := by
      rw [Measure.addHaar_ball_of_pos volume _ hδ]
      simp only [finrank_euclideanSpace_fin]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact ENNReal.ofReal_toReal measure_ball_lt_top.ne
theorem kakeya_indicator_ge_line_measure {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    {ω x : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * volume E ≤
      (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ), ‖(A.indicator (fun _ ↦ (1 : ℂ))) y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ)) := by
  have h := scaled_occupancy_average_le
    (volume_tube_pos hδ ω x).ne' (volume_tube_lt_top δ ω x).ne
    (by positivity : ENNReal.ofReal (2 * δ) ≠ 0) ENNReal.ofReal_ne_top
    (line_ball_occupancy hδ hω hE hEI hA hthick)
    (lineOccupancyConstant_volume_bound hn hδ hδone hω x)
  have hmass : (∫⁻ y in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ), ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
      volume (A ∩ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) := by
    have heq : (fun y ↦ ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [heq, lintegral_indicator hA]
    simp [Measure.restrict_apply hA]
  calc
    _ ≤ volume (A ∩ (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) / volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) := h
    _ = (∫⁻ y in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ), ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ)) := by rw [hmass]
    _ ≤ _ := le_iSup (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∫⁻ y in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ), ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume ((⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t_tb • ω) δ))) x
end
end
section
open _root_.MeasureTheory Filter
open scoped ENNReal
noncomputable section
theorem ae_sphereMeasure_norm (n : ℕ) :
    ∀ᵐ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val), ‖ω‖ = 1 := by
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
theorem dyadicRadius_pos (k : ℕ) : 0 < ((1 / 2 : ℝ) ^ k) := by positivity
theorem dyadicRadius_le_one (k : ℕ) : ((1 / 2 : ℝ) ^ k) ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
theorem isOpen_dyadicCoverSet {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen ((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc))) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
theorem isOpen_dyadicExpandedSet {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen ((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
theorem ball_subset_dyadicExpandedSet {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
    (k : ℕ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc))) :
    Metric.ball y (((1 / 2 : ℝ) ^ k)) ⊆ (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k))) := by
  obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.mp hy
  intro z hz
  apply Set.mem_iUnion₂.mpr
  refine ⟨j, hj, ?_⟩
  have hzy : dist z y < ((1 / 2 : ℝ) ^ k) := hz
  have hyj : dist y (x j) < r j := hy
  have htriangle := dist_triangle z y (x j)
  have hrad := hj.2
  have hpos := dyadicRadius_pos k
  change dist z (x j) < 3 * ((1 / 2 : ℝ) ^ k)
  linarith
theorem ball_union_subset_dyadicCoverSet {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) : (⋃ j, Metric.ball (x j) (r j)) ⊆ ⋃ k, (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)) := by
  intro y hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  have hjpos : 0 < r j := lt_of_le_of_lt dist_nonneg (show dist y (x j) < r j from hj)
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near_of_lt_one hjpos (hr j)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨j, ⟨hklo, hkhi⟩, hj⟩⟩
theorem measurableSet_dyadicLineTimes {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
    (ω a : EuclideanSpace ℝ (Fin n)) (k : ℕ) : MeasurableSet ((Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := by
  exact measurableSet_Icc.inter ((isOpen_dyadicCoverSet x r k).preimage
    (continuous_const.add (continuous_id.smul continuous_const))).measurableSet
theorem unit_line_injective {n : ℕ} {ω a : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1) :
    Function.Injective (fun t : ℝ ↦ a + t • ω) := by
  intro t u h
  have heq : t • ω = u • ω := add_left_cancel h
  have hz : ‖(t - u) • ω‖ = 0 := by rw [sub_smul, heq, sub_self, norm_zero]
  rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_eq_zero] at hz
  exact sub_eq_zero.mp hz
theorem one_le_sum_dyadicLineTimes {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (EuclideanSpace ℝ (Fin n))} (hZ : Z.Countable) {ω a : EuclideanSpace ℝ (Fin n)}
    (hω : ‖ω‖ = 1) (hcover : {y_us | ∃ t_us ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y_us = a + t_us • ω} ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    (1 : ℝ≥0∞) ≤ ∑' k, volume ((Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := by
  let P : Set ℝ := (fun t : ℝ ↦ a + t • ω) ⁻¹' Z
  have hP : volume P = 0 := (hZ.preimage (unit_line_injective hω)).measure_zero volume
  have hinc : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ P ∪ ⋃ k, (Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc))) := by
    intro t ht
    have hseg : a + t • ω ∈ {y_us | ∃ t_us ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y_us = a + t_us • ω} := ⟨t, ht, rfl⟩
    rcases hcover hseg with hz | hb
    · exact Or.inl hz
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ball_union_subset_dyadicCoverSet x r hr hb)
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, ht, hk⟩)
  calc
    (1 : ℝ≥0∞) = volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by rw [Real.volume_Icc]; norm_num
    _ ≤ volume (P ∪ ⋃ k, (Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := measure_mono hinc
    _ ≤ volume P + volume (⋃ k, (Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := measure_union_le _ _
    _ ≤ volume P + ∑' k, volume ((Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := add_le_add le_rfl (measure_iUnion_le _)
    _ = ∑' k, volume ((Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := by rw [hP, zero_add]
theorem dyadic_occupancy_sum_lower {n : ℕ} (hn : 1 ≤ n) (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (EuclideanSpace ℝ (Fin n))} (hZ : Z.Countable) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : (∀ ω_ik : EuclideanSpace ℝ (Fin _), ‖ω_ik‖ = 1 → ∃ x_ik, {y_us | ∃ t_us ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y_us = x_ik + t_us • ω_ik} ⊆ F)) (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j))
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1) :
    ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) ≤ ∑' k,
      (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k))), ‖(((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))).indicator (fun _ ↦ (1 : ℂ))) y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k)))) := by
  obtain ⟨a, ha⟩ := hF ω hω
  have hsum := one_le_sum_dyadicLineTimes x r hr hZ hω (ha.trans hcover)
  calc
    ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) = ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * ∑' k, volume ((Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := mul_le_mul' le_rfl hsum
    _ = ∑' k, ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * volume ((Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t_lt : ℝ ↦ a + t_lt • ω) ⁻¹' (⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (r j_dc)))) := (ENNReal.tsum_mul_left).symm
    _ ≤ ∑' k, (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k))), ‖(((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))).indicator (fun _ ↦ (1 : ℂ))) y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k)))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply kakeya_indicator_ge_line_measure hn (dyadicRadius_pos k) (dyadicRadius_le_one k) hω
        (measurableSet_dyadicLineTimes x r ω a k) (fun _ h ↦ h.1)
        (isOpen_dyadicExpandedSet x r k).measurableSet
      intro t ht
      exact ball_subset_dyadicExpandedSet x r k ht.2
theorem dyadic_occupancy_integral_lower {n : ℕ} (hn : 1 ≤ n) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : ℕ → ℝ) (hr : ∀ j, r j ≤ 1) {Z : Set (EuclideanSpace ℝ (Fin n))} (hZ : Z.Countable)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : (∀ ω_ik : EuclideanSpace ℝ (Fin _), ‖ω_ik‖ = 1 → ∃ x_ik, {y_us | ∃ t_us ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y_us = x_ik + t_us • ω_ik} ⊆ F))
    (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ≤
      ∑' k, ∫⁻ ω, (fun f ω ↦ (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k))), ‖f y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k)))))
        (((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))).indicator (fun _ ↦ (1 : ℂ))) ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) := by
  have hm (k : ℕ) : Measurable ((fun f ω ↦ (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k))), ‖f y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k)))))
      (((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))).indicator (fun _ ↦ (1 : ℂ)))) :=
    measurable_kakeyaMaximal _ _ ((measurable_const.indicator
      (isOpen_dyadicExpandedSet x r k).measurableSet).aestronglyMeasurable)
  calc
    _ = ∫⁻ _ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) :=
      (lintegral_const _).symm
    _ ≤ ∫⁻ ω, ∑' k, (fun f ω ↦ (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k))), ‖f y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k)))))
        (((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))).indicator (fun _ ↦ (1 : ℂ))) ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) := by
      apply lintegral_mono_ae
      filter_upwards [ae_sphereMeasure_norm n] with ω hω
      exact dyadic_occupancy_sum_lower hn x r hr hZ hF hcover hω
    _ = _ := lintegral_tsum (fun k ↦ (hm k).aemeasurable)
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
theorem dyadic_ball_volume_scale {n : ℕ} {s δ r : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hr : δ / 2 < r) :
    (3 * δ) ^ n ≤ (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
  have hrpos : 0 < r := lt_trans (by positivity) hr
  have hsplit : δ ^ n = δ ^ ((n : ℝ) - s) * δ ^ s := by
    rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_natCast]
  have hpow : δ ^ s ≤ (2 * r) ^ s :=
    Real.rpow_le_rpow hδ.le (by linarith) hs.le
  calc
    (3 * δ) ^ n = 3 ^ n * (δ ^ ((n : ℝ) - s) * δ ^ s) := by rw [mul_pow, hsplit]
    _ ≤ 3 ^ n * (δ ^ ((n : ℝ) - s) * (2 * r) ^ s) := by gcongr
    _ = (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
      rw [Real.mul_rpow (by norm_num) hrpos.le]
      ring
theorem volume_dyadicExpandedSet_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ) (k : ℕ) :
    volume ((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))) ≤
      (ENNReal.ofReal (3 ^ n * 2 ^ s * ((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) := by
  have hd := dyadicRadius_pos k
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s * ((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hterm (j : ℕ) : volume (⋃ _ : j ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)},
      Metric.ball (x j) (3 * ((1 / 2 : ℝ) ^ k))) ≤ B * ENNReal.ofReal (r j) ^ s := by
    by_cases hj : j ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}
    · have hjlo : ((1 / 2 : ℝ) ^ k) / 2 < r j := by
        simpa only [pow_succ, mul_one_div] using hj.1
      have hjpos : 0 < r j := lt_trans (by exact div_pos (dyadicRadius_pos k) (by norm_num)) hjlo
      have hb : volume (Metric.ball (x j) (3 * ((1 / 2 : ℝ) ^ k))) ≤ B * ENNReal.ofReal (r j) ^ s := by
        rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 3 * ((1 / 2 : ℝ) ^ k))]
        simp only [finrank_euclideanSpace_fin]
        rw [ENNReal.ofReal_rpow_of_nonneg hjpos.le hs.le]
        calc
          _ ≤ ENNReal.ofReal ((3 ^ n * 2 ^ s * ((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) - s)) * r j ^ s) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (dyadic_ball_volume_scale hs (dyadicRadius_pos k) hjlo)) le_rfl
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity)]
            dsimp only [B]
            ring
      simp only [hj, Set.iUnion_true]; exact hb
    · simp only [hj, Set.iUnion_false, measure_empty]; exact zero_le
  calc
    volume ((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))) ≤ ∑' j, volume (⋃ _ : j ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)},
        Metric.ball (x j) (3 * ((1 / 2 : ℝ) ^ k))) := measure_iUnion_le _
    _ ≤ ∑' j, B * ENNReal.ofReal (r j) ^ s := ENNReal.tsum_le_tsum hterm
    _ = B * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) := ENNReal.tsum_mul_left
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
theorem dyadic_rpow_sum_lt_top {η : ℝ} (hη : 0 < η) :
    (∑' k, ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ η)) < ∞ := by
  have heq (k : ℕ) : ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ η) =
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ η)) ^ k := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num), ENNReal.ofReal_pow (by positivity)]
  simp_rw [heq]
  apply tsum_geometric_lt_top.mpr
  apply ENNReal.ofReal_lt_one.mpr
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hη
theorem cover_loss_scale_identity {n : ℕ} (hn : 0 < n) {s δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (δ ^ (-( (n : ℝ) - s) / (2 * n))) *
        (ENNReal.ofReal (δ ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ)) =
      ENNReal.ofReal (δ ^ (((n : ℝ) - s) / (2 * n))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
  congr 2
  field_simp
  ring
theorem maximal_implies_cover_sum_bound {n : ℕ} (hK : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → volume A ≠ ∞ → (∫⁻ ω, (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ), ‖(A.indicator (fun _ ↦ (1 : ℂ))) y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤ ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^ (1 - 1 / (n : ℝ)))
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    ∃ D : ℝ≥0∞, D < ∞ ∧ ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ), (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) < ∞ →
      (∑' k, ∫⁻ ω, (fun f ω ↦ (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k))), ‖f y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k)))))
        (((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))).indicator (fun _ ↦ (1 : ℂ))) ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
          D * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) ^ (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 ≤ 1 / (n : ℝ) := by positivity
  have hH : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact sub_nonneg.mpr ((div_le_one hnpos).mpr this)
  let η : ℝ := ((n : ℝ) - s) / (2 * n)
  have hη : 0 < η := div_pos (sub_pos.mpr hsn) (by positivity)
  obtain ⟨C, hC, hbound⟩ := hK η hη
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let H : ℝ≥0∞ := ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^ (1 - 1 / (n : ℝ))
  let D₀ : ℝ≥0∞ := ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H
  let G : ℝ≥0∞ := ∑' k, ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ η)
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hHfin : H < ∞ := ENNReal.rpow_lt_top_of_nonneg hH (measure_ne_top _ _)
  have hD₀ : D₀ < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hq hB.ne)) hHfin
  have hG : G < ∞ := dyadic_rpow_sum_lt_top hη
  refine ⟨D₀ * G, ENNReal.mul_lt_top hD₀ hG, ?_⟩
  intro x r hcost
  have hvol (k : ℕ) : volume ((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))) ≤
      (B * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s)) * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) - s)) := by
    have h := volume_dyadicExpandedSet_le hs x r k
    rw [ENNReal.ofReal_mul (by positivity)] at h
    convert h using 1 ; dsimp only [B] ; ring
  have hterm (k : ℕ) :
      (∫⁻ ω, (fun f ω ↦ (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k))), ‖f y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) (((1 / 2 : ℝ) ^ k)))))
        (((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))).indicator (fun _ ↦ (1 : ℂ))) ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
          D₀ * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ η) * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) ^ (1 / (n : ℝ)) := by
    have hδ := dyadicRadius_pos k
    have hAfin : volume ((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))) ≠ ∞ :=
      (lt_of_le_of_lt (hvol k) (ENNReal.mul_lt_top (ENNReal.mul_lt_top hB hcost) ENNReal.ofReal_lt_top)).ne
    have hbase := hbound (((1 / 2 : ℝ) ^ k)) hδ (dyadicRadius_le_one k)
      ((⋃ j_dc ∈ {j_di | ((1 / 2 : ℝ) ^ (k + 1)) < r j_di ∧ r j_di ≤ ((1 / 2 : ℝ) ^ k)}, Metric.ball (x j_dc) (3 * ((1 / 2 : ℝ) ^ k)))) (isOpen_dyadicExpandedSet x r k).measurableSet hAfin
    have hpow := ENNReal.rpow_le_rpow (hvol k) hq
    calc
      _ ≤ ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ k) ^ (-η)) *
          (((B * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s)) * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) - s))) ^
            (1 / (n : ℝ))) * H :=
        hbase.trans (mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl)
      _ = (ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H) *
          (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ (-η)) *
            (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ))) *
          (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) ^ (1 / (n : ℝ)) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ hq,
          ENNReal.mul_rpow_of_nonneg _ _ hq]
        ring
      _ = _ := by
        have hid := cover_loss_scale_identity (show 0 < n by omega) (s := s) hδ
        have heta : -η = -((n : ℝ) - s) / (2 * n) := by dsimp [η]; ring
        rw [heta, hid]
  calc
    _ ≤ ∑' k, D₀ * ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ η) * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) ^ (1 / (n : ℝ)) :=
      ENNReal.tsum_le_tsum hterm
    _ = (D₀ * G) * (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) ^ (1 / (n : ℝ)) := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
end
end
section
open _root_.MeasureTheory Metric
open scoped ENNReal
noncomputable section
theorem nonempty_ediam_rpow {E : Type*} [EMetricSpace E] {s : ℝ} (hs : 0 < s) (T : Set E) :
    (⨆ _ : T.Nonempty, ediam T ^ s) = ediam T ^ s := by
  by_cases hT : T.Nonempty
  · simp [hT]
  · simp [Set.not_nonempty_iff_eq_empty.mp hT, hs]
theorem hausdorff_null_small_set_cover {E : Type*} [EMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) {F : Set E}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℕ → Set E, F ⊆ ⋃ j, T j ∧ (∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)) ∧
      (∑' j, ediam (T j) ^ s) < ε := by
  have hbound : (⨅ (T : ℕ → Set E) (_ : F ⊆ ⋃ j, T j)
      (_ : ∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)), ∑' j, ⨆ _ : (T j).Nonempty, ediam (T j) ^ s) ≤
      Measure.hausdorffMeasure s F := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le (1 / 2 : ℝ≥0∞)
      (le_iSup_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) le_rfl)
  have hlt := hbound.trans_lt (hF ▸ hε)
  obtain ⟨T, hcover, hdiam, hcost⟩ := (by simpa only [iInf_lt_iff] using hlt)
  refine ⟨T, hcover, hdiam, ?_⟩
  simpa only [nonempty_ediam_rpow hs] using hcost
theorem hausdorff_null_ball_cover {n : ℕ} {s : ℝ} (hs : 0 < s) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ) (Z : Set (EuclideanSpace ℝ (Fin n))),
      Z.Countable ∧ F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
      (∑' j, ENNReal.ofReal (r j) ^ s) ≤ (2 : ℝ≥0∞) ^ s * ε := by
  classical
  obtain ⟨T, hcover, hdiam, hcost⟩ := hausdorff_null_small_set_cover hs hF hε
  have hfin (j : ℕ) : ediam (T j) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hdiam j)
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ if h : (T j).Nonempty then h.choose else 0
  let r : ℕ → ℝ := fun j ↦ 2 * (ediam (T j)).toReal
  let Z : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j, if ediam (T j) = 0 then T j else ∅
  have hZ : Z.Countable := by
    apply Set.countable_iUnion
    intro j
    by_cases hj : ediam (T j) = 0
    · simpa only [ite_eq_left hj] using (ediam_eq_zero_iff.mp hj).countable
    · simp [hj]
  refine ⟨x, r, Z, hZ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hy)
    by_cases hzero : ediam (T j) = 0
    · left
      exact Set.mem_iUnion.mpr ⟨j, by simpa [hzero] using hj⟩
    · right
      have hT : (T j).Nonempty := ⟨y, hj⟩
      have hx : x j ∈ T j := by simpa only [x, dif_pos hT] using hT.choose_spec
      have hdpos : 0 < (ediam (T j)).toReal := ENNReal.toReal_pos hzero (hfin j)
      have hd := ENNReal.toReal_mono (hfin j) (edist_le_ediam_of_mem hj hx)
      have hdist : dist y (x j) ≤ (ediam (T j)).toReal := by
        simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hd
      exact Set.mem_iUnion.mpr ⟨j, by change dist y (x j) < 2 * (ediam (T j)).toReal; linarith⟩
  · intro j
    have h := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) (hdiam j)
    norm_num at h
    exact ⟨by positivity, by dsimp [r]; linarith⟩
  · have heq (j : ℕ) : ENNReal.ofReal (r j) ^ s = (2 : ℝ≥0∞) ^ s * ediam (T j) ^ s := by
      dsimp only [r]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal (hfin j), ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    simp_rw [heq]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hcost.le
end
end
section
open _root_.MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
end
end
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
end
end
section
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
theorem sphereMeasure_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ := by
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hcap := packetCap_real_lower hn (δ := 1) zero_lt_one le_rfl hv
  simp only [one_pow, mul_one] at hcap
  have hreal : 0 < (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)).real ({ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ 1 / 32}) :=
    (packetCap_lower_coefficient_pos hn).trans_le hcap
  have hpos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ({ω_pc | ‖ω_pc‖ = 1 ∧ ‖ω_pc - v‖ ≤ 1 / 32}) := (ENNReal.toReal_pos_iff.mp hreal).1
  exact hpos.trans_le (measure_mono (Set.subset_univ _))
theorem maximal_implies_hausdorffMeasure_ne_zero {n : ℕ} (hK : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → volume A ≠ ∞ → (∫⁻ ω, (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ), ‖(A.indicator (fun _ ↦ (1 : ℂ))) y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤ ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^ (1 - 1 / (n : ℝ)))
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : (∀ ω_ik : EuclideanSpace ℝ (Fin _), ‖ω_ik‖ = 1 → ∃ x_ik, {y_us | ∃ t_us ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y_us = x_ik + t_us • ω_ik} ⊆ F)) :
    Measure.hausdorffMeasure s F ≠ 0 := by
  intro hnull
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 / (n : ℝ) := by positivity
  obtain ⟨D, hD, hbound⟩ := maximal_implies_cover_sum_bound hK hn hs hsn
  let A : ℝ≥0∞ := (2 : ℝ≥0∞) ^ s
  have hA : A < ∞ := ENNReal.rpow_lt_top_of_nonneg hs.le (by norm_num)
  have hsmall (m : ℕ) :
      ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ≤
        D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)) := by
    have hε : 0 < (1 / 2 : ℝ≥0∞) ^ m := pos_iff_ne_zero.mpr (pow_ne_zero m (by norm_num))
    obtain ⟨x, r, Z, hZ, hcover, hr, hcost⟩ := hausdorff_null_ball_cover hs hnull hε
    have hcostfin : (∑' j_bc, ENNReal.ofReal (r j_bc) ^ s) < ∞ :=
      lt_of_le_of_lt hcost (ENNReal.mul_lt_top hA (by finiteness))
    have hlo := dyadic_occupancy_integral_lower (show 1 ≤ n by omega) x r
      (fun j ↦ (hr j).2) hZ hF hcover
    exact hlo.trans ((hbound x r hcostfin).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hcost hq.le)))
  have hgeo : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have harg : Tendsto (fun m : ℕ ↦ A * (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hgeo (Or.inr hA.ne)
  have hlim : Tendsto (fun m : ℕ ↦ D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hD.ne hq).comp harg
  have hzero : ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hsmall)
  have hpositive : 0 < ENNReal.ofReal ((1 / 2 ^ (n + 2) : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (lineOccupancyConstant_pos n)).ne'
      (sphereMeasure_univ_pos (show 1 ≤ n by omega)).ne'
  exact hpositive.not_ge hzero
theorem indicator_bound_implies_dimH {n : ℕ} (hK : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → volume A ≠ ∞ → (∫⁻ ω, (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ), ‖(A.indicator (fun _ ↦ (1 : ℂ))) y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤ ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^ (1 - 1 / (n : ℝ))) (hn : 2 ≤ n)
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hF : ∀ ω : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 → ∃ x, {y | ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y = x + t • ω} ⊆ F) :
    dimH F = n := by
  apply le_antisymm
  · calc
      dimH F ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := dimH_mono (Set.subset_univ F)
      _ = n := by rw [Real.dimH_univ_eq_finrank]; simp only [finrank_euclideanSpace_fin]
  · apply ENNReal.le_of_forall_nnreal_lt
    intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hdpos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
      have hdn : (d : ℝ) < n := by exact_mod_cast hd
      exact le_dimH_of_hausdorffMeasure_ne_zero
        (maximal_implies_hausdorffMeasure_ne_zero hK hn hdpos hdn hF)
end
end

theorem main : H1 → H2 → type_of% @Kakeya.kakeya_set_conjecture := by
  intro h1 h2 n hn S hS
  rcases Nat.lt_or_ge n 2 with hlt | h2n
  · obtain rfl : n = 1 := by omega
    apply le_antisymm
    · simpa [Real.dimH_univ_eq_finrank] using dimH_mono (Set.subset_univ S)
    · obtain ⟨a, ha⟩ := hS (EuclideanSpace.single 0 (1 : ℝ)) (by simp)
      have hne : a ≠ a + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        intro h
        have h0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
          simpa using h.symm
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h0
        simp at this
      have hseg := Real.dimH_segment hne
      rw [← affineSegment_eq_segment] at hseg
      calc ((1 : ℕ) : ℝ≥0∞)
          = dimH (affineSegment ℝ a (a + EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
            rw [hseg]; simp
        _ ≤ dimH S := dimH_mono ha
  · have hK : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → volume A ≠ ∞ → (∫⁻ ω, (⨆ x_km, (∫⁻ y_km in (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ), ‖(A.indicator (fun _ ↦ (1 : ℂ))) y_km‖ₑ) / volume (⋃ t_tb ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x_km + t_tb • ω) δ)) ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤ ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^ (1 - 1 / (n : ℝ)) := by
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · obtain rfl : n = 2 := by omega
        intro η hη
        obtain ⟨C, hC, hb⟩ := h1 η hη
        refine ⟨C, hC, fun δ hδ hδ1 A hA hAf => ?_⟩
        convert hb δ hδ hδ1 A hA hAf using 4 <;> norm_num
      · exact h2 n h3
    refine indicator_bound_implies_dimH hK h2n S ?_
    intro ω hω
    obtain ⟨a, ha⟩ := hS ω hω
    refine ⟨a + (1 / 2 : ℝ) • ω, ?_⟩
    rintro y ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply ha
    refine ⟨t + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
    module

end OMA.R_Kakeya_kakeya_set_conjecture_R4
