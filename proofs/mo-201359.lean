import OMAStatements.S_mo_201359
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace N0

abbrev Plane := OMA.S_mo_201359.Plane

noncomputable def mkP (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def px (p : Plane) : ℝ := p.ofLp 0
def py (p : Plane) : ℝ := p.ofLp 1

@[simp] lemma Q16 (x y : ℝ) : px (mkP x y) = x := rfl
@[simp] lemma Q18 (x y : ℝ) : py (mkP x y) = y := rfl

lemma Q15 (p : Plane) : mkP (px p) (py p) = p := by
  ext i
  fin_cases i <;> rfl

lemma Q1 {p q : Plane} (hx : px p = px q) (hy : py p = py q) : p = q := by
  rw [← Q15 p, ← Q15 q, hx, hy]

@[simp] lemma Q19 (p q : Plane) : px (p + q) = px p + px q := rfl
@[simp] lemma Q28 (p q : Plane) : py (p + q) = py p + py q := rfl
@[simp] lemma Q52 (p q : Plane) : px (p - q) = px p - px q := rfl
@[simp] lemma Q63 (p q : Plane) : py (p - q) = py p - py q := rfl
@[simp] lemma Q79 (p : Plane) : px (-p) = -px p := rfl
@[simp] lemma Q80 (p : Plane) : py (-p) = -py p := rfl
@[simp] lemma Q8 (c : ℝ) (p : Plane) : px (c • p) = c * px p := rfl
@[simp] lemma Q11 (c : ℝ) (p : Plane) : py (c • p) = c * py p := rfl
@[simp] lemma Q77 : px (0 : Plane) = 0 := rfl
@[simp] lemma Q78 : py (0 : Plane) = 0 := rfl

lemma Q4 (u v : Plane) : inner ℝ u v = px u * px v + py u * py v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, px, py, mul_comm]

lemma Q13 (u : Plane) : ‖u‖ ^ 2 = px u ^ 2 + py u ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [px, py]

lemma Q39 (u v : Plane) : dist u v ^ 2 = (px u - px v) ^ 2 + (py u - py v) ^ 2 := by
  rw [dist_eq_norm, Q13]
  rfl

lemma Q10 {u v : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : (px u - px v) ^ 2 + (py u - py v) ^ 2 ≤ r ^ 2) : dist u v ≤ r := by
  have h1 : dist u v ^ 2 ≤ r ^ 2 := by rwa [Q39]
  nlinarith [dist_nonneg (x := u) (y := v)]

lemma Q36 (u : Plane) : |px u| ≤ ‖u‖ := by
  have h := Q13 u
  have h2 : px u ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg (py u)]
  nlinarith [abs_nonneg (px u), norm_nonneg u, sq_abs (px u)]

lemma Q55 (u : Plane) : |py u| ≤ ‖u‖ := by
  have h := Q13 u
  have h2 : py u ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [sq_nonneg (px u)]
  nlinarith [abs_nonneg (py u), norm_nonneg u, sq_abs (py u)]

lemma Q14 : Continuous px := by
  have h : px = fun p : Plane => (WithLp.equiv 2 (Fin 2 → ℝ) p) 0 := rfl
  rw [h]
  exact (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))

lemma Q24 : Continuous py := by
  have h : py = fun p : Plane => (WithLp.equiv 2 (Fin 2 → ℝ) p) 1 := rfl
  rw [h]
  exact (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))

lemma Q37 (u : Plane) : Continuous (fun x : Plane => inner ℝ u x) := by
  have h : (fun x : Plane => inner ℝ u x) = fun x => px u * px x + py u * py x := by
    ext x; exact Q4 u x
  rw [h]
  exact (continuous_const.mul Q14).add (continuous_const.mul Q24)

lemma Q47 : Module.finrank ℝ Plane = 2 := by
  simp [Plane]

lemma Q5 {C : Set Plane} (hC : MeasurableSet C) (u : Plane) (t : ℝ) :
    MeasurableSet (OMA.S_mo_201359.side C u t) :=
  hC.inter (isClosed_le (Q37 u) continuous_const).measurableSet

lemma Q21 {C : Set Plane} (hC : MeasurableSet C) (u : Plane) (t : ℝ) :
    MeasurableSet (OMA.S_mo_201359.opposite C u t) :=
  hC.inter (isClosed_le continuous_const (Q37 u)).measurableSet

/-! ### Measure-preserving equivalence `Plane ≃ᵐ ℝ × ℝ` and Tonelli region formulas -/

noncomputable def Q40 : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

@[simp] lemma Q75 (p : Plane) : Q40 p = (px p, py p) := rfl

lemma Q41 :
    MeasurePreserving Q40 (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

lemma Q34 (S : Set (ℝ × ℝ)) :
    (volume : Measure Plane) (Q40 ⁻¹' S) = volume S :=
  Q41.measure_preimage_equiv S

lemma Q20 (a b : ℝ) (hab : a ≤ b) (lo hi : ℝ → ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi) (hle : ∀ x ∈ Icc a b, lo x ≤ hi x) :
    (volume : Measure Plane)
      {p : Plane | a ≤ px p ∧ px p ≤ b ∧ lo (px p) ≤ py p ∧ py p ≤ hi (px p)} =
    ENNReal.ofReal (∫ x in a..b, (hi x - lo x)) := by
  let S : Set (ℝ × ℝ) := {z | a ≤ z.1 ∧ z.1 ≤ b ∧ lo z.1 ≤ z.2 ∧ z.2 ≤ hi z.1}
  have hpre : {p : Plane | a ≤ px p ∧ px p ≤ b ∧ lo (px p) ≤ py p ∧ py p ≤ hi (px p)} =
      Q40 ⁻¹' S := rfl
  rw [hpre, Q34]
  have v46 : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × ℝ | a ≤ z.1} := (isClosed_le continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ b} := (isClosed_le continuous_fst continuous_const).measurableSet
    have h3 : MeasurableSet {z : ℝ × ℝ | lo z.1 ≤ z.2} :=
      (isClosed_le (hlo.comp continuous_fst) continuous_snd).measurableSet
    have h4 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ hi z.1} :=
      (isClosed_le continuous_snd (hhi.comp continuous_fst)).measurableSet
    exact h1.inter (h2.inter (h3.inter h4))
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl]
  rw [Measure.prod_apply v46]
  have hsec : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' S) =
      if x ∈ Icc a b then ENNReal.ofReal (hi x - lo x) else 0 := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [if_pos hx]
      have hset : Prod.mk x ⁻¹' S = Icc (lo x) (hi x) := by
        ext y; simp [S, hx.1, hx.2]
      rw [hset, Real.volume_Icc]
    · rw [if_neg hx]
      have hset : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro h; exact hx ⟨h.1, h.2.1⟩
      rw [hset, measure_empty]
  simp_rw [hsec]
  have h1 : ∫⁻ x, (if x ∈ Icc a b then ENNReal.ofReal (hi x - lo x) else 0) ∂volume =
      ∫⁻ x in Icc a b, ENNReal.ofReal (hi x - lo x) ∂volume := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]
  rw [h1]
  have hint : IntegrableOn (fun x => hi x - lo x) (Icc a b) volume :=
    (hhi.sub hlo).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => sub_nonneg.mpr (hle x hx))]
  congr 1
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma Q27 (a b : ℝ) (hab : a ≤ b) (lo hi : ℝ → ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi) (hle : ∀ y ∈ Icc a b, lo y ≤ hi y) :
    (volume : Measure Plane)
      {p : Plane | a ≤ py p ∧ py p ≤ b ∧ lo (py p) ≤ px p ∧ px p ≤ hi (py p)} =
    ENNReal.ofReal (∫ y in a..b, (hi y - lo y)) := by
  let S : Set (ℝ × ℝ) := {z | a ≤ z.2 ∧ z.2 ≤ b ∧ lo z.2 ≤ z.1 ∧ z.1 ≤ hi z.2}
  have hpre : {p : Plane | a ≤ py p ∧ py p ≤ b ∧ lo (py p) ≤ px p ∧ px p ≤ hi (py p)} =
      Q40 ⁻¹' S := rfl
  rw [hpre, Q34]
  have v46 : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × ℝ | a ≤ z.2} := (isClosed_le continuous_const continuous_snd).measurableSet
    have h2 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ b} := (isClosed_le continuous_snd continuous_const).measurableSet
    have h3 : MeasurableSet {z : ℝ × ℝ | lo z.2 ≤ z.1} :=
      (isClosed_le (hlo.comp continuous_snd) continuous_fst).measurableSet
    have h4 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ hi z.2} :=
      (isClosed_le continuous_fst (hhi.comp continuous_snd)).measurableSet
    exact h1.inter (h2.inter (h3.inter h4))
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl]
  rw [Measure.prod_apply_symm v46]
  have hsec : ∀ y : ℝ, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' S) =
      if y ∈ Icc a b then ENNReal.ofReal (hi y - lo y) else 0 := by
    intro y
    by_cases hy : y ∈ Icc a b
    · rw [if_pos hy]
      have hset : (fun x => (x, y)) ⁻¹' S = Icc (lo y) (hi y) := by
        ext x; simp [S, hy.1, hy.2]
      rw [hset, Real.volume_Icc]
    · rw [if_neg hy]
      have hset : (fun x => (x, y)) ⁻¹' S = ∅ := by
        ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro h; exact hy ⟨h.1, h.2.1⟩
      rw [hset, measure_empty]
  simp_rw [hsec]
  have h1 : ∫⁻ y, (if y ∈ Icc a b then ENNReal.ofReal (hi y - lo y) else 0) ∂volume =
      ∫⁻ y in Icc a b, ENNReal.ofReal (hi y - lo y) ∂volume := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext y; by_cases hy : y ∈ Icc a b <;> simp [hy]
  rw [h1]
  have hint : IntegrableOn (fun y => hi y - lo y) (Icc a b) volume :=
    (hhi.sub hlo).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => sub_nonneg.mpr (hle y hy))]
  congr 1
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma Q56 (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (volume : Measure Plane)
      {p : Plane | a ≤ px p ∧ px p ≤ b ∧ c ≤ py p ∧ py p ≤ d} =
    ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Q20 a b hab (fun _ => c) (fun _ => d) continuous_const continuous_const
    (fun _ _ => hcd)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]

lemma Q9 (a b c d : ℝ) :
    ∫ x in a..b, (c * x + d) = c * ((b ^ 2 - a ^ 2) / 2) + d * (b - a) := by
  have v204 : IntervalIntegrable (fun x : ℝ => c * x) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => c * x).intervalIntegrable a b
  rw [intervalIntegral.integral_add v204 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ### Measure zero of lines, bisection equivalence, and IVT existence -/

lemma Q25 (v : Plane) (hv : v ≠ 0) (s : ℝ) :
    (volume : Measure Plane) {x : Plane | inner ℝ v x = s} = 0 := by
  by_cases hne : ({x : Plane | inner ℝ v x = s}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : inner ℝ v x₀ = s := hx₀
    let A : AffineSubspace ℝ Plane := AffineSubspace.mk' x₀ (Submodule.span ℝ {v})ᗮ
    have v124 : (A : Set Plane) = {x : Plane | inner ℝ v x = s} := by
      ext x
      show x ∈ A ↔ inner ℝ v x = s
      rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_sub_right, hx₀']
      constructor <;> intro h <;> linarith
    have v131 : A ≠ ⊤ := by
      intro htop
      have v117 : x₀ + v ∈ (A : Set Plane) := by rw [htop]; trivial
      rw [v124] at v117
      have h1 : inner ℝ v (x₀ + v) = s := v117
      rw [inner_add_right, hx₀'] at h1
      have h2 : inner ℝ v v = 0 := by linarith
      exact hv (inner_self_eq_zero.mp h2)
    rw [← v124]
    exact Measure.addHaar_affineSubspace volume A v131
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

lemma Q29 (C : Set Plane) (hC : MeasurableSet C) (u : Plane) (hu : u ≠ 0) (t : ℝ) :
    volume (OMA.S_mo_201359.side C u t) + volume (OMA.S_mo_201359.opposite C u t) = volume C := by
  have h2 : MeasurableSet (OMA.S_mo_201359.opposite C u t) := Q21 hC u t
  have v182 : OMA.S_mo_201359.side C u t ∪ OMA.S_mo_201359.opposite C u t = C := by
    ext x
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_total (inner ℝ u x) t with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have v195 : volume (OMA.S_mo_201359.side C u t ∩ OMA.S_mo_201359.opposite C u t) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (Q25 u hu t)
    exact le_antisymm hx.1.2 hx.2.2
  have h := measure_union_add_inter (μ := volume) (OMA.S_mo_201359.side C u t) h2
  rw [v182, v195, add_zero] at h
  exact h.symm

lemma Q33 (C : Set Plane) (hC : IsCompact C) (u : Plane) (hu : u ≠ 0) (t : ℝ) :
    OMA.S_mo_201359.bisects C u t ↔
      (volume (OMA.S_mo_201359.side C u t)).toReal = (volume C).toReal / 2 := by
  have hfin : volume C ≠ ⊤ := hC.measure_lt_top.ne
  have hsum := Q29 C hC.measurableSet u hu t
  have v156 : volume (OMA.S_mo_201359.side C u t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun x hx => hx.1)
  have v164 : volume (OMA.S_mo_201359.opposite C u t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun x hx => hx.1)
  have hsumR : (volume (OMA.S_mo_201359.side C u t)).toReal +
      (volume (OMA.S_mo_201359.opposite C u t)).toReal = (volume C).toReal := by
    rw [← ENNReal.toReal_add v156 v164, hsum]
  constructor
  · rintro ⟨_, heq⟩
    have heqR : (volume (OMA.S_mo_201359.side C u t)).toReal =
        (volume (OMA.S_mo_201359.opposite C u t)).toReal := congrArg ENNReal.toReal heq
    linarith
  · intro v10
    refine ⟨hu, ?_⟩
    have h2 : (volume (OMA.S_mo_201359.side C u t)).toReal =
        (volume (OMA.S_mo_201359.opposite C u t)).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' v156 v164).mp h2

/-- Linear isometry mapping unit vector `u / ‖u‖` to `e₁ = (1, 0)`. -/
noncomputable def Q70 (u : Plane) (hu : u ≠ 0) : Plane ≃ₗᵢ[ℝ] Plane := by
  let n := ‖u‖
  have hn : 0 < n := norm_pos_iff.mpr hu
  let a := px u / n
  let b := py u / n
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hns := Q13 u
    have hn2 : n ^ 2 ≠ 0 := by positivity
    dsimp [a, b]
    field_simp
    linarith
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => mkP (a * px p + b * py p) (-b * px p + a * py p)
      map_add' := fun p q => by apply Q1 <;> simp <;> ring
      map_smul' := fun c p => by apply Q1 <;> simp <;> ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => mkP (a * px p - b * py p) (b * px p + a * py p)
      map_add' := fun p q => by apply Q1 <;> simp <;> ring
      map_smul' := fun c p => by apply Q1 <;> simp <;> ring }
  refine
    { toLinearEquiv :=
        { toLinearMap := f
          invFun := g
          left_inv := fun p => by
            apply Q1
            · show a * (a * px p + b * py p) - b * (-b * px p + a * py p) = px p
              calc a * (a * px p + b * py p) - b * (-b * px p + a * py p)
                  = (a ^ 2 + b ^ 2) * px p := by ring
                _ = px p := by rw [hab, one_mul]
            · show b * (a * px p + b * py p) + a * (-b * px p + a * py p) = py p
              calc b * (a * px p + b * py p) + a * (-b * px p + a * py p)
                  = (a ^ 2 + b ^ 2) * py p := by ring
                _ = py p := by rw [hab, one_mul]
          right_inv := fun p => by
            apply Q1
            · show a * (a * px p - b * py p) + b * (b * px p + a * py p) = px p
              calc a * (a * px p - b * py p) + b * (b * px p + a * py p)
                  = (a ^ 2 + b ^ 2) * px p := by ring
                _ = px p := by rw [hab, one_mul]
            · show -b * (a * px p - b * py p) + a * (b * px p + a * py p) = py p
              calc -b * (a * px p - b * py p) + a * (b * px p + a * py p)
                  = (a ^ 2 + b ^ 2) * py p := by ring
                _ = py p := by rw [hab, one_mul] }
      norm_map' := fun p => by
        change ‖f p‖ = ‖p‖
        have hsq : ‖f p‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [Q13, Q13]
          show (a * px p + b * py p) ^ 2 + (-b * px p + a * py p) ^ 2 = px p ^ 2 + py p ^ 2
          calc (a * px p + b * py p) ^ 2 + (-b * px p + a * py p) ^ 2
              = (a ^ 2 + b ^ 2) * (px p ^ 2 + py p ^ 2) := by ring
            _ = px p ^ 2 + py p ^ 2 := by rw [hab, one_mul]
        nlinarith [norm_nonneg (f p), norm_nonneg p] }

lemma Q57 (u : Plane) (hu : u ≠ 0) (p : Plane) :
    px (Q70 u hu p) = inner ℝ u p / ‖u‖ := by
  change px u / ‖u‖ * px p + py u / ‖u‖ * py p = inner ℝ u p / ‖u‖
  rw [Q4]
  ring

lemma Q43 (C : Set Plane) (hC : IsCompact C) (v : Plane) (hv : v ≠ 0) :
    Continuous (fun s : ℝ => (volume (OMA.S_mo_201359.side C v s)).toReal) := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : Plane)
  let R' := max R 1
  have hR'_pos : 0 < R' := by positivity
  have hCR : ∀ p ∈ C, ‖p‖ ≤ R' := fun p hp => by
    have := hR hp
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_max_left R 1)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let K : NNReal := ⟨2 * R' / ‖v‖, by positivity⟩
  have v235 : (K : ℝ) = 2 * R' / ‖v‖ := rfl
  refine (LipschitzWith.of_dist_le_mul (K := K) fun s₁ s₂ => ?_).continuous
  have v160 : ∀ a b : ℝ, a ≤ b →
      (volume (OMA.S_mo_201359.side C v b)).toReal -
      (volume (OMA.S_mo_201359.side C v a)).toReal ≤ (2 * R' / ‖v‖) * (b - a) := by
    intro a b hab
    have hsub : OMA.S_mo_201359.side C v a ⊆ OMA.S_mo_201359.side C v b :=
      fun p hp => ⟨hp.1, le_trans hp.2 hab⟩
    have v109 : volume (OMA.S_mo_201359.side C v b) ≠ ⊤ :=
      ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono fun p hp => hp.1)
    have v180 : volume (OMA.S_mo_201359.side C v a) ≠ ⊤ :=
      ne_top_of_le_ne_top v109 (measure_mono hsub)
    have v39 : volume (OMA.S_mo_201359.side C v b) =
        volume (OMA.S_mo_201359.side C v a) +
        volume (OMA.S_mo_201359.side C v b \ OMA.S_mo_201359.side C v a) := by
      have hma := Q5 hC.measurableSet v a
      have hmb := Q5 hC.measurableSet v b
      rw [← measure_union disjoint_sdiff_self_right (hmb.diff hma), union_sdiff_cancel hsub]
    have v17 : volume (OMA.S_mo_201359.side C v b \ OMA.S_mo_201359.side C v a) ≠ ⊤ :=
      ne_top_of_le_ne_top v109 (measure_mono sdiff_subset)
    have v202 : (volume (OMA.S_mo_201359.side C v b)).toReal -
        (volume (OMA.S_mo_201359.side C v a)).toReal =
        (volume (OMA.S_mo_201359.side C v b \ OMA.S_mo_201359.side C v a)).toReal := by
      have := congrArg ENNReal.toReal v39
      rw [ENNReal.toReal_add v180 v17] at this
      linarith
    rw [v202]
    let Φ := Q70 v hv
    let Rect : Set Plane := {q | a / ‖v‖ ≤ px q ∧ px q ≤ b / ‖v‖ ∧ -R' ≤ py q ∧ py q ≤ R'}
    have v73 : MeasurableSet Rect :=
      (isClosed_le continuous_const Q14).measurableSet.inter
        ((isClosed_le Q14 continuous_const).measurableSet.inter
        ((isClosed_le continuous_const Q24).measurableSet.inter
        (isClosed_le Q24 continuous_const).measurableSet))
    have hinc : OMA.S_mo_201359.side C v b \ OMA.S_mo_201359.side C v a ⊆ Φ ⁻¹' Rect := by
      intro p hp
      have hpC : p ∈ C := hp.1.1
      have hpb : inner ℝ v p ≤ b := hp.1.2
      have hpa : a < inner ℝ v p := by
        by_contra h
        push Not at h
        exact hp.2 ⟨hpC, h⟩
      have v207 : ‖Φ p‖ ≤ R' := by rw [Φ.norm_map]; exact hCR p hpC
      have hpy := abs_le.mp (le_trans (Q55 (Φ p)) v207)
      refine ⟨?_, ?_, hpy.1, hpy.2⟩
      · rw [Q57]; exact div_le_div_of_nonneg_right hpa.le hvn.le
      · rw [Q57]; exact div_le_div_of_nonneg_right hpb hvn.le
    have v89 : volume (Φ ⁻¹' Rect) = ENNReal.ofReal ((b / ‖v‖ - a / ‖v‖) * (R' - (-R'))) := by
      rw [Φ.measurePreserving.measure_preimage v73.nullMeasurableSet]
      exact Q56 (a / ‖v‖) (b / ‖v‖) (-R') R'
        (div_le_div_of_nonneg_right hab hvn.le) (by linarith)
    have v37 : volume (OMA.S_mo_201359.side C v b \ OMA.S_mo_201359.side C v a) ≤
        ENNReal.ofReal ((2 * R' / ‖v‖) * (b - a)) := by
      calc volume (OMA.S_mo_201359.side C v b \ OMA.S_mo_201359.side C v a)
          ≤ volume (Φ ⁻¹' Rect) := measure_mono hinc
        _ = ENNReal.ofReal ((b / ‖v‖ - a / ‖v‖) * (R' - (-R'))) := v89
        _ = ENNReal.ofReal ((2 * R' / ‖v‖) * (b - a)) := by congr 1; ring
    have hnn : 0 ≤ (2 * R' / ‖v‖) * (b - a) := mul_nonneg (by positivity) (sub_nonneg.mpr hab)
    calc (volume (OMA.S_mo_201359.side C v b \ OMA.S_mo_201359.side C v a)).toReal
        ≤ (ENNReal.ofReal ((2 * R' / ‖v‖) * (b - a))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top v37
      _ = (2 * R' / ‖v‖) * (b - a) := ENNReal.toReal_ofReal hnn
  rw [Real.dist_eq, Real.dist_eq, v235]
  rcases le_total s₁ s₂ with h | h
  · have hmono : (volume (OMA.S_mo_201359.side C v s₁)).toReal ≤
        (volume (OMA.S_mo_201359.side C v s₂)).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono fun p hp => hp.1))
        (measure_mono fun p hp => ⟨hp.1, le_trans hp.2 h⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr h)]
    have := v160 s₁ s₂ h
    linarith
  · have hmono : (volume (OMA.S_mo_201359.side C v s₂)).toReal ≤
        (volume (OMA.S_mo_201359.side C v s₁)).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono fun p hp => hp.1))
        (measure_mono fun p hp => ⟨hp.1, le_trans hp.2 h⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr h)]
    exact v160 s₂ s₁ h

lemma Q71 (C : Set Plane) (hC : IsCompact C) (v : Plane) (hv : v ≠ 0) :
    ∃ s : ℝ, OMA.S_mo_201359.bisects C v s := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : Plane)
  let M := ‖v‖ * max R 0 + 1
  have hM : 0 < M := by positivity
  let F : ℝ → ℝ := fun s => (volume (OMA.S_mo_201359.side C v s)).toReal
  have v241 : Continuous F := Q43 C hC v hv
  have v237 : F (-M) = 0 := by
    have v185 : OMA.S_mo_201359.side C v (-M) = ∅ := by
      ext p
      simp only [OMA.S_mo_201359.side, mem_empty_iff_false, iff_false]
      rintro ⟨hp, hle⟩
      have hnp : ‖p‖ ≤ max R 0 := by
        have := hR hp; simp only [Metric.mem_closedBall, dist_zero_right] at this
        exact le_trans this (le_max_left R 0)
      have hcs : |inner ℝ v p| ≤ ‖v‖ * ‖p‖ := abs_real_inner_le_norm v p
      have hge : -(‖v‖ * max R 0) ≤ inner ℝ v p := by
        have := (abs_le.mp hcs).1
        nlinarith [norm_nonneg v]
      dsimp [M] at hle; linarith
    simp [F, v185]
  have v233 : F M = (volume C).toReal := by
    have hall : OMA.S_mo_201359.side C v M = C := by
      ext p
      simp only [OMA.S_mo_201359.side]
      refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
      have hnp : ‖p‖ ≤ max R 0 := by
        have := hR hp; simp only [Metric.mem_closedBall, dist_zero_right] at this
        exact le_trans this (le_max_left R 0)
      have hcs : |inner ℝ v p| ≤ ‖v‖ * ‖p‖ := abs_real_inner_le_norm v p
      have hle : inner ℝ v p ≤ ‖v‖ * max R 0 := by
        have := (abs_le.mp hcs).2
        nlinarith [norm_nonneg v]
      dsimp [M]; linarith
    simp [F, hall]
  have hmid : (volume C).toReal / 2 ∈ Icc (F (-M)) (F M) := by
    rw [v237, v233]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := volume C)]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith : -M ≤ M) v241.continuousOn hmid
  exact ⟨s, (Q33 C hC v hv s).mpr hs⟩

/-! ### Normalized configuration -/

structure Normalized (C : Set Plane) : Prop where
  compact : IsCompact C
  convex : Convex ℝ C
  int_ne : (interior C).Nonempty
  bisect_zero : OMA.S_mo_201359.bisects C (mkP 1 0) 0
  chord_eq : {p ∈ C | px p = 0} = {p : Plane | px p = 0 ∧ 0 ≤ py p ∧ py p ≤ 1}
  minimal : ∀ (v : Plane) (s : ℝ), OMA.S_mo_201359.bisects C v s →
    1 ≤ OMA.S_mo_201359.chordLength C v s

lemma Q3 {C : Set Plane} (hN : Normalized C) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    mkP 0 y ∈ C := by
  have h : mkP 0 y ∈ {p : Plane | px p = 0 ∧ 0 ≤ py p ∧ py p ≤ 1} := ⟨rfl, hy0, hy1⟩
  rw [← hN.chord_eq] at h
  exact h.1

lemma Q31 {C : Set Plane} (hN : Normalized C) {y : ℝ} (hy : mkP 0 y ∈ C) :
    0 ≤ y ∧ y ≤ 1 := by
  have h : mkP 0 y ∈ {p ∈ C | px p = 0} := ⟨hy, rfl⟩
  rw [hN.chord_eq] at h
  exact ⟨h.2.1, h.2.2⟩

lemma Q17 {C : Set Plane} :
    OMA.S_mo_201359.side C (mkP 1 0) 0 = {p ∈ C | px p ≤ 0} := by
  ext p; simp [OMA.S_mo_201359.side, Q4]

lemma Q22 {C : Set Plane} :
    OMA.S_mo_201359.opposite C (mkP 1 0) 0 = {p ∈ C | 0 ≤ px p} := by
  ext p; simp [OMA.S_mo_201359.opposite, Q4]

lemma Q64 {C : Set Plane} (hN : Normalized C) : 0 < (volume C).toReal := by
  have hpos : 0 < volume C :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hN.int_ne) (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hN.compact.measure_lt_top.ne

lemma Q23 {C : Set Plane} (hN : Normalized C) :
    (volume {p ∈ C | px p ≤ 0}).toReal = (volume C).toReal / 2 ∧
    (volume {p ∈ C | 0 ≤ px p}).toReal = (volume C).toReal / 2 := by
  have h10 : mkP 1 0 ≠ 0 := by intro h; have := congrArg px h; simp at this
  have hb := (Q33 C hN.compact (mkP 1 0) h10 0).mp hN.bisect_zero
  rw [Q17] at hb
  have heq := hN.bisect_zero.2
  rw [Q17, Q22] at heq
  exact ⟨hb, by rw [← heq]; exact hb⟩

/-! ### Step 2: Vertical-base triangles and area lower bound `volume C ≥ 1/2` -/

lemma Q6 {C : Set Plane} (hC : Convex ℝ C)
    (hA : mkP 0 0 ∈ C) (hB : mkP 0 1 ∈ C) {x₀ y₀ : ℝ} (hQ : mkP x₀ y₀ ∈ C) :
    ∀ p : Plane,
      (x₀ > 0 → 0 ≤ px p ∧ px p ≤ x₀ ∧ (px p / x₀) * y₀ ≤ py p ∧ py p ≤ 1 + (px p / x₀) * (y₀ - 1) → p ∈ C) ∧
      (x₀ < 0 → x₀ ≤ px p ∧ px p ≤ 0 ∧ (px p / x₀) * y₀ ≤ py p ∧ py p ≤ 1 + (px p / x₀) * (y₀ - 1) → p ∈ C) := by
  intro p
  have v163 : ∀ (ht0 : 0 ≤ px p / x₀) (ht1 : px p / x₀ ≤ 1)
      (hlo : (px p / x₀) * y₀ ≤ py p) (hhi : py p ≤ 1 + (px p / x₀) * (y₀ - 1)) (hx0 : x₀ ≠ 0), p ∈ C := by
    intro ht0 ht1 hlo hhi hx0
    set t := px p / x₀
    set u := py p - t * y₀
    set w := 1 - t - u
    have hu0 : 0 ≤ u := by linarith
    have hw0 : 0 ≤ w := by linarith
    have v55 : p = w • mkP 0 0 + u • mkP 0 1 + t • mkP x₀ y₀ := by
      apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
      · dsimp [t]; rw [mul_zero, mul_zero, zero_add, zero_add, div_mul_cancel₀ _ hx0]
      · dsimp [u]; ring
    rw [v55]
    by_cases ht_eq : t = 1
    · have hu_eq : u = 0 := by linarith
      have v208 : w = 0 := by linarith
      simp [ht_eq, hu_eq, v208, hQ]
    · have h1_pos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (fun h => ht_eq (by linarith))
      let m := (w / (1 - t)) • mkP 0 0 + (u / (1 - t)) • mkP 0 1
      have v142 : w / (1 - t) + u / (1 - t) = 1 := by
        rw [← add_div, show w + u = 1 - t by dsimp [w]; ring, div_self h1_pos.ne']
      have hm : m ∈ C := hC hA hB (div_nonneg hw0 h1_pos.le) (div_nonneg hu0 h1_pos.le) v142
      have v56 : w • mkP 0 0 + u • mkP 0 1 + t • mkP x₀ y₀ = (1 - t) • m + t • mkP x₀ y₀ := by
        apply Q1 <;> simp only [m, Q19, Q28, Q8, Q11, Q16, Q18]
        · ring
        · simp only [mul_zero, zero_add, mul_one]; rw [mul_div_cancel₀ _ h1_pos.ne']
      rw [v56]
      exact hC hm hQ h1_pos.le ht0 (by ring)
  constructor
  · intro hx0 ⟨h1, h2, h3, h4⟩
    exact v163 (div_nonneg h1 hx0.le) ((div_le_one hx0).mpr h2) h3 h4 hx0.ne'
  · intro hx0 ⟨h1, h2, h3, h4⟩
    have ht0 : 0 ≤ px p / x₀ := div_nonneg_of_nonpos h2 hx0.le
    have ht1 : px p / x₀ ≤ 1 := by rw [div_le_iff_of_neg hx0]; linarith
    exact v163 ht0 ht1 h3 h4 hx0.ne

lemma Q44 {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) :
    (volume : Measure Plane)
      {p : Plane | 0 ≤ px p ∧ px p ≤ x₀ ∧ (px p / x₀) * y₀ ≤ py p ∧ py p ≤ 1 + (px p / x₀) * (y₀ - 1)} =
    ENNReal.ofReal (x₀ / 2) := by
  rw [Q20 0 x₀ hx₀.le (fun x => (x / x₀) * y₀) (fun x => 1 + (x / x₀) * (y₀ - 1))
    (by fun_prop) (by fun_prop) (fun x hx => by
      have : x / x₀ ≤ 1 := (div_le_one hx₀).mpr hx.2
      linarith)]
  congr 1
  have hfun : (fun x => 1 + x / x₀ * (y₀ - 1) - x / x₀ * y₀) = fun x => -(1 / x₀) * x + 1 := by
    ext x; ring
  rw [hfun, Q9]
  field_simp
  ring

lemma Q32 {x₀ y₀ : ℝ} (hx₀ : x₀ < 0) :
    (volume : Measure Plane)
      {p : Plane | x₀ ≤ px p ∧ px p ≤ 0 ∧ (px p / x₀) * y₀ ≤ py p ∧ py p ≤ 1 + (px p / x₀) * (y₀ - 1)} =
    ENNReal.ofReal (-x₀ / 2) := by
  rw [Q20 x₀ 0 hx₀.le (fun x => (x / x₀) * y₀) (fun x => 1 + (x / x₀) * (y₀ - 1))
    (by fun_prop) (by fun_prop) (fun x hx => by
      have : x / x₀ ≤ 1 := by rw [div_le_iff_of_neg hx₀]; linarith [hx.1]
      linarith)]
  congr 1
  have hfun : (fun x => 1 + x / x₀ * (y₀ - 1) - x / x₀ * y₀) = fun x => -(1 / x₀) * x + 1 := by
    ext x; ring
  rw [hfun, Q9]
  have hxne : x₀ ≠ 0 := hx₀.ne
  field_simp
  ring

lemma Q35 {C : Set Plane} (hN : Normalized C) :
    (1 / 2 : ℝ) ≤ (volume C).toReal := by
  have h01 : mkP 0 1 ≠ 0 := by intro h; have := congrArg py h; simp at this
  obtain ⟨tH, hbis⟩ := Q71 C hN.compact (mkP 0 1) h01
  have hlen : 1 ≤ OMA.S_mo_201359.chordLength C (mkP 0 1) tH := hN.minimal (mkP 0 1) tH hbis
  let H : Set Plane := {p ∈ C | py p = tH}
  have v203 : {p ∈ C | inner ℝ (mkP 0 1) p = tH} = H := by
    ext p; simp [H, Q4]
  have v206 : 1 ≤ Metric.diam H := by rwa [OMA.S_mo_201359.chordLength, v203] at hlen
  have v41 : IsCompact H :=
    hN.compact.inter_right (isClosed_eq Q24 continuous_const)
  have v162 : H.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Metric.diam_empty] at v206
    linarith
  obtain ⟨pL, hpL, hmin⟩ := v41.exists_isMinOn v162 Q14.continuousOn
  obtain ⟨pR, hpR, hmax⟩ := v41.exists_isMaxOn v162 Q14.continuousOn
  have hspan : 1 ≤ px pR - px pL := by
    have hle : Metric.diam H ≤ px pR - px pL := by
      refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr (hmin hpR)) fun a ha b hb => ?_
      have hay : py a = tH := ha.2
      have hby : py b = tH := hb.2
      refine Q10 (sub_nonneg.mpr (hmin hpR)) ?_
      rw [hay, hby, sub_self, zero_pow two_ne_zero, add_zero]
      have h1 : px pL ≤ px a := hmin ha
      have h2 : px a ≤ px pR := hmax ha
      have h3 : px pL ≤ px b := hmin hb
      have h4 : px b ≤ px pR := hmax hb
      nlinarith
    linarith
  have hA : mkP 0 0 ∈ C := Q3 hN le_rfl (by norm_num)
  have hB : mkP 0 1 ∈ C := Q3 hN (by norm_num) le_rfl
  have v102 : mkP (px pL) tH ∈ C := by
    have : mkP (px pL) tH = pL := by apply Q1 <;> simp [hpL.2]
    rw [this]; exact hpL.1
  have v118 : mkP (px pR) tH ∈ C := by
    have : mkP (px pR) tH = pR := by apply Q1 <;> simp [hpR.2]
    rw [this]; exact hpR.1
  have hfin : volume C ≠ ⊤ := hN.compact.measure_lt_top.ne
  by_cases hL : px pL < 0
  · by_cases hR : 0 < px pR
    · let TL := {p : Plane | px pL ≤ px p ∧ px p ≤ 0 ∧
        (px p / px pL) * tH ≤ py p ∧ py p ≤ 1 + (px p / px pL) * (tH - 1)}
      let TR := {p : Plane | 0 ≤ px p ∧ px p ≤ px pR ∧
        (px p / px pR) * tH ≤ py p ∧ py p ≤ 1 + (px p / px pR) * (tH - 1)}
      have v53 : TL ⊆ {p ∈ C | px p ≤ 0} := fun p hp =>
        ⟨(Q6 hN.convex hA hB v102 p).2 hL hp, hp.2.1⟩
      have v48 : TR ⊆ {p ∈ C | 0 ≤ px p} := fun p hp =>
        ⟨(Q6 hN.convex hA hB v118 p).1 hR hp, hp.1⟩
      have v201 : ENNReal.ofReal (-px pL / 2) ≤ volume {p ∈ C | px p ≤ 0} := by
        rw [← Q32 hL]; exact measure_mono v53
      have v225 : ENNReal.ofReal (px pR / 2) ≤ volume {p ∈ C | 0 ≤ px p} := by
        rw [← Q44 hR]; exact measure_mono v48
      have h10 : mkP 1 0 ≠ 0 := by intro h; have := congrArg px h; simp at this
      have hsum := Q29 C hN.compact.measurableSet (mkP 1 0) h10 0
      rw [Q17, Q22] at hsum
      have hle : ENNReal.ofReal (-px pL / 2 + px pR / 2) ≤ volume C := by
        rw [ENNReal.ofReal_add (by linarith) (by linarith), ← hsum]
        exact add_le_add v201 v225
      have htoR := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_ofReal (by linarith)] at htoR
      linarith
    · let TL := {p : Plane | px pL ≤ px p ∧ px p ≤ 0 ∧
        (px p / px pL) * tH ≤ py p ∧ py p ≤ 1 + (px p / px pL) * (tH - 1)}
      have v53 : TL ⊆ C := fun p hp =>
        (Q6 hN.convex hA hB v102 p).2 hL hp
      have hle : ENNReal.ofReal (-px pL / 2) ≤ volume C := by
        rw [← Q32 hL]; exact measure_mono v53
      have htoR := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_ofReal (by linarith)] at htoR
      linarith
  · have hR : 0 < px pR := by linarith
    let TR := {p : Plane | 0 ≤ px p ∧ px p ≤ px pR ∧
      (px p / px pR) * tH ≤ py p ∧ py p ≤ 1 + (px p / px pR) * (tH - 1)}
    have v48 : TR ⊆ C := fun p hp =>
      (Q6 hN.convex hA hB v118 p).1 hR hp
    have hle : ENNReal.ofReal (px pR / 2) ≤ volume C := by
      rw [← Q44 hR]; exact measure_mono v48
    have htoR := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_ofReal (by linarith)] at htoR
    linarith

/-! ### Step 3: Canonical one-sided slopes, tilt inequality, and symmetric supporting wedge -/

lemma Q42 {C : Set Plane} (hN : Normalized C) :
    (∃ p ∈ C, px p < 0) ∧ (∃ p ∈ C, 0 < px p) := by
  have h10 : mkP 1 0 ≠ 0 := by intro h; have := congrArg px h; simp at this
  have v10 := Q23 hN
  have v112 := Q64 hN
  have v38 : volume {p : Plane | px p = 0} = 0 := by
    convert Q25 (mkP 1 0) h10 0 using 2; ext p; simp [Q4]
  constructor
  · by_contra h
    push Not at h
    have hsub : {p ∈ C | px p ≤ 0} ⊆ {p : Plane | px p = 0} :=
      fun p hp => le_antisymm hp.2 (h p hp.1)
    have h0 : volume {p ∈ C | px p ≤ 0} = 0 := measure_mono_null hsub v38
    rw [h0] at v10
    simp at v10; linarith
  · by_contra h
    push Not at h
    have hsub : {p ∈ C | 0 ≤ px p} ⊆ {p : Plane | px p = 0} :=
      fun p hp => le_antisymm (h p hp.1) hp.2
    have h0 : volume {p ∈ C | 0 ≤ px p} = 0 := measure_mono_null hsub v38
    rw [h0] at v10
    simp at v10; linarith

noncomputable def fBot (C : Set Plane) (x : ℝ) : ℝ := sInf {y : ℝ | mkP x y ∈ C}
noncomputable def gTop (C : Set Plane) (x : ℝ) : ℝ := sSup {y : ℝ | mkP x y ∈ C}

noncomputable def aMinus (C : Set Plane) : ℝ := sSup {q | ∃ x < 0, (∃ y, mkP x y ∈ C) ∧ q = fBot C x / x}
noncomputable def Q58  (C : Set Plane) : ℝ := sInf {q | ∃ x > 0, (∃ y, mkP x y ∈ C) ∧ q = fBot C x / x}
noncomputable def Q46 (C : Set Plane) : ℝ := sInf {q | ∃ x < 0, (∃ y, mkP x y ∈ C) ∧ q = (gTop C x - 1) / x}
noncomputable def Q12  (C : Set Plane) : ℝ := sSup {q | ∃ x > 0, (∃ y, mkP x y ∈ C) ∧ q = (gTop C x - 1) / x}

lemma Q7 {C : Set Plane} (hC : IsCompact C) {x : ℝ} (hx : ∃ y, mkP x y ∈ C) :
    mkP x (fBot C x) ∈ C ∧ mkP x (gTop C x) ∈ C ∧
    (∀ y, mkP x y ∈ C → fBot C x ≤ y ∧ y ≤ gTop C x) := by
  let Sx : Set Plane := {p ∈ C | px p = x}
  have v26 : IsCompact Sx := hC.inter_right (isClosed_eq Q14 continuous_const)
  have v107 : Sx.Nonempty := by obtain ⟨y, hy⟩ := hx; exact ⟨mkP x y, hy, rfl⟩
  obtain ⟨pmin, hpmin, hmin⟩ := v26.exists_isMinOn v107 Q24.continuousOn
  obtain ⟨pmax, hpmax, hmax⟩ := v26.exists_isMaxOn v107 Q24.continuousOn
  have v96 : mkP x (py pmin) ∈ C := by rw [← hpmin.2, Q15]; exact hpmin.1
  have v98 : mkP x (py pmax) ∈ C := by rw [← hpmax.2, Q15]; exact hpmax.1
  have hf : fBot C x = py pmin := by
    apply le_antisymm
    · exact csInf_le ⟨py pmin, fun y hy => hmin ⟨hy, rfl⟩⟩ v96
    · exact le_csInf hx fun y hy => hmin ⟨hy, rfl⟩
  have hg : gTop C x = py pmax := by
    apply le_antisymm
    · exact csSup_le hx fun y hy => hmax ⟨hy, rfl⟩
    · exact le_csSup ⟨py pmax, fun y hy => hmax ⟨hy, rfl⟩⟩ v98
  refine ⟨by rwa [hf], by rwa [hg], fun y hy => ?_⟩
  rw [hf, hg]
  exact ⟨hmin ⟨hy, rfl⟩, hmax ⟨hy, rfl⟩⟩

lemma Q30 {C : Set Plane} (hC : IsCompact C) (hconv : Convex ℝ C)
    {x y : ℝ} (hx : ∃ y', mkP x y' ∈ C) (hlo : fBot C x ≤ y) (hhi : y ≤ gTop C x) :
    mkP x y ∈ C := by
  obtain ⟨hf, hg, _⟩ := Q7 hC hx
  by_cases heq : fBot C x = gTop C x
  · have : y = fBot C x := by linarith
    rwa [this]
  · have hlt : fBot C x < gTop C x := lt_of_le_of_ne (le_trans hlo hhi) heq
    have hpos : gTop C x - fBot C x ≠ 0 := by linarith
    let t := (y - fBot C x) / (gTop C x - fBot C x)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have v56 : mkP x y = (1 - t) • mkP x (fBot C x) + t • mkP x (gTop C x) := by
      apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
      · ring
      · dsimp [t]; field_simp; ring
    rw [v56]
    exact hconv hf hg (by linarith) ht0 (by ring)

lemma Q59 {C : Set Plane} (hN : Normalized C) {x₁ x₂ : ℝ}
    (hx₁ : x₁ < 0) (hx₂ : 0 < x₂) (hex₁ : ∃ y, mkP x₁ y ∈ C) (hex₂ : ∃ y, mkP x₂ y ∈ C) :
    fBot C x₁ / x₁ ≤ fBot C x₂ / x₂ := by
  have hf₁ := (Q7 hN.compact hex₁).1
  have hf₂ := (Q7 hN.compact hex₂).1
  have hd : 0 < x₂ - x₁ := by linarith
  have hdne : x₂ - x₁ ≠ 0 := hd.ne'
  let lam := x₂ / (x₂ - x₁)
  have v40 : 1 - lam = -x₁ / (x₂ - x₁) := by dsimp [lam]; field_simp; ring
  have v22 : 0 ≤ lam := div_nonneg hx₂.le hd.le
  have v59 : 0 ≤ 1 - lam := by rw [v40]; exact div_nonneg (by linarith) hd.le
  have v60 : lam • mkP x₁ (fBot C x₁) + (1 - lam) • mkP x₂ (fBot C x₂) ∈ C :=
    hN.convex hf₁ hf₂ v22 v59 (by ring)
  have h0eq : lam • mkP x₁ (fBot C x₁) + (1 - lam) • mkP x₂ (fBot C x₂) =
      mkP 0 ((x₂ * fBot C x₁ - x₁ * fBot C x₂) / (x₂ - x₁)) := by
    apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
    · rw [v40]; dsimp [lam]; field_simp; ring
    · rw [v40]; dsimp [lam]; field_simp; ring
  rw [h0eq] at v60
  have hy0 := (Q31 hN v60).1
  have hnum : 0 ≤ x₂ * fBot C x₁ - x₁ * fBot C x₂ := by
    have := mul_nonneg hy0 hd.le
    rwa [div_mul_cancel₀ _ hdne] at this
  have v221 : x₁ * x₂ < 0 := mul_neg_of_neg_of_pos hx₁ hx₂
  have hx₁ne : x₁ ≠ 0 := hx₁.ne
  have hx₂ne : x₂ ≠ 0 := hx₂.ne'
  have hmul : (fBot C x₂ / x₂ - fBot C x₁ / x₁) * (x₁ * x₂) = x₁ * fBot C x₂ - x₂ * fBot C x₁ := by
    field_simp
  nlinarith

lemma Q60 {C : Set Plane} (hN : Normalized C) {x₁ x₂ : ℝ}
    (hx₁ : x₁ < 0) (hx₂ : 0 < x₂) (hex₁ : ∃ y, mkP x₁ y ∈ C) (hex₂ : ∃ y, mkP x₂ y ∈ C) :
    (gTop C x₂ - 1) / x₂ ≤ (gTop C x₁ - 1) / x₁ := by
  have hg₁ := (Q7 hN.compact hex₁).2.1
  have hg₂ := (Q7 hN.compact hex₂).2.1
  have hd : 0 < x₂ - x₁ := by linarith
  have hdne : x₂ - x₁ ≠ 0 := hd.ne'
  let lam := x₂ / (x₂ - x₁)
  have v40 : 1 - lam = -x₁ / (x₂ - x₁) := by dsimp [lam]; field_simp; ring
  have v22 : 0 ≤ lam := div_nonneg hx₂.le hd.le
  have v59 : 0 ≤ 1 - lam := by rw [v40]; exact div_nonneg (by linarith) hd.le
  have v60 : lam • mkP x₁ (gTop C x₁) + (1 - lam) • mkP x₂ (gTop C x₂) ∈ C :=
    hN.convex hg₁ hg₂ v22 v59 (by ring)
  have h0eq : lam • mkP x₁ (gTop C x₁) + (1 - lam) • mkP x₂ (gTop C x₂) =
      mkP 0 (1 + (x₂ * (gTop C x₁ - 1) - x₁ * (gTop C x₂ - 1)) / (x₂ - x₁)) := by
    apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
    · rw [v40]; dsimp [lam]; field_simp; ring
    · rw [v40]; dsimp [lam]; field_simp; ring
  rw [h0eq] at v60
  have hy1 := (Q31 hN v60).2
  have hdiv : (x₂ * (gTop C x₁ - 1) - x₁ * (gTop C x₂ - 1)) / (x₂ - x₁) ≤ 0 := by linarith
  have hnum : x₂ * (gTop C x₁ - 1) - x₁ * (gTop C x₂ - 1) ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hdiv hd.le
    rwa [div_mul_cancel₀ _ hdne] at this
  have v221 : x₁ * x₂ < 0 := mul_neg_of_neg_of_pos hx₁ hx₂
  have hx₁ne : x₁ ≠ 0 := hx₁.ne
  have hx₂ne : x₂ ≠ 0 := hx₂.ne'
  have hmul : ((gTop C x₁ - 1) / x₁ - (gTop C x₂ - 1) / x₂) * (x₁ * x₂) =
      x₂ * (gTop C x₁ - 1) - x₁ * (gTop C x₂ - 1) := by field_simp
  nlinarith

lemma Q53 {C : Set Plane} (hN : Normalized C) :
    aMinus C ≤ Q58 C ∧ Q12 C ≤ Q46 C ∧
    (∀ p ∈ C, px p ≤ 0 → aMinus C * px p ≤ py p ∧ py p ≤ 1 + Q46 C * px p) ∧
    (∀ p ∈ C, 0 ≤ px p → Q58 C * px p ≤ py p ∧ py p ≤ 1 + Q12 C * px p) := by
  obtain ⟨⟨pneg, hpneg, hxneg⟩, ⟨ppos, hppos, v9⟩⟩ := Q42 hN
  have v32 : ∃ y, mkP (px pneg) y ∈ C := ⟨py pneg, by rwa [Q15]⟩
  have v30 : ∃ y, mkP (px ppos) y ∈ C := ⟨py ppos, by rwa [Q15]⟩
  have v192 : ({q | ∃ x < 0, (∃ y, mkP x y ∈ C) ∧ q = fBot C x / x}).Nonempty :=
    ⟨_, px pneg, hxneg, v32, rfl⟩
  have v188 : ({q | ∃ x > 0, (∃ y, mkP x y ∈ C) ∧ q = fBot C x / x}).Nonempty :=
    ⟨_, px ppos, v9, v30, rfl⟩
  have v173 : ({q | ∃ x < 0, (∃ y, mkP x y ∈ C) ∧ q = (gTop C x - 1) / x}).Nonempty :=
    ⟨_, px pneg, hxneg, v32, rfl⟩
  have v200 : ({q | ∃ x > 0, (∃ y, mkP x y ∈ C) ∧ q = (gTop C x - 1) / x}).Nonempty :=
    ⟨_, px ppos, v9, v30, rfl⟩
  have v128 : BddAbove {q | ∃ x < 0, (∃ y, mkP x y ∈ C) ∧ q = fBot C x / x} :=
    ⟨fBot C (px ppos) / px ppos, by rintro q ⟨x, hx, hex, rfl⟩; exact Q59 hN hx v9 hex v30⟩
  have v134 : BddBelow {q | ∃ x > 0, (∃ y, mkP x y ∈ C) ∧ q = fBot C x / x} :=
    ⟨fBot C (px pneg) / px pneg, by rintro q ⟨x, hx, hex, rfl⟩; exact Q59 hN hxneg hx v32 hex⟩
  have v150 : BddBelow {q | ∃ x < 0, (∃ y, mkP x y ∈ C) ∧ q = (gTop C x - 1) / x} :=
    ⟨(gTop C (px ppos) - 1) / px ppos, by rintro q ⟨x, hx, hex, rfl⟩; exact Q60 hN hx v9 hex v30⟩
  have v146 : BddAbove {q | ∃ x > 0, (∃ y, mkP x y ∈ C) ∧ q = (gTop C x - 1) / x} :=
    ⟨(gTop C (px pneg) - 1) / px pneg, by rintro q ⟨x, hx, hex, rfl⟩; exact Q60 hN hxneg hx v32 hex⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact csSup_le v192 fun q ⟨x₁, hx₁, hex₁, hq⟩ =>
      le_csInf v188 fun r ⟨x₂, hx₂, hex₂, hr⟩ => by rw [hq, hr]; exact Q59 hN hx₁ hx₂ hex₁ hex₂
  · exact csSup_le v200 fun q ⟨x₂, hx₂, hex₂, hq⟩ =>
      le_csInf v173 fun r ⟨x₁, hx₁, hex₁, hr⟩ => by rw [hq, hr]; exact Q60 hN hx₁ hx₂ hex₁ hex₂
  · intro p hp hx
    rcases eq_or_lt_of_le hx with h0 | hlt
    · have hpS : mkP 0 (py p) ∈ C := by rwa [← h0, Q15]
      obtain ⟨h0y, hy1⟩ := Q31 hN hpS
      rw [h0]; simp [h0y, hy1]
    · have hex : ∃ y, mkP (px p) y ∈ C := ⟨py p, by rwa [Q15]⟩
      have hpy := (Q7 hN.compact hex).2.2 (py p) (by rwa [Q15])
      have v229 : fBot C (px p) / px p ≤ aMinus C := le_csSup v128 ⟨px p, hlt, hex, rfl⟩
      have v227 : Q46 C ≤ (gTop C (px p) - 1) / px p := csInf_le v150 ⟨px p, hlt, hex, rfl⟩
      have h1 : aMinus C * px p ≤ fBot C (px p) := by
        have := mul_le_mul_of_nonpos_right v229 hlt.le
        rwa [div_mul_cancel₀ _ hlt.ne] at this
      have h2 : gTop C (px p) - 1 ≤ Q46 C * px p := by
        have := mul_le_mul_of_nonpos_right v227 hlt.le
        rwa [div_mul_cancel₀ _ hlt.ne] at this
      exact ⟨le_trans h1 hpy.1, by linarith [hpy.2]⟩
  · intro p hp hx
    rcases eq_or_lt_of_le hx with h0 | hlt
    · have hpS : mkP 0 (py p) ∈ C := by rwa [h0, Q15]
      obtain ⟨h0y, hy1⟩ := Q31 hN hpS
      rw [← h0]; simp [h0y, hy1]
    · have hex : ∃ y, mkP (px p) y ∈ C := ⟨py p, by rwa [Q15]⟩
      have hpy := (Q7 hN.compact hex).2.2 (py p) (by rwa [Q15])
      have v240 : Q58 C ≤ fBot C (px p) / px p := csInf_le v134 ⟨px p, hlt, hex, rfl⟩
      have v228 : (gTop C (px p) - 1) / px p ≤ Q12 C := le_csSup v146 ⟨px p, hlt, hex, rfl⟩
      have h1 : Q58 C * px p ≤ fBot C (px p) := by
        have := mul_le_mul_of_nonneg_right v240 hlt.le
        rwa [div_mul_cancel₀ _ hlt.ne'] at this
      have h2 : gTop C (px p) - 1 ≤ Q12 C * px p := by
        have := mul_le_mul_of_nonneg_right v228 hlt.le
        rwa [div_mul_cancel₀ _ hlt.ne'] at this
      exact ⟨le_trans h1 hpy.1, by linarith [hpy.2]⟩

lemma Q54 {C : Set Plane} (hN : Normalized C) :
    ∃ δ₁ K : ℝ, 0 < δ₁ ∧ 1 ≤ K ∧
      |aMinus C| ≤ K ∧ |Q58 C| ≤ K ∧ |Q46 C| ≤ K ∧ |Q12 C| ≤ K ∧
      (∀ x ∈ Icc (-δ₁) δ₁, ∃ y, mkP x y ∈ C) ∧
      (∀ p ∈ C, -K * |px p| ≤ py p ∧ py p ≤ 1 + K * |px p|) ∧
      (∀ x ∈ Icc (-δ₁) δ₁, fBot C x ≤ K * |x| ∧ 1 - K * |x| ≤ gTop C x) := by
  obtain ⟨⟨pneg, hpneg, hxneg⟩, ⟨ppos, hppos, v9⟩⟩ := Q42 hN
  obtain ⟨_, _, hbound_neg, hbound_pos⟩ := Q53 hN
  set δ₁ := min (-px pneg) (px ppos)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) v9
  have v3 : ∀ x ∈ Icc (-δ₁) δ₁, ∃ y, mkP x y ∈ C := by
    intro x hx
    have hA : mkP 0 0 ∈ C := Q3 hN le_rfl (by norm_num)
    by_cases hx0 : x ≤ 0
    · let t := x / px pneg
      have ht0 : 0 ≤ t := div_nonneg_of_nonpos hx0 hxneg.le
      have ht1 : t ≤ 1 := by
        rw [div_le_iff_of_neg hxneg]
        have : -δ₁ ≥ px pneg := by dsimp [δ₁]; linarith [min_le_left (-px pneg) (px ppos)]
        linarith [hx.1]
      have hm := hN.convex hA hpneg (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      refine ⟨t * py pneg, ?_⟩
      convert hm using 1
      apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
      · dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hxneg.ne]
      · ring
    · push Not at hx0
      let t := x / px ppos
      have ht0 : 0 ≤ t := div_nonneg hx0.le v9.le
      have ht1 : t ≤ 1 := (div_le_one v9).mpr (le_trans hx.2 (min_le_right _ _))
      have hm := hN.convex hA hppos (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      refine ⟨t * py ppos, ?_⟩
      convert hm using 1
      apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
      · dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ v9.ne']
      · ring
  set K1 := max 1 (max |aMinus C| (max |Q58 C| (max |Q46 C| |Q12 C|)))
  set K2 := max (|fBot C (-δ₁)| / δ₁) (max (|fBot C δ₁| / δ₁)
    (max (|gTop C (-δ₁) - 1| / δ₁) (|gTop C δ₁ - 1| / δ₁)))
  set K := max K1 K2
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKaM : |aMinus C| ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hKaP : |Q58 C| ≤ K :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have hKbM : |Q46 C| ≤ K :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have hKbP : |Q12 C| ≤ K :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)
  have hKfM : |fBot C (-δ₁)| / δ₁ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKfP : |fBot C δ₁| / δ₁ ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hKgM : |gTop C (-δ₁) - 1| / δ₁ ≤ K :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hKgP : |gTop C δ₁ - 1| / δ₁ ≤ K :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨δ₁, K, hδ₁, hK1, hKaM, hKaP, hKbM, hKbP, v3, ?_, ?_⟩
  · intro p hp
    rcases le_total (px p) 0 with hx | hx
    · obtain ⟨h1, h2⟩ := hbound_neg p hp hx
      have hax : |px p| = -px p := abs_of_nonpos hx
      have ha1 : -K * |px p| ≤ aMinus C * px p := by rw [hax]; nlinarith [abs_le.mp hKaM]
      have hb1 : Q46 C * px p ≤ K * |px p| := by rw [hax]; nlinarith [abs_le.mp hKbM]
      exact ⟨le_trans ha1 h1, by linarith⟩
    · obtain ⟨h1, h2⟩ := hbound_pos p hp hx
      have hax : |px p| = px p := abs_of_nonneg hx
      have ha1 : -K * |px p| ≤ Q58 C * px p := by rw [hax]; nlinarith [abs_le.mp hKaP]
      have hb1 : Q12 C * px p ≤ K * |px p| := by rw [hax]; nlinarith [abs_le.mp hKbP]
      exact ⟨le_trans ha1 h1, by linarith⟩
  · intro x hx
    have hA : mkP 0 0 ∈ C := Q3 hN le_rfl (by norm_num)
    have hB : mkP 0 1 ∈ C := Q3 hN (by norm_num) le_rfl
    rcases le_total x 0 with hx0 | hx0
    · let t := -x / δ₁
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ₁.le
      have ht1 : t ≤ 1 := (div_le_one hδ₁).mpr (by linarith [hx.1])
      have hfm := (Q7 hN.compact (v3 (-δ₁) ⟨le_rfl, by linarith⟩)).1
      have hgm := (Q7 hN.compact (v3 (-δ₁) ⟨le_rfl, by linarith⟩)).2.1
      have h1 : mkP x (t * fBot C (-δ₁)) ∈ C := by
        convert hN.convex hA hfm (show 0 ≤ 1 - t by linarith) ht0 (by ring) using 1
        apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
        · dsimp [t]; rw [mul_zero, zero_add, mul_neg, div_mul_cancel₀ _ hδ₁.ne', neg_neg]
        · ring
      have h2 : mkP x (1 - t + t * gTop C (-δ₁)) ∈ C := by
        convert hN.convex hB hgm (show 0 ≤ 1 - t by linarith) ht0 (by ring) using 1
        apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
        · dsimp [t]; rw [mul_zero, zero_add, mul_neg, div_mul_cancel₀ _ hδ₁.ne', neg_neg]
        · ring
      have hfg := (Q7 hN.compact (v3 x hx)).2.2
      have hax : |x| = -x := abs_of_nonpos hx0
      have hfK : t * fBot C (-δ₁) ≤ K * |x| := by
        rw [hax]; dsimp [t]
        have h3 : fBot C (-δ₁) ≤ K * δ₁ := (abs_le.mp ((div_le_iff₀ hδ₁).mp hKfM)).2
        have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg (show 0 ≤ -x by linarith) hδ₁.le)
        have h5 : -x / δ₁ * (K * δ₁) = K * (-x) := by
          rw [mul_comm K δ₁, ← mul_assoc, div_mul_cancel₀ _ hδ₁.ne']; ring
        linarith
      have hgK : 1 - K * |x| ≤ 1 - t + t * gTop C (-δ₁) := by
        rw [hax]; dsimp [t]
        have h3 : -(K * δ₁) ≤ gTop C (-δ₁) - 1 := (abs_le.mp ((div_le_iff₀ hδ₁).mp hKgM)).1
        have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg (show 0 ≤ -x by linarith) hδ₁.le)
        have h5 : -x / δ₁ * -(K * δ₁) = -(K * (-x)) := by
          rw [mul_neg, mul_comm K δ₁, ← mul_assoc, div_mul_cancel₀ _ hδ₁.ne']; ring
        linarith
      exact ⟨le_trans (hfg _ h1).1 hfK, le_trans hgK (hfg _ h2).2⟩
    · let t := x / δ₁
      have ht0 : 0 ≤ t := div_nonneg hx0 hδ₁.le
      have ht1 : t ≤ 1 := (div_le_one hδ₁).mpr hx.2
      have hfp := (Q7 hN.compact (v3 δ₁ ⟨by linarith, le_rfl⟩)).1
      have hgp := (Q7 hN.compact (v3 δ₁ ⟨by linarith, le_rfl⟩)).2.1
      have h1 : mkP x (t * fBot C δ₁) ∈ C := by
        convert hN.convex hA hfp (show 0 ≤ 1 - t by linarith) ht0 (by ring) using 1
        apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
        · dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hδ₁.ne']
        · ring
      have h2 : mkP x (1 - t + t * gTop C δ₁) ∈ C := by
        convert hN.convex hB hgp (show 0 ≤ 1 - t by linarith) ht0 (by ring) using 1
        apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
        · dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hδ₁.ne']
        · ring
      have hfg := (Q7 hN.compact (v3 x hx)).2.2
      have hax : |x| = x := abs_of_nonneg hx0
      have hfK : t * fBot C δ₁ ≤ K * |x| := by
        rw [hax]; dsimp [t]
        have h3 : fBot C δ₁ ≤ K * δ₁ := (abs_le.mp ((div_le_iff₀ hδ₁).mp hKfP)).2
        have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg hx0 hδ₁.le)
        have h5 : x / δ₁ * (K * δ₁) = K * x := by
          rw [mul_comm K δ₁, ← mul_assoc, div_mul_cancel₀ _ hδ₁.ne']; ring
        linarith
      have hgK : 1 - K * |x| ≤ 1 - t + t * gTop C δ₁ := by
        rw [hax]; dsimp [t]
        have h3 : -(K * δ₁) ≤ gTop C δ₁ - 1 := (abs_le.mp ((div_le_iff₀ hδ₁).mp hKgP)).1
        have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg hx0 hδ₁.le)
        have h5 : x / δ₁ * -(K * δ₁) = -(K * x) := by
          rw [mul_neg, mul_comm K δ₁, ← mul_assoc, div_mul_cancel₀ _ hδ₁.ne']; ring
        linarith
      exact ⟨le_trans (hfg _ h1).1 hfK, le_trans hgK (hfg _ h2).2⟩

/-- Helper for Lemma 3.3: for small `ε > 0`, there is a bisecting chord with normal `(1, -ε)`
    at offset `tε - ε/2` where `|tε| ≤ 3 K ε^2`. -/
lemma Q61 {C : Set Plane} (hN : Normalized C) {δ₁ K ε : ℝ}
    (hδ₁ : 0 < δ₁) (hK1 : 1 ≤ K)
    (v3 : ∀ x ∈ Icc (-δ₁) δ₁, ∃ y, mkP x y ∈ C)
    (hglob : ∀ p ∈ C, -K * |px p| ≤ py p ∧ py p ≤ 1 + K * |px p|)
    (hloc : ∀ x ∈ Icc (-δ₁) δ₁, fBot C x ≤ K * |x| ∧ 1 - K * |x| ≤ gTop C x)
    (hε : 0 < ε) (hε_δ₂ : ε ≤ min δ₁ (1 / (4 * K))) (hKε : K * ε ≤ 1 / 100) :
    ∃ tε : ℝ, |tε| ≤ 3 * K * ε ^ 2 ∧ OMA.S_mo_201359.bisects C (mkP 1 (-ε)) (tε - ε / 2) := by
  have v6 : 0 < K := by linarith
  set δ₂ := min δ₁ (1 / (4 * K))
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ (by positivity)
  have hε_δ₁ : ε ≤ δ₁ := le_trans hε_δ₂ (min_le_left _ _)
  have v157 : ∀ p : Plane, -δ₂ ≤ px p → px p ≤ δ₂ → (1 / 4 : ℝ) ≤ py p → py p ≤ 3 / 4 → p ∈ C := by
    intro p hx1 hx2 hy1 hy2
    have hxI : px p ∈ Icc (-δ₁) δ₁ := ⟨by linarith [min_le_left δ₁ (1 / (4 * K))],
      le_trans hx2 (min_le_left _ _)⟩
    obtain ⟨hfl, hgl⟩ := hloc (px p) hxI
    have v84 : K * |px p| ≤ 1 / 4 := by
      have h1 : |px p| ≤ δ₂ := abs_le.mpr ⟨hx1, hx2⟩
      have h2 : δ₂ ≤ 1 / (4 * K) := min_le_right _ _
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) v6.le
      have h4 : K * (1 / (4 * K)) = 1 / 4 := by field_simp
      linarith
    rw [← Q15 p]
    exact Q30 hN.compact hN.convex (v3 (px p) hxI)
      (by linarith) (by linarith)
  let vε : Plane := mkP 1 (-ε)
  have hvε : vε ≠ 0 := by intro h; have := congrArg px h; simp [vε] at this
  have hvε_inner : ∀ p : Plane, inner ℝ vε p = px p - ε * py p := fun p => by
    simp [vε, Q4]; ring
  let H0 : Set Plane := {p ∈ C | px p ≤ 0}
  let Hε : Set Plane := OMA.S_mo_201359.side C vε (-ε / 2)
  have hHε_eq : Hε = {p ∈ C | px p ≤ ε * (py p - 1 / 2)} := by
    ext p; simp only [Hε, OMA.S_mo_201359.side, hvε_inner]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  let Gε : Set Plane := Hε \ H0
  let Lε : Set Plane := H0 \ Hε
  have v222 : Gε ⊆ {p : Plane | 1 / 2 ≤ py p ∧ py p ≤ 1 + K * ε ∧ 0 ≤ px p ∧ px p ≤ ε * (py p - 1 / 2)} := by
    intro p ⟨hpH, hp0⟩
    rw [hHε_eq] at hpH
    have hpC : p ∈ C := hpH.1
    have v81 : 0 < px p := by by_contra h; push Not at h; exact hp0 ⟨hpC, h⟩
    have v194 : 1 / 2 < py p := by nlinarith [hpH.2]
    have v186 : py p ≤ 1 + K * px p := by
      have := (hglob p hpC).2; rwa [abs_of_pos v81] at this
    have v139 : py p ≤ 1 + K * ε := by
      have hKpx : K * px p ≤ K * ε * (py p - 1 / 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpH.2 v6.le
      have h1 : (1 - K * ε) * (py p - 1 / 2) ≤ 1 / 2 := by
        have h1id : (1 - K * ε) * (py p - 1 / 2) = py p - 1 / 2 - K * ε * (py p - 1 / 2) := by ring
        linarith only [v186, hKpx, h1id]
      have hid : (1 - K * ε) * (1 / 2 + K * ε) = 1 / 2 + (K * ε) * (1 / 2 - K * ε) := by ring
      have v36 : 0 ≤ (K * ε) * (1 / 2 - K * ε) :=
        mul_nonneg (by positivity) (by linarith only [hKε])
      have h2 : (1 - K * ε) * (py p - 1 / 2) ≤ (1 - K * ε) * (1 / 2 + K * ε) := by
        linarith only [h1, hid, v36]
      have h3 := le_of_mul_le_mul_left h2 (by linarith only [hKε])
      linarith only [h3]
    exact ⟨v194.le, v139, v81.le, hpH.2⟩
  have v224 : {p : Plane | 1 / 2 ≤ py p ∧ py p ≤ 1 - K * ε ∧ 0 ≤ px p ∧ px p ≤ ε * (py p - 1 / 2)} \
      {p : Plane | px p = 0} ⊆ Gε := by
    intro p ⟨⟨hy1, hy2, hx1, hx2⟩, hxne⟩
    have hxpos' : 0 < px p := lt_of_le_of_ne hx1 (Ne.symm hxne)
    have hKε0 : 0 ≤ K * ε := by positivity
    have v154 : px p ≤ ε / 2 := by
      calc px p ≤ ε * (py p - 1 / 2) := hx2
        _ ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith only [hy2, hKε0]) hε.le
        _ = ε / 2 := by ring
    have hxI : px p ∈ Icc (-δ₁) δ₁ := ⟨by linarith only [hx1, hδ₁], by linarith only [v154, hε_δ₁, hε]⟩
    obtain ⟨hfl, hgl⟩ := hloc (px p) hxI
    have hax : |px p| = px p := abs_of_pos hxpos'
    have v24 : K * px p ≤ (K * ε) / 2 := by
      have := mul_le_mul_of_nonneg_left v154 v6.le
      linarith only [this]
    have hpC : p ∈ C := by
      rw [← Q15 p]
      exact Q30 hN.compact hN.convex (v3 (px p) hxI)
        (by rw [hax] at hfl; linarith only [hfl, v24, hKε, hy1])
        (by rw [hax] at hgl; linarith only [hgl, v24, hKε0, hy2])
    show p ∈ Hε ∧ p ∉ H0
    rw [hHε_eq]
    exact ⟨⟨hpC, hx2⟩, fun h => by linarith only [hxpos', h.2]⟩
  have v214 : Lε ⊆ {p : Plane | -(K * ε) ≤ py p ∧ py p ≤ 1 / 2 ∧ ε * (py p - 1 / 2) ≤ px p ∧ px p ≤ 0} := by
    intro p ⟨hp0, hpH⟩
    rw [hHε_eq] at hpH
    have hpC : p ∈ C := hp0.1
    have v69 : ε * (py p - 1 / 2) < px p := by by_contra h; push Not at h; exact hpH ⟨hpC, h⟩
    have v172 : py p < 1 / 2 := by nlinarith only [hε, v69, hp0.2]
    have v191 : -(K * (-px p)) ≤ py p := by
      have := (hglob p hpC).1; rw [abs_of_nonpos hp0.2] at this; linarith only [this]
    have v145 : -(K * ε) ≤ py p := by
      have hKpx : K * ε * (py p - 1 / 2) ≤ K * px p := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left v69.le v6.le
      have h1 : (1 - K * ε) * (1 / 2 - py p) ≤ 1 / 2 := by
        have h1id : (1 - K * ε) * (1 / 2 - py p) = 1 / 2 - py p + K * ε * (py p - 1 / 2) := by ring
        linarith only [v191, hKpx, h1id]
      have hid : (1 - K * ε) * (1 / 2 + K * ε) = 1 / 2 + (K * ε) * (1 / 2 - K * ε) := by ring
      have v36 : 0 ≤ (K * ε) * (1 / 2 - K * ε) :=
        mul_nonneg (by positivity) (by linarith only [hKε])
      have h2 : (1 - K * ε) * (1 / 2 - py p) ≤ (1 - K * ε) * (1 / 2 + K * ε) := by
        linarith only [h1, hid, v36]
      have h3 := le_of_mul_le_mul_left h2 (by linarith only [hKε])
      linarith only [h3]
    exact ⟨v145, v172.le, v69.le, hp0.2⟩
  have v234 : {p : Plane | K * ε ≤ py p ∧ py p ≤ 1 / 2 ∧ ε * (py p - 1 / 2) ≤ px p ∧ px p ≤ 0} \
      {p : Plane | px p = ε * (py p - 1 / 2)} ⊆ Lε := by
    intro p ⟨⟨hy1, hy2, hx1, hx2⟩, hxne⟩
    have v18 : ε * (py p - 1 / 2) < px p := lt_of_le_of_ne hx1 (Ne.symm hxne)
    have hKε0 : 0 ≤ K * ε := by positivity
    have v161 : -(ε / 2) ≤ px p := by
      calc -(ε / 2) = ε * (-(1 / 2)) := by ring
        _ ≤ ε * (py p - 1 / 2) := mul_le_mul_of_nonneg_left (by linarith only [hy1, hKε0]) hε.le
        _ ≤ px p := hx1
    have hxI : px p ∈ Icc (-δ₁) δ₁ := ⟨by linarith only [v161, hε_δ₁, hε], by linarith only [hx2, hδ₁]⟩
    obtain ⟨hfl, hgl⟩ := hloc (px p) hxI
    have hax : |px p| = -px p := abs_of_nonpos hx2
    have v24 : K * (-px p) ≤ (K * ε) / 2 := by
      have := mul_le_mul_of_nonneg_left (show -px p ≤ ε / 2 by linarith only [v161]) v6.le
      linarith only [this]
    have hpC : p ∈ C := by
      rw [← Q15 p]
      exact Q30 hN.compact hN.convex (v3 (px p) hxI)
        (by rw [hax] at hfl; linarith only [hfl, v24, hKε0, hy1])
        (by rw [hax] at hgl; linarith only [hgl, v24, hKε, hy2])
    show p ∈ H0 ∧ p ∉ Hε
    rw [hHε_eq]
    exact ⟨⟨hpC, hx2⟩, fun h => by linarith only [v18, h.2]⟩
  have v99 : volume {p : Plane | 1 / 2 ≤ py p ∧ py p ≤ 1 + K * ε ∧ 0 ≤ px p ∧ px p ≤ ε * (py p - 1 / 2)} =
      ENNReal.ofReal (ε / 2 * (1 / 2 + K * ε) ^ 2) := by
    rw [Q27 (1 / 2) (1 + K * ε) (by nlinarith) (fun _ => 0) (fun y => ε * (y - 1 / 2))
      continuous_const (by fun_prop) (fun y hy => mul_nonneg hε.le (by linarith [hy.1]))]
    congr 1
    have hf : (fun y : ℝ => ε * (y - 1 / 2) - 0) = fun y => ε * y + (-(ε / 2)) := by ext y; ring
    rw [hf, Q9]; ring
  have v92 : volume {p : Plane | 1 / 2 ≤ py p ∧ py p ≤ 1 - K * ε ∧ 0 ≤ px p ∧ px p ≤ ε * (py p - 1 / 2)} =
      ENNReal.ofReal (ε / 2 * (1 / 2 - K * ε) ^ 2) := by
    rw [Q27 (1 / 2) (1 - K * ε) (by linarith) (fun _ => 0) (fun y => ε * (y - 1 / 2))
      continuous_const (by fun_prop) (fun y hy => mul_nonneg hε.le (by linarith [hy.1]))]
    congr 1
    have hf : (fun y : ℝ => ε * (y - 1 / 2) - 0) = fun y => ε * y + (-(ε / 2)) := by ext y; ring
    rw [hf, Q9]; ring
  have v95 : volume {p : Plane | -(K * ε) ≤ py p ∧ py p ≤ 1 / 2 ∧ ε * (py p - 1 / 2) ≤ px p ∧ px p ≤ 0} =
      ENNReal.ofReal (ε / 2 * (1 / 2 + K * ε) ^ 2) := by
    rw [Q27 (-(K * ε)) (1 / 2) (by nlinarith) (fun y => ε * (y - 1 / 2)) (fun _ => 0)
      (by fun_prop) continuous_const (fun y hy => mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith [hy.2]))]
    congr 1
    have hf : (fun y : ℝ => 0 - ε * (y - 1 / 2)) = fun y => (-ε) * y + (ε / 2) := by ext y; ring
    rw [hf, Q9]; ring
  have v93 : volume {p : Plane | K * ε ≤ py p ∧ py p ≤ 1 / 2 ∧ ε * (py p - 1 / 2) ≤ px p ∧ px p ≤ 0} =
      ENNReal.ofReal (ε / 2 * (1 / 2 - K * ε) ^ 2) := by
    rw [Q27 (K * ε) (1 / 2) (by linarith) (fun y => ε * (y - 1 / 2)) (fun _ => 0)
      (by fun_prop) continuous_const (fun y hy => mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith [hy.2]))]
    congr 1
    have hf : (fun y : ℝ => 0 - ε * (y - 1 / 2)) = fun y => (-ε) * y + (ε / 2) := by ext y; ring
    rw [hf, Q9]; ring
  have v100 : volume {p : Plane | px p = 0} = 0 := by
    have h10 : mkP 1 0 ≠ 0 := by intro h; have := congrArg px h; simp at this
    convert Q25 (mkP 1 0) h10 0 using 2; ext p; simp [Q4]
  have hline_vε : volume {p : Plane | px p = ε * (py p - 1 / 2)} = 0 := by
    convert Q25 vε hvε (-ε / 2) using 2
    ext p; simp only [mem_ofPred_eq, hvε_inner]; constructor <;> intro h <;> linarith
  have v110 : volume Gε ≠ ⊤ := ne_top_of_le_ne_top hN.compact.measure_lt_top.ne (measure_mono fun p hp => hp.1.1)
  have v104 : volume Lε ≠ ⊤ := ne_top_of_le_ne_top hN.compact.measure_lt_top.ne (measure_mono fun p hp => hp.1.1)
  have v238 : (volume Gε).toReal ≤ ε / 2 * (1 / 2 + K * ε) ^ 2 := by
    have hm : volume Gε ≤ ENNReal.ofReal (ε / 2 * (1 / 2 + K * ε) ^ 2) := by
      rw [← v99]; exact measure_mono v222
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have v230 : ε / 2 * (1 / 2 - K * ε) ^ 2 ≤ (volume Gε).toReal := by
    have hm : ENNReal.ofReal (ε / 2 * (1 / 2 - K * ε) ^ 2) ≤ volume Gε := by
      rw [← v92, ← measure_sdiff_null v100]
      exact measure_mono v224
    have h1 := ENNReal.toReal_mono v110 hm
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have v216 : (volume Lε).toReal ≤ ε / 2 * (1 / 2 + K * ε) ^ 2 := by
    have hm : volume Lε ≤ ENNReal.ofReal (ε / 2 * (1 / 2 + K * ε) ^ 2) := by
      rw [← v95]; exact measure_mono v214
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have v211 : ε / 2 * (1 / 2 - K * ε) ^ 2 ≤ (volume Lε).toReal := by
    have hm : ENNReal.ofReal (ε / 2 * (1 / 2 - K * ε) ^ 2) ≤ volume Lε := by
      rw [← v93, ← measure_sdiff_null hline_vε]
      exact measure_mono v234
    have h1 := ENNReal.toReal_mono v104 hm
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have v61 : MeasurableSet H0 :=
    hN.compact.measurableSet.inter (isClosed_le Q14 continuous_const).measurableSet
  have hHε_meas : MeasurableSet Hε := Q5 hN.compact.measurableSet vε (-ε / 2)
  have v141 : volume H0 ≠ ⊤ := ne_top_of_le_ne_top hN.compact.measure_lt_top.ne (measure_mono fun p hp => hp.1)
  have hHε_fin : volume Hε ≠ ⊤ := ne_top_of_le_ne_top hN.compact.measure_lt_top.ne (measure_mono fun p hp => hp.1)
  have v106 : volume (Hε ∩ H0) ≠ ⊤ := ne_top_of_le_ne_top v141 (measure_mono inter_subset_right)
  have hHε_split : volume Hε = volume (Hε ∩ H0) + volume Gε := by
    change volume Hε = volume (Hε ∩ H0) + volume (Hε \ H0)
    rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hHε_meas.diff v61),
      inter_union_sdiff]
  have v91 : volume H0 = volume (Hε ∩ H0) + volume Lε := by
    change volume H0 = volume (Hε ∩ H0) + volume (H0 \ Hε)
    rw [inter_comm, ← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (v61.diff hHε_meas), inter_union_sdiff]
  have v135 : (volume Hε).toReal - (volume H0).toReal = (volume Gε).toReal - (volume Lε).toReal := by
    have e1 := congrArg ENNReal.toReal hHε_split
    have e2 := congrArg ENNReal.toReal v91
    rw [ENNReal.toReal_add v106 v110] at e1
    rw [ENNReal.toReal_add v106 v104] at e2
    linarith only [e1, e2]
  have v123 : (volume H0).toReal = (volume C).toReal / 2 := (Q23 hN).1
  have hbal : |(volume Hε).toReal - (volume C).toReal / 2| ≤ K * ε ^ 2 := by
    rw [← v123, v135, abs_le]
    have hgap : ε / 2 * (1 / 2 + K * ε) ^ 2 - ε / 2 * (1 / 2 - K * ε) ^ 2 = K * ε ^ 2 := by ring
    constructor <;> linarith only [v238, v230, v216, v211, hgap]
  -- Locate bisecting offset tε ∈ [-3Kε², 3Kε²]
  let Fv : ℝ → ℝ := fun t => (volume (OMA.S_mo_201359.side C vε (t - ε / 2))).toReal
  have v122 : Continuous Fv := (Q43 C hN.compact vε hvε).comp (continuous_id.sub continuous_const)
  let t0 := 3 * K * ε ^ 2
  have v19 : 0 < t0 := by positivity
  have v178 : (volume C).toReal / 2 < Fv t0 := by
    let Ppos : Set Plane := {p : Plane | 1 / 4 ≤ py p ∧ py p ≤ 3 / 4 ∧
      ε * (py p - 1 / 2) ≤ px p ∧ px p ≤ ε * (py p - 1 / 2) + t0}
    have v76 : volume Ppos = ENNReal.ofReal (t0 / 2) := by
      rw [Q27 (1 / 4) (3 / 4) (by norm_num) (fun y => ε * (y - 1 / 2))
        (fun y => ε * (y - 1 / 2) + t0) (by fun_prop) (by fun_prop) (fun _ _ => by linarith only [v19])]
      congr 1
      have hf : (fun y : ℝ => ε * (y - 1 / 2) + t0 - ε * (y - 1 / 2)) = fun _ => t0 := by ext y; ring
      rw [hf, intervalIntegral.integral_const, smul_eq_mul]; ring
    have v68 : Ppos \ {p : Plane | px p = ε * (py p - 1 / 2)} ⊆
        OMA.S_mo_201359.side C vε (t0 - ε / 2) \ Hε := by
      intro p ⟨⟨hy1, hy2, hx1, hx2⟩, hxne⟩
      have v18 : ε * (py p - 1 / 2) < px p := lt_of_le_of_ne hx1 (Ne.symm hxne)
      have v35 : -δ₂ ≤ px p ∧ px p ≤ δ₂ := by
        have v65 : t0 ≤ 3 / 100 * δ₂ := by
          calc t0 = 3 * (K * ε) * ε := by dsimp [t0]; ring
            _ ≤ 3 * (1 / 100) * δ₂ := mul_le_mul (by linarith only [hKε]) hε_δ₂ hε.le (by norm_num)
            _ = 3 / 100 * δ₂ := by ring
        have h1 : -(ε / 4) ≤ ε * (py p - 1 / 2) := by nlinarith only [hε, hy1]
        have h2 : ε * (py p - 1 / 2) ≤ ε / 4 := by nlinarith only [hε, hy2]
        constructor <;> linarith only [hx1, hx2, h1, h2, v65, hε_δ₂, hδ₂]
      have hpC : p ∈ C := v157 p v35.1 v35.2 hy1 hy2
      rw [hHε_eq]
      refine ⟨⟨hpC, ?_⟩, fun h => by linarith only [v18, h.2]⟩
      rw [hvε_inner]; linarith only [hx2]
    have v51 : Hε ⊆ OMA.S_mo_201359.side C vε (t0 - ε / 2) :=
      fun p hp => ⟨hp.1, by linarith only [hp.2, v19]⟩
    have v152 : volume (OMA.S_mo_201359.side C vε (t0 - ε / 2)) ≠ ⊤ :=
      ne_top_of_le_ne_top hN.compact.measure_lt_top.ne (measure_mono fun p hp => hp.1)
    have v71 : volume (OMA.S_mo_201359.side C vε (t0 - ε / 2)) =
        volume Hε + volume (OMA.S_mo_201359.side C vε (t0 - ε / 2) \ Hε) := by
      have hm := (Q5 hN.compact.measurableSet vε (t0 - ε / 2)).diff hHε_meas
      rw [← measure_union disjoint_sdiff_self_right hm, union_sdiff_cancel v51]
    have v17 : volume (OMA.S_mo_201359.side C vε (t0 - ε / 2) \ Hε) ≠ ⊤ :=
      ne_top_of_le_ne_top v152 (measure_mono sdiff_subset)
    have v113 : t0 / 2 ≤ (volume (OMA.S_mo_201359.side C vε (t0 - ε / 2) \ Hε)).toReal := by
      have hm : ENNReal.ofReal (t0 / 2) ≤ volume (OMA.S_mo_201359.side C vε (t0 - ε / 2) \ Hε) := by
        rw [← v76, ← measure_sdiff_null hline_vε]
        exact measure_mono v68
      have := ENNReal.toReal_mono v17 hm
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have heq := congrArg ENNReal.toReal v71
    rw [ENNReal.toReal_add hHε_fin v17] at heq
    have v236 := (abs_le.mp hbal).1
    have hKε2 : 0 < K * ε ^ 2 := by positivity
    have v70 : t0 = 3 * K * ε ^ 2 := rfl
    dsimp [Fv]
    linarith only [heq, v113, v236, hKε2, v70]
  have v189 : Fv (-t0) < (volume C).toReal / 2 := by
    let Pneg : Set Plane := {p : Plane | 1 / 4 ≤ py p ∧ py p ≤ 3 / 4 ∧
      ε * (py p - 1 / 2) - t0 ≤ px p ∧ px p ≤ ε * (py p - 1 / 2)}
    have v76 : volume Pneg = ENNReal.ofReal (t0 / 2) := by
      rw [Q27 (1 / 4) (3 / 4) (by norm_num) (fun y => ε * (y - 1 / 2) - t0)
        (fun y => ε * (y - 1 / 2)) (by fun_prop) (by fun_prop) (fun _ _ => by linarith only [v19])]
      congr 1
      have hf : (fun y : ℝ => ε * (y - 1 / 2) - (ε * (y - 1 / 2) - t0)) = fun _ => t0 := by ext y; ring
      rw [hf, intervalIntegral.integral_const, smul_eq_mul]; ring
    have v97 : volume {p : Plane | px p = ε * (py p - 1 / 2) - t0} = 0 := by
      convert Q25 vε hvε (-t0 - ε / 2) using 2
      ext p; simp only [mem_ofPred_eq, hvε_inner]; constructor <;> intro h <;> linarith
    have v68 : Pneg \ {p : Plane | px p = ε * (py p - 1 / 2) - t0} ⊆
        Hε \ OMA.S_mo_201359.side C vε (-t0 - ε / 2) := by
      intro p ⟨⟨hy1, hy2, hx1, hx2⟩, hxne⟩
      have v18 : ε * (py p - 1 / 2) - t0 < px p := lt_of_le_of_ne hx1 (Ne.symm hxne)
      have v35 : -δ₂ ≤ px p ∧ px p ≤ δ₂ := by
        have v65 : t0 ≤ 3 / 100 * δ₂ := by
          calc t0 = 3 * (K * ε) * ε := by dsimp [t0]; ring
            _ ≤ 3 * (1 / 100) * δ₂ := mul_le_mul (by linarith only [hKε]) hε_δ₂ hε.le (by norm_num)
            _ = 3 / 100 * δ₂ := by ring
        have h1 : -(ε / 4) ≤ ε * (py p - 1 / 2) := by nlinarith only [hε, hy1]
        have h2 : ε * (py p - 1 / 2) ≤ ε / 4 := by nlinarith only [hε, hy2]
        constructor <;> linarith only [hx1, hx2, h1, h2, v65, hε_δ₂, hδ₂]
      have hpC : p ∈ C := v157 p v35.1 v35.2 hy1 hy2
      rw [hHε_eq]
      refine ⟨⟨hpC, hx2⟩, fun h => ?_⟩
      have h2 := h.2; rw [hvε_inner] at h2; linarith only [v18, h2]
    have v51 : OMA.S_mo_201359.side C vε (-t0 - ε / 2) ⊆ Hε :=
      fun p hp => ⟨hp.1, by linarith only [hp.2, v19]⟩
    have v108 : volume (OMA.S_mo_201359.side C vε (-t0 - ε / 2)) ≠ ⊤ :=
      ne_top_of_le_ne_top hHε_fin (measure_mono v51)
    have v71 : volume Hε = volume (OMA.S_mo_201359.side C vε (-t0 - ε / 2)) +
        volume (Hε \ OMA.S_mo_201359.side C vε (-t0 - ε / 2)) := by
      have hm := hHε_meas.diff (Q5 hN.compact.measurableSet vε (-t0 - ε / 2))
      rw [← measure_union disjoint_sdiff_self_right hm, union_sdiff_cancel v51]
    have v17 : volume (Hε \ OMA.S_mo_201359.side C vε (-t0 - ε / 2)) ≠ ⊤ :=
      ne_top_of_le_ne_top hHε_fin (measure_mono sdiff_subset)
    have v113 : t0 / 2 ≤ (volume (Hε \ OMA.S_mo_201359.side C vε (-t0 - ε / 2))).toReal := by
      have hm : ENNReal.ofReal (t0 / 2) ≤ volume (Hε \ OMA.S_mo_201359.side C vε (-t0 - ε / 2)) := by
        rw [← v76, ← measure_sdiff_null v97]
        exact measure_mono v68
      have := ENNReal.toReal_mono v17 hm
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have heq := congrArg ENNReal.toReal v71
    rw [ENNReal.toReal_add v108 v17] at heq
    have v231 := (abs_le.mp hbal).2
    have hKε2 : 0 < K * ε ^ 2 := by positivity
    have v70 : t0 = 3 * K * ε ^ 2 := rfl
    dsimp [Fv]
    linarith only [heq, v113, v231, hKε2, v70]
  have hmid : (volume C).toReal / 2 ∈ Icc (Fv (-t0)) (Fv t0) := ⟨v189.le, v178.le⟩
  obtain ⟨tε, htε_mem, htε_eq⟩ := intermediate_value_Icc (by linarith only [v19] : -t0 ≤ t0) v122.continuousOn hmid
  exact ⟨tε, abs_le.mpr ⟨htε_mem.1, htε_mem.2⟩,
    (Q33 C hN.compact vε hvε (tε - ε / 2)).mpr htε_eq⟩

/-- Lemma 3.3: `0 ≤ aMinus C + bPlus C`. -/
lemma Q68 {C : Set Plane} (hN : Normalized C) : 0 ≤ aMinus C + Q12 C := by
  by_contra hneg
  push Not at hneg
  set η := -(aMinus C + Q12 C)
  have hη : 0 < η := by linarith
  obtain ⟨_, _, hbound_neg, hbound_pos⟩ := Q53 hN
  obtain ⟨δ₁, K, hδ₁, hK1, hKaM, _, _, hKbP, v3, hglob, hloc⟩ := Q54 hN
  have v6 : 0 < K := by linarith
  set δ₂ := min δ₁ (1 / (4 * K))
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ (by positivity)
  set ε := min δ₂ (min (1 / (100 * K)) (η / (40 * K ^ 2 + 4)))
  have hε : 0 < ε := lt_min hδ₂ (lt_min (by positivity) (by positivity))
  have hε_δ₂ : ε ≤ δ₂ := min_le_left _ _
  have hKε : K * ε ≤ 1 / 100 := by
    have h1 : ε ≤ 1 / (100 * K) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 v6.le
    have h3 : K * (1 / (100 * K)) = 1 / 100 := by field_simp
    linarith
  have hε_η : ε ≤ η / (40 * K ^ 2 + 4) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε_le1 : ε ≤ 1 / 100 := by nlinarith only [hK1, hKε, hε]
  let vε : Plane := mkP 1 (-ε)
  have hvε_inner : ∀ p : Plane, inner ℝ vε p = px p - ε * py p := fun p => by
    simp [vε, Q4]; ring
  obtain ⟨tε, htε_abs, hbis_ε⟩ :=
    Q61 hN hδ₁ hK1 v3 hglob hloc hε hε_δ₂ hKε
  have hchord_ge : 1 ≤ OMA.S_mo_201359.chordLength C vε (tε - ε / 2) :=
    hN.minimal vε (tε - ε / 2) hbis_ε
  -- Strict chord contraction
  let c_bd := max (3 / 4 : ℝ) (1 - (10 / 44) * η * ε)
  have hc_lt1 : c_bd < 1 := by
    have v94 : 0 < (10 / 44 : ℝ) * η * ε := by positivity
    exact max_lt (by norm_num) (by linarith only [v94])
  have v184 : 0 ≤ c_bd := le_trans (by norm_num) (le_max_left _ _)
  have v103 : ∀ q₁ ∈ {p ∈ C | inner ℝ vε p = tε - ε / 2},
      ∀ q₂ ∈ {p ∈ C | inner ℝ vε p = tε - ε / 2}, dist q₁ q₂ ≤ √c_bd := by
    have hord : ∀ q₁ ∈ {p ∈ C | inner ℝ vε p = tε - ε / 2},
        ∀ q₂ ∈ {p ∈ C | inner ℝ vε p = tε - ε / 2}, py q₁ ≤ py q₂ → dist q₁ q₂ ≤ √c_bd := by
      intro q₁ hq₁ q₂ hq₂ hy12
      have hx₁_eq : px q₁ = ε * (py q₁ - 1 / 2) + tε := by
        have := hq₁.2; rw [hvε_inner] at this; linarith only [this]
      have hx₂_eq : px q₂ = ε * (py q₂ - 1 / 2) + tε := by
        have := hq₂.2; rw [hvε_inner] at this; linarith only [this]
      have v199 : (px q₁ - px q₂) ^ 2 + (py q₁ - py q₂) ^ 2 = (1 + ε ^ 2) * (py q₂ - py q₁) ^ 2 := by
        rw [hx₁_eq, hx₂_eq]; ring
      refine Q10 (Real.sqrt_nonneg _) ?_
      rw [Real.sq_sqrt v184, v199]
      have hKε0 : 0 ≤ K * ε := by positivity
      have hKεsq : 3 * K ^ 2 * ε ^ 2 ≤ 3 / 10000 := by
        have : (K * ε) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hKε, hKε0]
        nlinarith only [this]
      have hy₂_rough : py q₂ ≤ 11 / 10 := by
        by_cases hyh : py q₂ ≤ 1 / 2
        · linarith only [hyh]
        · push Not at hyh
          have h1 := (hglob q₂ hq₂.1).2
          have habx : |px q₂| ≤ ε * (py q₂ - 1 / 2) + |tε| := by
            rw [hx₂_eq]
            calc |ε * (py q₂ - 1 / 2) + tε| ≤ |ε * (py q₂ - 1 / 2)| + |tε| := abs_add_le _ _
              _ = ε * (py q₂ - 1 / 2) + |tε| := by rw [abs_of_pos (mul_pos hε (by linarith only [hyh]))]
          have v84 : K * |px q₂| ≤ K * ε * (py q₂ - 1 / 2) + 3 * K ^ 2 * ε ^ 2 := by
            calc K * |px q₂| ≤ K * (ε * (py q₂ - 1 / 2) + |tε|) := mul_le_mul_of_nonneg_left habx v6.le
              _ ≤ K * (ε * (py q₂ - 1 / 2) + 3 * K * ε ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith only [htε_abs]) v6.le
              _ = K * ε * (py q₂ - 1 / 2) + 3 * K ^ 2 * ε ^ 2 := by ring
          have h2id : (1 - K * ε) * (py q₂ - 1 / 2) = py q₂ - 1 / 2 - K * ε * (py q₂ - 1 / 2) := by ring
          have h2 : (1 - K * ε) * (py q₂ - 1 / 2) ≤ 1 / 2 + 3 * K ^ 2 * ε ^ 2 := by
            linarith only [h1, v84, h2id]
          have h99 : (99 / 100 : ℝ) * (py q₂ - 1 / 2) ≤ (1 - K * ε) * (py q₂ - 1 / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hKε]) (by linarith only [hyh])
          linarith only [h2, hKεsq, h99]
      have hy₁_rough : -(1 / 10 : ℝ) ≤ py q₁ := by
        by_cases hyh : 1 / 2 ≤ py q₁
        · linarith only [hyh]
        · push Not at hyh
          have h1 := (hglob q₁ hq₁.1).1
          have habx : |px q₁| ≤ ε * (1 / 2 - py q₁) + |tε| := by
            rw [hx₁_eq]
            calc |ε * (py q₁ - 1 / 2) + tε| ≤ |ε * (py q₁ - 1 / 2)| + |tε| := abs_add_le _ _
              _ = ε * (1 / 2 - py q₁) + |tε| := by
                rw [abs_of_neg (mul_neg_of_pos_of_neg hε (by linarith only [hyh]))]; ring
          have v84 : K * |px q₁| ≤ K * ε * (1 / 2 - py q₁) + 3 * K ^ 2 * ε ^ 2 := by
            calc K * |px q₁| ≤ K * (ε * (1 / 2 - py q₁) + |tε|) := mul_le_mul_of_nonneg_left habx v6.le
              _ ≤ K * (ε * (1 / 2 - py q₁) + 3 * K * ε ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith only [htε_abs]) v6.le
              _ = K * ε * (1 / 2 - py q₁) + 3 * K ^ 2 * ε ^ 2 := by ring
          have h2id : (1 - K * ε) * (1 / 2 - py q₁) = 1 / 2 - py q₁ - K * ε * (1 / 2 - py q₁) := by ring
          have h2 : (1 - K * ε) * (1 / 2 - py q₁) ≤ 1 / 2 + 3 * K ^ 2 * ε ^ 2 := by
            linarith only [h1, v84, h2id]
          have h99 : (99 / 100 : ℝ) * (1 / 2 - py q₁) ≤ (1 - K * ε) * (1 / 2 - py q₁) :=
            mul_le_mul_of_nonneg_right (by linarith only [hKε]) (by linarith only [hyh])
          linarith only [h2, hKεsq, h99]
      by_cases hcase1 : py q₂ ≤ 3 / 4 ∨ 1 / 4 ≤ py q₁
      · have v39 : py q₂ - py q₁ ≤ 17 / 20 := by rcases hcase1 with h | h <;> linarith only [h, hy₁_rough, hy₂_rough]
        have h1 : (1 + ε ^ 2) * (py q₂ - py q₁) ^ 2 ≤ 3 / 4 := by
          have hnn : 0 ≤ py q₂ - py q₁ := by linarith only [hy12]
          have hεsq : ε ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hε, hε_le1]
          have hd2 : (py q₂ - py q₁) ^ 2 ≤ (17 / 20 : ℝ) ^ 2 := by nlinarith only [v39, hnn]
          nlinarith only [hεsq, hd2, sq_nonneg ε, sq_nonneg (py q₂ - py q₁)]
        exact le_trans h1 (le_max_left _ _)
      · push Not at hcase1
        obtain ⟨hy₂_gt, hy₁_lt⟩ := hcase1
        have h3K : 3 * K * ε ^ 2 ≤ (3 / 100) * ε := by nlinarith only [hKε, hε]
        have hx₂_pos : 0 < px q₂ := by
          nlinarith only [hx₂_eq, hy₂_gt, (abs_le.mp htε_abs).1, h3K, hε]
        have hx₁_neg : px q₁ < 0 := by
          nlinarith only [hx₁_eq, hy₁_lt, (abs_le.mp htε_abs).2, h3K, hε]
        have hq₂_bd : py q₂ ≤ 1 + Q12 C * px q₂ := (hbound_pos q₂ hq₂.1 hx₂_pos.le).2
        have hq₁_bd : aMinus C * px q₁ ≤ py q₁ := (hbound_neg q₁ hq₁.1 hx₁_neg.le).1
        have v87 : 99 / 100 ≤ 1 - Q12 C * ε := by nlinarith only [(abs_le.mp hKbP).2, hKε, hε]
        have v80 : 99 / 100 ≤ 1 - aMinus C * ε := by nlinarith only [(abs_le.mp hKaM).2, hKε, hε]
        have hq₂_lin : (1 - Q12 C * ε) * (py q₂ - 1) ≤ Q12 C / 2 * ε + Q12 C * tε := by
          rw [hx₂_eq] at hq₂_bd; linarith only [hq₂_bd]
        have hq₁_lin : -(aMinus C / 2) * ε + aMinus C * tε ≤ (1 - aMinus C * ε) * py q₁ := by
          rw [hx₁_eq] at hq₁_bd; linarith only [hq₁_bd]
        have v155 : 0 ≤ K ^ 2 * ε ^ 2 := by positivity
        have hy₂_ub : py q₂ - 1 ≤ Q12 C / 2 * ε + 5 * K ^ 2 * ε ^ 2 := by
          have hbt : Q12 C * tε ≤ 3 * K ^ 2 * ε ^ 2 := by
            calc Q12 C * tε ≤ |Q12 C * tε| := le_abs_self _
              _ = |Q12 C| * |tε| := abs_mul _ _
              _ ≤ K * (3 * K * ε ^ 2) := mul_le_mul hKbP htε_abs (abs_nonneg _) v6.le
              _ = 3 * K ^ 2 * ε ^ 2 := by ring
          have hB2 : (Q12 C * ε) ^ 2 ≤ K ^ 2 * ε ^ 2 := by
            have hab : |Q12 C * ε| ≤ K * ε := by
              rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_right hKbP hε.le
            nlinarith only [abs_le.mp hab]
          have h5E : (99 / 100 : ℝ) * (5 * K ^ 2 * ε ^ 2) ≤ (1 - Q12 C * ε) * (5 * K ^ 2 * ε ^ 2) :=
            mul_le_mul_of_nonneg_right v87 (by positivity)
          have v49 : (1 - Q12 C * ε) * (Q12 C / 2 * ε + 5 * K ^ 2 * ε ^ 2) -
              (Q12 C / 2 * ε + Q12 C * tε) =
              -(Q12 C * ε) ^ 2 / 2 + (1 - Q12 C * ε) * (5 * K ^ 2 * ε ^ 2) - Q12 C * tε := by ring
          have hkey : (1 - Q12 C * ε) * (py q₂ - 1) ≤
              (1 - Q12 C * ε) * (Q12 C / 2 * ε + 5 * K ^ 2 * ε ^ 2) := by
            linarith only [hq₂_lin, hbt, hB2, h5E, v49, v155]
          exact le_of_mul_le_mul_left hkey (by linarith only [v87])
        have hy₁_lb : -(aMinus C / 2) * ε - 5 * K ^ 2 * ε ^ 2 ≤ py q₁ := by
          have hat : -(3 * K ^ 2 * ε ^ 2) ≤ aMinus C * tε := by
            have : |aMinus C * tε| ≤ K * (3 * K * ε ^ 2) := by
              rw [abs_mul]; exact mul_le_mul hKaM htε_abs (abs_nonneg _) v6.le
            have h1 := (abs_le.mp this).1
            linarith only [h1]
          have hA2 : (aMinus C * ε) ^ 2 ≤ K ^ 2 * ε ^ 2 := by
            have hab : |aMinus C * ε| ≤ K * ε := by
              rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_right hKaM hε.le
            nlinarith only [abs_le.mp hab]
          have h5E : (99 / 100 : ℝ) * (5 * K ^ 2 * ε ^ 2) ≤ (1 - aMinus C * ε) * (5 * K ^ 2 * ε ^ 2) :=
            mul_le_mul_of_nonneg_right v80 (by positivity)
          have v49 : -(aMinus C / 2) * ε + aMinus C * tε -
              (1 - aMinus C * ε) * (-(aMinus C / 2) * ε - 5 * K ^ 2 * ε ^ 2) =
              -(aMinus C * ε) ^ 2 / 2 + (1 - aMinus C * ε) * (5 * K ^ 2 * ε ^ 2) + aMinus C * tε := by ring
          have hkey : (1 - aMinus C * ε) * (-(aMinus C / 2) * ε - 5 * K ^ 2 * ε ^ 2) ≤
              (1 - aMinus C * ε) * py q₁ := by
            linarith only [hq₁_lin, hat, hA2, h5E, v49, v155]
          exact le_of_mul_le_mul_left hkey (by linarith only [v80])
        have v39 : py q₂ - py q₁ ≤ 1 - (η / 4) * ε := by
          have h10 : 10 * K ^ 2 * ε ≤ η / 4 := by
            have := mul_le_mul_of_nonneg_left hε_η (show (0 : ℝ) ≤ 40 * K ^ 2 + 4 by positivity)
            rw [mul_div_cancel₀ _ (by positivity)] at this
            linarith only [this, hε]
          have h10ε : 10 * K ^ 2 * ε ^ 2 ≤ (η / 4) * ε := by nlinarith only [h10, hε]
          have hη_def : aMinus C + Q12 C = -η := by dsimp [η]; ring
          have v90 : Q12 C / 2 * ε + aMinus C / 2 * ε = -(η / 2) * ε := by
            nlinarith only [hη_def, hε]
          linarith only [hy₂_ub, hy₁_lb, h10ε, v90]
        have h44 : (44 : ℝ) ≤ 40 * K ^ 2 + 4 := by nlinarith only [hK1]
        have hε_le_η : ε ≤ η / 44 :=
          le_trans hε_η (div_le_div_of_nonneg_left hη.le (by norm_num) h44)
        have v197 : (1 + ε ^ 2) * (py q₂ - py q₁) ^ 2 ≤ 1 - (10 / 44) * η * ε := by
          have hnn : 0 ≤ py q₂ - py q₁ := by linarith only [hy12]
          have hsq : (py q₂ - py q₁) ^ 2 ≤ (1 - (η / 4) * ε) ^ 2 := by nlinarith only [hnn, v39]
          have hη_le : η ≤ 2 * K := by dsimp [η]; linarith only [(abs_le.mp hKaM).1, (abs_le.mp hKbP).1]
          have hηε_le : (η / 4) * ε ≤ 1 := by nlinarith only [hη_le, hKε, hε]
          have hηε_nn : 0 ≤ (η / 4) * ε := by positivity
          have v205 : (1 - (η / 4) * ε) ^ 2 ≤ 1 - (η / 4) * ε := by nlinarith only [hηε_le, hηε_nn]
          have h1 : (1 + ε ^ 2) * (py q₂ - py q₁) ^ 2 ≤ (1 + ε ^ 2) * (1 - (η / 4) * ε) :=
            mul_le_mul_of_nonneg_left (le_trans hsq v205) (by positivity)
          have hε2_le : ε ^ 2 ≤ (η / 44) * ε := by nlinarith only [hε_le_η, hε]
          have v105 : 0 ≤ (η / 4) * ε * ε ^ 2 := by positivity
          have v174 : (1 + ε ^ 2) * (1 - (η / 4) * ε) =
              1 - (η / 4) * ε + ε ^ 2 - (η / 4) * ε * ε ^ 2 := by ring
          linarith only [h1, v174, hε2_le, v105]
        exact le_trans v197 (le_max_right _ _)
    intro q₁ hq₁ q₂ hq₂
    rcases le_total (py q₁) (py q₂) with h | h
    · exact hord q₁ hq₁ q₂ hq₂ h
    · rw [dist_comm]; exact hord q₂ hq₂ q₁ hq₁ h
  have hdiam_le : OMA.S_mo_201359.chordLength C vε (tε - ε / 2) ≤ √c_bd :=
    Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) v103
  have hsqrt_lt : √c_bd < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  linarith

/-- Horizontal reflection `(-x, y)` preserves `Normalized`. -/
noncomputable def Q2 : Plane ≃ₗᵢ[ℝ] Plane :=
  { toLinearEquiv :=
      { toFun := fun p => mkP (-px p) (py p)
        map_add' := fun p q => by
          apply Q1
          · simp; ring
          · simp
        map_smul' := fun c p => by apply Q1 <;> simp
        invFun := fun p => mkP (-px p) (py p)
        left_inv := fun p => by apply Q1 <;> simp
        right_inv := fun p => by apply Q1 <;> simp }
    norm_map' := fun p => by
      change ‖mkP (-px p) (py p)‖ = ‖p‖
      have hsq : ‖mkP (-px p) (py p)‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [Q13, Q13]; simp
      nlinarith [norm_nonneg (mkP (-px p) (py p)), norm_nonneg p] }

@[simp] lemma Q76 (p : Plane) : Q2 p = mkP (-px p) (py p) := rfl

lemma Q62 (p : Plane) : Q2 (Q2 p) = p := by
  apply Q1 <;> simp

lemma Q65 {C : Set Plane} (hN : Normalized C) :
    Normalized (Q2 '' C) := by
  have hmp := Q2.measurePreserving
  have v137 : ∀ S : Set Plane, Q2 '' S = Q2 ⁻¹' S := by
    intro S; ext x; constructor
    · rintro ⟨y, hy, rfl⟩; show Q2 (Q2 y) ∈ S; rwa [Q62]
    · intro hx; exact ⟨Q2 x, hx, Q62 x⟩
  have v62 : ∀ S : Set Plane, MeasurableSet S → volume (Q2 '' S) = volume S := by
    intro S hS; rw [v137]; exact hmp.measure_preimage hS.nullMeasurableSet
  have v4 : ∀ u x : Plane, inner ℝ u (Q2 x) = inner ℝ (Q2 u) x := fun u x => by
    simp [Q4]
  have v63 : ∀ u s, OMA.S_mo_201359.bisects (Q2 '' C) u s ↔
      OMA.S_mo_201359.bisects C (Q2 u) s := by
    intro u s
    have v220 : OMA.S_mo_201359.side (Q2 '' C) u s =
        Q2 '' OMA.S_mo_201359.side C (Q2 u) s := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, ⟨hy, by rwa [← v4]⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rwa [v4]⟩
    have hopp : OMA.S_mo_201359.opposite (Q2 '' C) u s =
        Q2 '' OMA.S_mo_201359.opposite C (Q2 u) s := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, ⟨hy, by rwa [← v4]⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rwa [v4]⟩
    have hm1 := Q5 hN.compact.measurableSet (Q2 u) s
    have hm2 := Q21 hN.compact.measurableSet (Q2 u) s
    simp only [OMA.S_mo_201359.bisects, v220, hopp, v62 _ hm1, v62 _ hm2]
    constructor <;> rintro ⟨hu, heq⟩
    · exact ⟨fun h => hu (Q2.map_eq_zero_iff.mp h), heq⟩
    · exact ⟨fun h => hu (by rw [h, map_zero]), heq⟩
  refine
    { compact := hN.compact.image Q2.continuous
      convex := hN.convex.linear_image Q2.toLinearMap
      int_ne := by
        obtain ⟨x, hx⟩ := hN.int_ne
        have v116 : IsOpen (Q2 '' interior C) :=
          Q2.toHomeomorph.isOpenMap _ isOpen_interior
        have hsub : Q2 '' interior C ⊆ Q2 '' C := image_mono interior_subset
        exact ⟨Q2 x, interior_maximal hsub v116 ⟨x, hx, rfl⟩⟩
      bisect_zero := by
        rw [v63]
        have hneg : Q2 (mkP 1 0) = -(mkP 1 0) := by apply Q1 <;> simp
        rw [hneg]
        obtain ⟨h10, heq⟩ := hN.bisect_zero
        refine ⟨neg_ne_zero.mpr h10, ?_⟩
        have hs1 : OMA.S_mo_201359.side C (-(mkP 1 0)) 0 = OMA.S_mo_201359.opposite C (mkP 1 0) 0 := by
          ext p; simp [OMA.S_mo_201359.side, OMA.S_mo_201359.opposite, inner_neg_left]
        have hs2 : OMA.S_mo_201359.opposite C (-(mkP 1 0)) 0 = OMA.S_mo_201359.side C (mkP 1 0) 0 := by
          ext p; simp [OMA.S_mo_201359.side, OMA.S_mo_201359.opposite, inner_neg_left]
        rw [hs1, hs2, heq]
      chord_eq := by
        ext p
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hpx⟩
          have hqx : px q = 0 := by simp at hpx; linarith
          have hqS : q ∈ {p ∈ C | px p = 0} := ⟨hq, hqx⟩
          rw [hN.chord_eq] at hqS
          exact ⟨hpx, hqS.2.1, hqS.2.2⟩
        · rintro ⟨hpx, hy0, hy1⟩
          have hpS : p ∈ {p ∈ C | px p = 0} := by rw [hN.chord_eq]; exact ⟨hpx, hy0, hy1⟩
          refine ⟨⟨p, hpS.1, ?_⟩, hpx⟩
          apply Q1 <;> simp [hpx]
      minimal := fun v s hbis => by
        rw [v63] at hbis
        have hch : {p ∈ Q2 '' C | inner ℝ v p = s} =
            Q2 '' {p ∈ C | inner ℝ (Q2 v) p = s} := by
          ext p; constructor
          · rintro ⟨⟨q, hq, rfl⟩, heq⟩; exact ⟨q, ⟨hq, by rwa [← v4]⟩, rfl⟩
          · rintro ⟨q, ⟨hq, heq⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, by rwa [v4]⟩
        rw [OMA.S_mo_201359.chordLength, hch, Q2.isometry.diam_image]
        exact hN.minimal (Q2 v) s hbis }

lemma Q66 (C : Set Plane) (x : ℝ) : fBot (Q2 '' C) x = fBot C (-x) := by
  unfold fBot
  congr 1; ext y; constructor
  · rintro ⟨q, hq, heq⟩
    have : q = mkP (-x) y := by
      have h1 := congrArg px heq; have h2 := congrArg py heq
      simp at h1 h2; apply Q1 <;> simp <;> linarith
    show mkP (-x) y ∈ C
    rwa [← this]
  · intro h; exact ⟨mkP (-x) y, h, by apply Q1 <;> simp⟩

lemma Q67 (C : Set Plane) (x : ℝ) : gTop (Q2 '' C) x = gTop C (-x) := by
  unfold gTop
  congr 1; ext y; constructor
  · rintro ⟨q, hq, heq⟩
    have : q = mkP (-x) y := by
      have h1 := congrArg px heq; have h2 := congrArg py heq
      simp at h1 h2; apply Q1 <;> simp <;> linarith
    show mkP (-x) y ∈ C
    rwa [← this]
  · intro h; exact ⟨mkP (-x) y, h, by apply Q1 <;> simp⟩

lemma Q72 (C : Set Plane) : aMinus (Q2 '' C) = -Q58 C := by
  unfold aMinus Q58
  rw [← Real.sSup_neg]
  congr 1; ext q
  simp only [Set.mem_neg, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, ⟨y, hy⟩, rfl⟩
    refine ⟨-x, by linarith, ?_, ?_⟩
    · rcases hy with ⟨p, hp, heq⟩
      refine ⟨y, ?_⟩
      have h1 := congrArg px heq; have h2 := congrArg py heq
      simp at h1 h2
      have : mkP (-x) y = p := by apply Q1 <;> simp <;> linarith
      rwa [this]
    · rw [Q66]; ring
  · rintro ⟨x, hx, ⟨y, hy⟩, hq⟩
    refine ⟨-x, by linarith, ⟨y, mkP x y, hy, by apply Q1 <;> simp⟩, ?_⟩
    rw [Q66, neg_neg]
    have hq' : q = -(fBot C x / x) := by linarith
    rw [hq']; ring

lemma Q73 (C : Set Plane) : Q12 (Q2 '' C) = -Q46 C := by
  unfold Q12 Q46
  rw [← Real.sSup_neg]
  congr 1; ext q
  simp only [Set.mem_neg, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, ⟨y, hy⟩, rfl⟩
    refine ⟨-x, by linarith, ?_, ?_⟩
    · rcases hy with ⟨p, hp, heq⟩
      refine ⟨y, ?_⟩
      have h1 := congrArg px heq; have h2 := congrArg py heq
      simp at h1 h2
      have : mkP (-x) y = p := by apply Q1 <;> simp <;> linarith
      rwa [this]
    · rw [Q67]; ring
  · rintro ⟨x, hx, ⟨y, hy⟩, hq⟩
    refine ⟨-x, by linarith, ⟨y, mkP x y, hy, by apply Q1 <;> simp⟩, ?_⟩
    rw [Q67, neg_neg]
    have hq' : q = -((gTop C x - 1) / x) := by linarith
    rw [hq']; ring

/-- Theorem 3.4: Symmetric supporting wedge `s * x ≤ y ≤ 1 - s * x` with `|s| ≤ 1`. -/
lemma Q48 {C : Set Plane} (hN : Normalized C) :
    ∃ s : ℝ, |s| ≤ 1 ∧ ∀ p ∈ C, s * px p ≤ py p ∧ py p ≤ 1 - s * px p := by
  obtain ⟨ha_le, hb_le, hneg, hpos⟩ := Q53 hN
  have ht1 : 0 ≤ aMinus C + Q12 C := Q68 hN
  have ht2 : 0 ≤ aMinus (Q2 '' C) + Q12 (Q2 '' C) := Q68 (Q65 hN)
  rw [Q72, Q73] at ht2
  -- Chain: 0 ≤ aMinus + bPlus ≤ aPlus + bMinus ≤ 0
  set s := aMinus C
  have v218 : Q58 C = s := by linarith
  have v177 : Q12 C = -s := by linarith
  have v179 : Q46 C = -s := by linarith
  have v1 : ∀ p ∈ C, s * px p ≤ py p ∧ py p ≤ 1 - s * px p := by
    intro p hp
    rcases le_total (px p) 0 with hx | hx
    · obtain ⟨h1, h2⟩ := hneg p hp hx
      rw [v179] at h2; exact ⟨h1, by linarith⟩
    · obtain ⟨h1, h2⟩ := hpos p hp hx
      rw [v218] at h1; rw [v177] at h2; exact ⟨h1, by linarith⟩
  have v43 : (1 / 4 : ℝ) ≤ (volume {p ∈ C | px p ≤ 0}).toReal ∧
      (1 / 4 : ℝ) ≤ (volume {p ∈ C | 0 ≤ px p}).toReal := by
    have harea := Q35 hN
    obtain ⟨h1, h2⟩ := Q23 hN
    exact ⟨by linarith, by linarith⟩
  have v11 : |s| ≤ 1 := by
    rw [abs_le]
    constructor
    · by_contra hlt
      push Not at hlt
      have v77 : s < 0 := by linarith
      let Tri : Set Plane := {p : Plane | 1 / (2 * s) ≤ px p ∧ px p ≤ 0 ∧
        s * px p ≤ py p ∧ py p ≤ 1 - s * px p}
      have hsub : {p ∈ C | px p ≤ 0} ⊆ Tri := by
        intro p ⟨hpC, hpx⟩
        obtain ⟨h1, h2⟩ := v1 p hpC
        have h3 : 2 * s * px p ≤ 1 := by linarith
        have h4 : 1 / (2 * s) ≤ px p := by
          rw [div_le_iff_of_neg (by linarith)]; linarith
        exact ⟨h4, hpx, h1, h2⟩
      have v34 : volume Tri = ENNReal.ofReal (-1 / (4 * s)) := by
        rw [Q20 (1 / (2 * s)) 0 (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
          (fun x => s * x) (fun x => 1 - s * x) (by fun_prop) (by fun_prop) (fun x hx => by
            have := (div_le_iff_of_neg (by linarith : 2 * s < 0)).mp hx.1; linarith)]
        congr 1
        have hf : (fun x : ℝ => 1 - s * x - s * x) = fun x => (-2 * s) * x + 1 := by ext x; ring
        rw [hf, Q9]
        have hsne : s ≠ 0 := v77.ne
        field_simp; ring
      have v37 : volume {p ∈ C | px p ≤ 0} ≤ ENNReal.ofReal (-1 / (4 * s)) := by
        rw [← v34]; exact measure_mono hsub
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top v37
      rw [ENNReal.toReal_ofReal (div_nonneg_of_nonpos (by norm_num) (by linarith))] at hle
      have h14 : 1 / 4 ≤ -1 / (4 * s) := le_trans v43.1 hle
      have := mul_le_mul_of_nonpos_right h14 (show 4 * s ≤ 0 by linarith)
      rw [div_mul_cancel₀ _ (by linarith : 4 * s ≠ 0)] at this
      linarith
    · by_contra hgt
      push Not at hgt
      have v16 : 0 < s := by linarith
      let Tri : Set Plane := {p : Plane | 0 ≤ px p ∧ px p ≤ 1 / (2 * s) ∧
        s * px p ≤ py p ∧ py p ≤ 1 - s * px p}
      have hsub : {p ∈ C | 0 ≤ px p} ⊆ Tri := by
        intro p ⟨hpC, hpx⟩
        obtain ⟨h1, h2⟩ := v1 p hpC
        have h3 : 2 * s * px p ≤ 1 := by linarith
        have h4 : px p ≤ 1 / (2 * s) := (le_div_iff₀ (by linarith)).mpr (by linarith)
        exact ⟨hpx, h4, h1, h2⟩
      have v34 : volume Tri = ENNReal.ofReal (1 / (4 * s)) := by
        rw [Q20 0 (1 / (2 * s)) (by positivity)
          (fun x => s * x) (fun x => 1 - s * x) (by fun_prop) (by fun_prop) (fun x hx => by
            have := (le_div_iff₀ (by linarith : 0 < 2 * s)).mp hx.2; linarith)]
        congr 1
        have hf : (fun x : ℝ => 1 - s * x - s * x) = fun x => (-2 * s) * x + 1 := by ext x; ring
        rw [hf, Q9]
        have hsne : s ≠ 0 := v16.ne'
        field_simp; ring
      have v37 : volume {p ∈ C | 0 ≤ px p} ≤ ENNReal.ofReal (1 / (4 * s)) := by
        rw [← v34]; exact measure_mono hsub
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top v37
      rw [ENNReal.toReal_ofReal (by positivity)] at hle
      have h14 : 1 / 4 ≤ 1 / (4 * s) := le_trans v43.2 hle
      have := mul_le_mul_of_nonneg_right h14 (show 0 ≤ 4 * s by linarith)
      rw [div_mul_cancel₀ _ (by linarith : 4 * s ≠ 0)] at this
      linarith
  exact ⟨s, v11, v1⟩

/-! ### Step 4 & 5: Left-width, explicit interior disk, and all ball-area cases -/

lemma Q49 (p c : Plane) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ENNReal.ofReal ((r₁ / r₂) ^ 2) * volume (Metric.closedBall p r₂) =
      volume (Metric.closedBall c r₁) := by
  rw [Measure.addHaar_closedBall volume p hr₂.le, Measure.addHaar_closedBall volume c hr₁.le,
    Q47, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- Helper for Step 5: `volume (Cplus ∩ B) ≤ K * volume (Cminus ∩ B)` with `K ≤ 102399` implies the main bound. -/
lemma Q26 {C : Set Plane} (hN : Normalized C) (p : Plane) (r : ℝ)
    {K : ℝ} (hK0 : 0 ≤ K) (hKbd : K ≤ 102399)
    (hle : volume ({q ∈ C | 0 ≤ px q} ∩ Metric.closedBall p r) ≤
      ENNReal.ofReal K * volume ({q ∈ C | px q ≤ 0} ∩ Metric.closedBall p r)) :
    ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r) ≤
      volume ({q ∈ C | px q ≤ 0} ∩ Metric.closedBall p r) := by
  let Cminus : Set Plane := {q ∈ C | px q ≤ 0}
  let Cplus  : Set Plane := {q ∈ C | 0 ≤ px q}
  have v120 : volume (C ∩ Metric.closedBall p r) =
      volume (Cminus ∩ Metric.closedBall p r) + volume (Cplus ∩ Metric.closedBall p r) := by
    have h10 : mkP 1 0 ≠ 0 := by intro h; have := congrArg px h; simp at this
    have h := Q29 (C ∩ Metric.closedBall p r)
      (hN.compact.measurableSet.inter Metric.isClosed_closedBall.measurableSet) (mkP 1 0) h10 0
    have e1 : OMA.S_mo_201359.side (C ∩ Metric.closedBall p r) (mkP 1 0) 0 =
        Cminus ∩ Metric.closedBall p r := by
      ext q; simp [OMA.S_mo_201359.side, Cminus, Q4]; tauto
    have e2 : OMA.S_mo_201359.opposite (C ∩ Metric.closedBall p r) (mkP 1 0) 0 =
        Cplus ∩ Metric.closedBall p r := by
      ext q; simp [OMA.S_mo_201359.opposite, Cplus, Q4]; tauto
    rw [e1, e2] at h; exact h.symm
  rw [v120]
  have hsum : volume (Cminus ∩ Metric.closedBall p r) + volume (Cplus ∩ Metric.closedBall p r) ≤
      ENNReal.ofReal (1 + K) * volume (Cminus ∩ Metric.closedBall p r) := by
    calc volume (Cminus ∩ Metric.closedBall p r) + volume (Cplus ∩ Metric.closedBall p r)
        ≤ 1 * volume (Cminus ∩ Metric.closedBall p r) +
            ENNReal.ofReal K * volume (Cminus ∩ Metric.closedBall p r) := by
          rw [one_mul]; gcongr
      _ = (ENNReal.ofReal 1 + ENNReal.ofReal K) * volume (Cminus ∩ Metric.closedBall p r) := by
          rw [ENNReal.ofReal_one, add_mul]
      _ = ENNReal.ofReal (1 + K) * volume (Cminus ∩ Metric.closedBall p r) := by
          rw [← ENNReal.ofReal_add zero_le_one hK0]
  have hle1 : ENNReal.ofReal ((1 / 102400 : ℝ) * (1 + K)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ENNReal.ofReal (1 / 102400 : ℝ) *
        (volume (Cminus ∩ Metric.closedBall p r) + volume (Cplus ∩ Metric.closedBall p r))
      ≤ ENNReal.ofReal (1 / 102400 : ℝ) *
        (ENNReal.ofReal (1 + K) * volume (Cminus ∩ Metric.closedBall p r)) := by gcongr
    _ = ENNReal.ofReal ((1 / 102400 : ℝ) * (1 + K)) * volume (Cminus ∩ Metric.closedBall p r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ 1 * volume (Cminus ∩ Metric.closedBall p r) := by gcongr
    _ = volume (Cminus ∩ Metric.closedBall p r) := one_mul _

/-- Case 5.1: `0 < r ≤ 4` via explicit interior disk `D₀ = closedBall c₀ (1/40)` and homothety `r/8`. -/
lemma Q50 {C : Set Plane} (hN : Normalized C)
    {p Q : Plane} {r s w : ℝ} (hr : 0 < r) (hr4 : r ≤ 4)
    (hp : p ∈ {q ∈ C | px q ≤ 0}) (v20 : -r ≤ px p)
    (v11 : |s| ≤ 1) (v1 : ∀ q ∈ C, s * px q ≤ py q ∧ py q ≤ 1 - s * px q)
    (hQ_mem : Q ∈ {q ∈ C | px q ≤ 0}) (hw_def : w = -px Q) (v115 : (1 / 5 : ℝ) < w) :
    ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r) ≤
      volume ({q ∈ C | px q ≤ 0} ∩ Metric.closedBall p r) := by
  let Cminus : Set Plane := {q ∈ C | px q ≤ 0}
  have v0 : Convex ℝ Cminus := by
    intro x hx y hy a b ha hb hab
    refine ⟨hN.convex hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Q19, Q8]
    nlinarith [hx.2, hy.2]
  have hA : mkP 0 0 ∈ Cminus := ⟨Q3 hN le_rfl (by norm_num), le_rfl⟩
  have hB : mkP 0 1 ∈ Cminus := ⟨Q3 hN (by norm_num) le_rfl, le_rfl⟩
  have hM : mkP 0 (1 / 2) ∈ Cminus := ⟨Q3 hN (by norm_num) (by norm_num), le_rfl⟩
  have v33 : -1 ≤ s := (abs_le.mp v11).1
  have v7 : s ≤ 1 := (abs_le.mp v11).2
  have v2 : 0 < w := by linarith
  have hQ_y : -w ≤ py Q ∧ py Q ≤ 1 + w := by
    obtain ⟨h1, h2⟩ := v1 Q hQ_mem.1
    have hQx : px Q = -w := by linarith
    rw [hQx] at h1 h2
    exact ⟨by nlinarith, by nlinarith⟩
  let lam0 := (1 / 5 : ℝ) / w
  have v25 : 0 ≤ lam0 := by positivity
  have hlam0_le1 : lam0 ≤ 1 := (div_le_one v2).mpr v115.le
  let Q0 : Plane := (1 - lam0) • mkP 0 (1 / 2) + lam0 • Q
  have v151 : Q0 ∈ Cminus := v0 hM hQ_mem (by linarith) v25 (by ring)
  have v212 : px Q0 = -(1 / 5 : ℝ) := by
    simp only [Q0, Q19, Q8, Q16, lam0]
    have hQx : px Q = -w := by linarith
    rw [hQx, mul_zero, zero_add, mul_neg, div_mul_cancel₀ _ v2.ne']
  set y0s := py Q0
  have v14 : -(1 / 5 : ℝ) ≤ y0s ∧ y0s ≤ 6 / 5 := by
    have v140 : y0s = (1 - lam0) * (1 / 2) + lam0 * py Q := by simp [y0s, Q0]
    have hlw : lam0 * w = 1 / 5 := div_mul_cancel₀ _ v2.ne'
    rw [v140]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hQ_y.1 v25; linarith
    · have h1 := mul_le_mul_of_nonneg_left hQ_y.2 v25; linarith
  let c0 : Plane := mkP (-(1 / 10 : ℝ)) (1 / 4 + y0s / 2)
  have v129 : Metric.closedBall c0 (1 / 40 : ℝ) ⊆ Cminus := by
    intro z hz
    have hdz : dist z c0 ≤ 1 / 40 := Metric.mem_closedBall.mp hz
    have hu : |px z - (-(1 / 10 : ℝ))| ≤ 1 / 40 := by
      have := Q36 (z - c0)
      rw [← dist_eq_norm, Q52] at this
      simpa [c0] using le_trans this hdz
    have hv : |py z - (1 / 4 + y0s / 2)| ≤ 1 / 40 := by
      have := Q55 (z - c0)
      rw [← dist_eq_norm, Q63] at this
      simpa [c0] using le_trans this hdz
    set u := px z + 1 / 10
    set v := py z - (1 / 4 + y0s / 2)
    have v85 : -(1 / 40 : ℝ) ≤ u ∧ u ≤ 1 / 40 := by
      have := abs_le.mp hu; dsimp [u]; constructor <;> linarith
    have v165 : -(1 / 40 : ℝ) ≤ v ∧ v ≤ 1 / 40 := abs_le.mp hv
    set lQ := -5 * px z
    set lB := py z + 5 * y0s * px z
    set lA := 1 - lB - lQ
    have hlQ_eq : lQ = 1 / 2 - 5 * u := by dsimp [lQ, u]; ring
    have v198 : lB = 1 / 4 + v + 5 * y0s * u := by dsimp [lB, u, v]; ring
    have v181 : lA = 1 / 4 - v + 5 * (1 - y0s) * u := by dsimp [lA, lB, lQ, u, v]; ring
    have hlQ_pos : 3 / 8 ≤ lQ := by linarith
    have hlB_pos : 3 / 40 ≤ lB := by nlinarith only [v198, v14.1, v14.2, v85.1, v85.2, v165.1]
    have hlA_pos : 3 / 40 ≤ lA := by nlinarith only [v181, v14.1, v14.2, v85.1, v85.2, v165.2]
    have v232 : z = lA • mkP 0 0 + lB • mkP 0 1 + lQ • Q0 := by
      apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18, v212]
      · dsimp [lQ]; ring
      · change py z = lA * 0 + lB * 1 + lQ * y0s
        dsimp [lB, lQ]; ring
    rw [v232]
    have h1lQ : 0 < 1 - lQ := by linarith
    let m := (lA / (1 - lQ)) • mkP 0 0 + (lB / (1 - lQ)) • mkP 0 1
    have hm : m ∈ Cminus := v0 hA hB (div_nonneg (by linarith) h1lQ.le)
      (div_nonneg (by linarith) h1lQ.le) (by
        rw [← add_div, show lA + lB = 1 - lQ by dsimp [lA]; ring, div_self h1lQ.ne'])
    have v56 : lA • mkP 0 0 + lB • mkP 0 1 + lQ • Q0 = (1 - lQ) • m + lQ • Q0 := by
      apply Q1 <;> simp only [m, Q19, Q28, Q8, Q11, Q16, Q18]
      · ring
      · simp only [mul_zero, zero_add, mul_one]; rw [mul_div_cancel₀ _ h1lQ.ne']
    rw [v56]
    exact v0 hm v151 h1lQ.le (by linarith) (by ring)
  have v83 : -4 ≤ py p ∧ py p ≤ 5 := by
    obtain ⟨h1, h2⟩ := v1 p hp.1
    have hpx4 : -4 ≤ px p := by linarith
    exact ⟨by nlinarith only [h1, v33, v7, hp.2, hpx4],
      by nlinarith only [h2, v33, v7, hp.2, hpx4]⟩
  have hpc0 : dist p c0 < 7 := by
    have hsq : dist p c0 ^ 2 < 7 ^ 2 := by
      rw [Q39]
      simp only [c0, Q16, Q18]
      have hpx4 : -4 ≤ px p := by linarith
      nlinarith only [hp.2, hpx4, v83.1, v83.2, v14.1, v14.2]
    nlinarith only [hsq, dist_nonneg (x := p) (y := c0)]
  set lam := r / 8
  have v12 : 0 < lam := by positivity
  have hlam_le1 : lam ≤ 1 := by dsimp [lam]; linarith
  let c_lam : Plane := (1 - lam) • p + lam • c0
  have v88 : Metric.closedBall c_lam (r / 320) ⊆ Cminus ∩ Metric.closedBall p r := by
    intro z hz
    have hdz : dist z c_lam ≤ r / 320 := Metric.mem_closedBall.mp hz
    let wpt : Plane := c0 + lam⁻¹ • (z - c_lam)
    have v78 : wpt ∈ Metric.closedBall c0 (1 / 40 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : wpt - c0 = lam⁻¹ • (z - c_lam) := by simp [wpt]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr v12.le), ← dist_eq_norm]
      have h1 : lam⁻¹ * dist z c_lam ≤ lam⁻¹ * (r / 320) :=
        mul_le_mul_of_nonneg_left hdz (inv_nonneg.mpr v12.le)
      have h2 : lam⁻¹ * (r / 320) = 1 / 40 := by dsimp [lam]; field_simp; ring
      linarith
    have v29 : z = (1 - lam) • p + lam • wpt := by
      simp only [wpt, smul_add, smul_inv_smul₀ v12.ne', c_lam]
      abel
    refine ⟨?_, ?_⟩
    · rw [v29]
      exact v0 hp (v129 v78) (by linarith) v12.le (by ring)
    · rw [Metric.mem_closedBall, v29, dist_eq_norm]
      have hsub : (1 - lam) • p + lam • wpt - p = lam • (wpt - p) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg v12.le, ← dist_eq_norm]
      have htri : dist wpt p ≤ dist wpt c0 + dist c0 p := dist_triangle wpt c0 p
      have hdw : dist wpt c0 ≤ 1 / 40 := Metric.mem_closedBall.mp v78
      rw [dist_comm c0 p] at htri
      have : dist wpt p < 8 := by linarith
      dsimp [lam]; nlinarith only [this, hr]
  have v82 := Q49 p c_lam (show 0 < r / 320 by positivity) hr
  have v75 : (r / 320 / r) ^ 2 = (1 / 102400 : ℝ) := by field_simp; norm_num
  rw [v75] at v82
  calc ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r)
      ≤ ENNReal.ofReal (1 / 102400 : ℝ) * volume (Metric.closedBall p r) := by
        have := measure_mono (μ := volume) (inter_subset_right (s := C) (t := Metric.closedBall p r))
        gcongr
    _ = volume (Metric.closedBall c_lam (r / 320)) := v82
    _ ≤ volume (Cminus ∩ Metric.closedBall p r) := measure_mono v88

/-- Case 5.2: `r > 4` and `s ≤ 0`. -/
lemma Q38 {C : Set Plane} (hN : Normalized C)
    {p Q : Plane} {r s w : ℝ} (hr : 0 < r) (hr4 : 4 < r)
    (hp : p ∈ {q ∈ C | px q ≤ 0}) (v20 : -r ≤ px p)
    (hs0 : s ≤ 0) (v1 : ∀ q ∈ C, s * px q ≤ py q ∧ py q ≤ 1 - s * px q)
    (hQ_mem : Q ∈ {q ∈ C | px q ≤ 0}) (hw_def : w = -px Q)
    (v23 : ∀ q ∈ {q ∈ C | px q ≤ 0}, -w ≤ px q) (v2 : 0 < w) :
    ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r) ≤
      volume ({q ∈ C | px q ≤ 0} ∩ Metric.closedBall p r) := by
  let Cminus : Set Plane := {q ∈ C | px q ≤ 0}
  let Cplus  : Set Plane := {q ∈ C | 0 ≤ px q}
  have v0 : Convex ℝ Cminus := by
    intro x hx y hy a b ha hb hab
    refine ⟨hN.convex hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Q19, Q8]
    nlinarith [hx.2, hy.2]
  have hA : mkP 0 0 ∈ Cminus := ⟨Q3 hN le_rfl (by norm_num), le_rfl⟩
  have hB : mkP 0 1 ∈ Cminus := ⟨Q3 hN (by norm_num) le_rfl, le_rfl⟩
  have v15 : ∀ q ∈ Cminus, 0 ≤ py q ∧ py q ≤ 1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := v1 q hq.1
    have hsq : 0 ≤ s * px q := mul_nonneg_of_nonpos_of_nonpos hs0 hq.2
    exact ⟨by linarith, by linarith⟩
  have v175 : (-s) * w ≤ 1 / 2 := by
    obtain ⟨h1, h2⟩ := v1 Q hQ_mem.1
    have hQx : px Q = -w := by linarith
    rw [hQx] at h1 h2; linarith
  by_cases hw_half : w ≤ r / 2
  · have hsub : Cminus ⊆ Metric.closedBall p r := by
      intro q hq
      refine Metric.mem_closedBall.mpr (Q10 hr.le ?_)
      have hqx : -w ≤ px q ∧ px q ≤ 0 := ⟨v23 q hq, hq.2⟩
      have hpx : -w ≤ px p ∧ px p ≤ 0 := ⟨v23 p hp, hp.2⟩
      have hqy := v15 q hq
      have hpy := v15 p hp
      nlinarith only [hqx.1, hqx.2, hpx.1, hpx.2, hqy.1, hqy.2, hpy.1, hpy.2, hw_half, hr4]
    have v101 : Cminus ∩ Metric.closedBall p r = Cminus := inter_eq_left.mpr hsub
    have v119 : volume (Cplus ∩ Metric.closedBall p r) ≤ volume Cminus := by
      have heq := hN.bisect_zero.2
      rw [Q17, Q22] at heq
      calc volume (Cplus ∩ Metric.closedBall p r) ≤ volume Cplus := measure_mono inter_subset_left
        _ = volume Cminus := heq.symm
    apply Q26 hN p r zero_le_one (by norm_num)
    show volume (Cplus ∩ Metric.closedBall p r) ≤ ENNReal.ofReal 1 * volume (Cminus ∩ Metric.closedBall p r)
    rw [v101, ENNReal.ofReal_one, one_mul]
    exact v119
  · push Not at hw_half
    have hsr : (-s) * r < 1 := by
      rcases eq_or_lt_of_le hs0 with rfl | v77
      · norm_num
      · nlinarith only [v175, hw_half, v77]
    have v52 : Cplus ∩ Metric.closedBall p r ⊆
        {q : Plane | 0 ≤ px q ∧ px q ≤ r ∧ -1 ≤ py q ∧ py q ≤ 2} := by
      intro q ⟨⟨hqC, hqx⟩, hqB⟩
      have v42 : px q ≤ r := by
        have h1 : px q - px p ≤ dist q p := by
          have h := Q36 (q - p)
          rw [← dist_eq_norm, Q52] at h
          exact le_trans (le_abs_self _) h
        have h2 : dist q p ≤ r := Metric.mem_closedBall.mp hqB
        linarith [hp.2]
      obtain ⟨h1, h2⟩ := v1 q hqC
      exact ⟨hqx, v42, by nlinarith only [h1, hsr, hs0, hqx, v42],
        by nlinarith only [h2, hsr, hs0, hqx, v42]⟩
    have v28 : volume (Cplus ∩ Metric.closedBall p r) ≤ ENNReal.ofReal (3 * r) := by
      calc volume (Cplus ∩ Metric.closedBall p r)
          ≤ volume {q : Plane | 0 ≤ px q ∧ px q ≤ r ∧ -1 ≤ py q ∧ py q ≤ 2} := measure_mono v52
        _ = ENNReal.ofReal ((r - 0) * (2 - (-1))) := Q56 0 r (-1) 2 hr.le (by norm_num)
        _ = ENNReal.ofReal (3 * r) := by congr 1; ring
    set L := min w r
    have hL_gt : r / 2 < L := lt_min hw_half (by linarith)
    have v149 : L ≤ w := min_le_left _ _
    have v126 : L ≤ r := min_le_right _ _
    have v45 : 0 < L := by linarith
    let U : Set Plane := {q : Plane | -(L / 2) ≤ px q ∧ px q ≤ -(L / 4) ∧
      (px q / (-w)) * py Q ≤ py q ∧ py q ≤ 1 + (px q / (-w)) * (py Q - 1)}
    have v219 : mkP (-w) (py Q) ∈ Cminus := by
      have : mkP (-w) (py Q) = Q := by apply Q1 <;> simp; linarith
      rwa [this]
    have v176 : U ⊆ Cminus ∩ Metric.closedBall p r := by
      intro q hq
      have v111 : q ∈ Cminus := by
        refine (Q6 v0 hA hB v219 q).2 (by linarith) ?_
        exact ⟨by linarith [hq.1], by linarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩
      refine ⟨v111, Metric.mem_closedBall.mpr (Q10 hr.le ?_)⟩
      have v167 : -L ≤ px p ∧ px p ≤ 0 := ⟨by
        have h1 := v23 p hp
        exact neg_le.mp (le_trans (le_min (neg_le.mp h1) (neg_le.mp v20)) le_rfl), hp.2⟩
      have hqy := v15 q v111
      have hpy := v15 p hp
      have hdx : (px q - px p) ^ 2 ≤ (3 / 4 * r) ^ 2 := by
        have h1 : -(3 / 4 * L) ≤ px q - px p := by linarith only [hq.1, v167.2, v45]
        have h2 : px q - px p ≤ 3 / 4 * L := by linarith only [hq.2.1, v167.1, v45]
        nlinarith only [h1, h2, v126, v45, hr]
      have hdy : (py q - py p) ^ 2 ≤ (r / 4) ^ 2 := by
        nlinarith only [hqy.1, hqy.2, hpy.1, hpy.2, hr4]
      nlinarith only [hdx, hdy, hr]
    have v171 : volume U = ENNReal.ofReal (∫ x in (-(L / 2))..(-(L / 4)), (1 + x / w)) := by
      rw [Q20 (-(L / 2)) (-(L / 4)) (by linarith)
        (fun x => (x / (-w)) * py Q) (fun x => 1 + (x / (-w)) * (py Q - 1))
        (by fun_prop) (by fun_prop) (fun x hx => by
          have h1 : x / (-w) ≤ 1 := by rw [div_le_iff_of_neg (by linarith)]; linarith [hx.1]
          linarith)]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _; ring
    have hU_ge : ENNReal.ofReal (r / 16) ≤ volume (Cminus ∩ Metric.closedBall p r) := by
      have v153 : ∫ x in (-(L / 2))..(-(L / 4)), (1 + x / w) =
          L / 4 - (3 * L ^ 2) / (32 * w) := by
        have hf : (fun x : ℝ => 1 + x / w) = fun x => (1 / w) * x + 1 := by ext x; ring
        rw [hf, Q9]
        have hwne : w ≠ 0 := v2.ne'
        field_simp; ring
      have v130 : r / 16 ≤ L / 4 - (3 * L ^ 2) / (32 * w) := by
        have h1 : 3 * L ^ 2 / (32 * w) ≤ 3 * L / 32 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [v149, v45]
        linarith
      calc ENNReal.ofReal (r / 16)
          ≤ ENNReal.ofReal (L / 4 - (3 * L ^ 2) / (32 * w)) := ENNReal.ofReal_le_ofReal v130
        _ = volume U := by rw [v171, v153]
        _ ≤ volume (Cminus ∩ Metric.closedBall p r) := measure_mono v176
    apply Q26 hN p r (K := 48) (by norm_num) (by norm_num)
    show volume (Cplus ∩ Metric.closedBall p r) ≤ ENNReal.ofReal 48 * volume (Cminus ∩ Metric.closedBall p r)
    calc volume (Cplus ∩ Metric.closedBall p r)
        ≤ ENNReal.ofReal (3 * r) := v28
      _ = ENNReal.ofReal (48 * (r / 16)) := by congr 1; ring
      _ = ENNReal.ofReal 48 * ENNReal.ofReal (r / 16) := ENNReal.ofReal_mul (by norm_num)
      _ ≤ ENNReal.ofReal 48 * volume (Cminus ∩ Metric.closedBall p r) := by gcongr

/-- Case 5.3: `r > 4` and `0 < s`. -/
lemma Q45 {C : Set Plane} (hN : Normalized C)
    {p qPlus Q : Plane} {r s w : ℝ} (hr : 0 < r) (hr4 : 4 < r)
    (hp : p ∈ {q ∈ C | px q ≤ 0})
    (hqPlusC : qPlus ∈ C) (hqPlus_x : 0 ≤ px qPlus) (hqPlusB : qPlus ∈ Metric.closedBall p r)
    (v16 : 0 < s) (v7 : s ≤ 1) (v1 : ∀ q ∈ C, s * px q ≤ py q ∧ py q ≤ 1 - s * px q)
    (hQ_mem : Q ∈ {q ∈ C | px q ≤ 0}) (hw_def : w = -px Q)
    (v23 : ∀ q ∈ {q ∈ C | px q ≤ 0}, -w ≤ px q) (v2 : 0 < w)
    (hQ_y : -w ≤ py Q ∧ py Q ≤ 1 + w) :
    ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r) ≤
      volume ({q ∈ C | px q ≤ 0} ∩ Metric.closedBall p r) := by
  let Cminus : Set Plane := {q ∈ C | px q ≤ 0}
  let Cplus  : Set Plane := {q ∈ C | 0 ≤ px q}
  have v0 : Convex ℝ Cminus := by
    intro x hx y hy a b ha hb hab
    refine ⟨hN.convex hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Q19, Q8]
    nlinarith [hx.2, hy.2]
  have hA : mkP 0 0 ∈ Cminus := ⟨Q3 hN le_rfl (by norm_num), le_rfl⟩
  have hB : mkP 0 1 ∈ Cminus := ⟨Q3 hN (by norm_num) le_rfl, le_rfl⟩
  have hM : mkP 0 (1 / 2) ∈ Cminus := ⟨Q3 hN (by norm_num) (by norm_num), le_rfl⟩
  have v159 : ∀ q ∈ Cplus, 0 ≤ py q ∧ py q ≤ 1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := v1 q hq.1
    have hsq : 0 ≤ s * px q := mul_nonneg v16.le hq.2
    exact ⟨by linarith, by linarith⟩
  have v52 : Cplus ∩ Metric.closedBall p r ⊆
      {q : Plane | 0 ≤ px q ∧ px q ≤ r ∧ 0 ≤ py q ∧ py q ≤ 1} := by
    intro q ⟨hqP, hqB⟩
    have v42 : px q ≤ r := by
      have h1 : px q - px p ≤ dist q p := by
        have h := Q36 (q - p)
        rw [← dist_eq_norm, Q52] at h
        exact le_trans (le_abs_self _) h
      have h2 : dist q p ≤ r := Metric.mem_closedBall.mp hqB
      linarith [hp.2]
    have hqy := v159 q hqP
    exact ⟨hqP.2, v42, hqy.1, hqy.2⟩
  have v28 : volume (Cplus ∩ Metric.closedBall p r) ≤ ENNReal.ofReal r := by
    calc volume (Cplus ∩ Metric.closedBall p r)
        ≤ volume {q : Plane | 0 ≤ px q ∧ px q ≤ r ∧ 0 ≤ py q ∧ py q ≤ 1} := measure_mono v52
      _ = ENNReal.ofReal ((r - 0) * (1 - 0)) := Q56 0 r 0 1 hr.le (by norm_num)
      _ = ENNReal.ofReal r := by congr 1; ring
  have v21 := v159 qPlus ⟨hqPlusC, hqPlus_x⟩
  let qS : Plane := mkP 0 (py qPlus)
  have hqS_dist : dist qS p ≤ r := by
    refine Q10 hr.le ?_
    have h1 : dist qPlus p ^ 2 ≤ r ^ 2 := by
      have := Metric.mem_closedBall.mp hqPlusB
      nlinarith only [this, dist_nonneg (x := qPlus) (y := p)]
    rw [Q39] at h1
    simp only [qS, Q16, Q18]
    nlinarith only [h1, hqPlus_x, hp.2]
  have v196 : dist (mkP 0 0) p ≤ 5 / 4 * r := by
    have h1 : dist (mkP 0 0) qS ≤ 1 := by
      refine Q10 zero_le_one ?_; simp only [qS, Q16, Q18]
      nlinarith only [v21.1, v21.2]
    linarith [dist_triangle (mkP 0 0) qS p]
  have v187 : dist (mkP 0 1) p ≤ 5 / 4 * r := by
    have h1 : dist (mkP 0 1) qS ≤ 1 := by
      refine Q10 zero_le_one ?_; simp only [qS, Q16, Q18]
      nlinarith only [v21.1, v21.2]
    linarith [dist_triangle (mkP 0 1) qS p]
  by_cases hx_big : r / 4 ≤ -px p
  · have hpx_neg : px p < 0 := by linarith
    let Tp : Set Plane := {q : Plane | px p ≤ px q ∧ px q ≤ 0 ∧
      (px q / px p) * py p ≤ py q ∧ py q ≤ 1 + (px q / px p) * (py p - 1)}
    have v148 : Tp ⊆ Cminus := fun q hq => by
      have v55 : mkP (px p) (py p) ∈ Cminus := by rwa [Q15]
      exact (Q6 v0 hA hB v55 q).2 hpx_neg hq
    have v147 : volume Tp = ENNReal.ofReal (-px p / 2) := Q32 hpx_neg
    let Tscaled : Set Plane := (fun q => p + (4 / 5 : ℝ) • (q - p)) '' Tp
    have v136 : Tscaled ⊆ Cminus ∩ Metric.closedBall p r := by
      rintro z ⟨q, hq, rfl⟩
      have v29 : p + (4 / 5 : ℝ) • (q - p) = (1 / 5 : ℝ) • p + (4 / 5 : ℝ) • q := by
        rw [smul_sub]; module
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [v29]
        exact v0 hp (v148 hq) (by norm_num) (by norm_num) (by norm_num)
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : p + (4 / 5 : ℝ) • (q - p) - p = (4 / 5 : ℝ) • (q - p) := by abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
        have hq_dist : dist q p ≤ 5 / 4 * r := by
          set t := px q / px p
          have ht0 : 0 ≤ t := div_nonneg_of_nonpos hq.2.1 hpx_neg.le
          have ht1 : t ≤ 1 := by rw [div_le_iff_of_neg hpx_neg]; linarith [hq.1]
          set u := py q - t * py p
          set ww := 1 - t - u
          have hu0 : 0 ≤ u := by linarith [hq.2.2.1]
          have hw0 : 0 ≤ ww := by linarith [hq.2.2.2]
          have v223 : q = ww • mkP 0 0 + u • mkP 0 1 + t • p := by
            apply Q1 <;> simp only [Q19, Q28, Q8, Q11, Q16, Q18]
            · dsimp [t]; rw [mul_zero, mul_zero, zero_add, zero_add, div_mul_cancel₀ _ hpx_neg.ne]
            · dsimp [u]; ring
          have v39 : q - p = ww • (mkP 0 0 - p) + u • (mkP 0 1 - p) := by
            rw [v223, smul_sub, smul_sub]
            have h1 : ww + u + t = 1 := by dsimp [ww]; ring
            apply Q1 <;> simp only [Q19, Q28, Q52, Q63, Q8, Q11, Q16, Q18]
            · nlinarith only [h1]
            · nlinarith only [h1]
          rw [dist_eq_norm, v39]
          calc ‖ww • (mkP 0 0 - p) + u • (mkP 0 1 - p)‖
              ≤ ‖ww • (mkP 0 0 - p)‖ + ‖u • (mkP 0 1 - p)‖ := norm_add_le _ _
            _ = ww * dist (mkP 0 0) p + u * dist (mkP 0 1) p := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hw0, Real.norm_of_nonneg hu0,
                  ← dist_eq_norm, ← dist_eq_norm]
            _ ≤ ww * (5 / 4 * r) + u * (5 / 4 * r) := by nlinarith only [hw0, hu0, v196, v187]
            _ ≤ (ww + u + t) * (5 / 4 * r) := by nlinarith only [ht0, hr]
            _ = 5 / 4 * r := by rw [show ww + u + t = 1 by dsimp [ww]; ring, one_mul]
        linarith
    have v138 : volume Tscaled = ENNReal.ofReal ((4 / 5 : ℝ) ^ 2) * volume Tp := by
      have hrew : Tscaled = (fun x => p + x) '' ((4 / 5 : ℝ) • ((fun x => -p + x) '' Tp)) := by
        ext z; constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨(4 / 5 : ℝ) • (-p + q), ⟨-p + q, ⟨q, hq, rfl⟩, rfl⟩, by simp [sub_eq_neg_add]⟩
        · rintro ⟨y, ⟨x, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
          exact ⟨q, hq, by simp [sub_eq_neg_add]⟩
      rw [hrew]
      have v213 : ∀ S : Set Plane, volume ((fun x => p + x) '' S) = volume S := fun S => by
        have : (fun x => p + x) '' S = (fun x => -p + x) ⁻¹' S := by
          ext x; simp only [mem_image, mem_preimage]
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa using hy
          · intro hx; exact ⟨-p + x, hx, by simp⟩
        rw [this, measure_preimage_add]
      have v209 : ∀ S : Set Plane, volume ((fun x => -p + x) '' S) = volume S := fun S => by
        have : (fun x => -p + x) '' S = (fun x => p + x) ⁻¹' S := by
          ext x; simp
        rw [this, measure_preimage_add]
      rw [v213, Measure.addHaar_smul, Q47, abs_of_pos (by norm_num), v209]
    have v190 : ENNReal.ofReal (2 / 25 * r) ≤ volume (Cminus ∩ Metric.closedBall p r) := by
      calc ENNReal.ofReal (2 / 25 * r)
          ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ 2 * (-px p / 2)) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal ((4 / 5 : ℝ) ^ 2) * ENNReal.ofReal (-px p / 2) :=
            ENNReal.ofReal_mul (by positivity)
        _ = volume Tscaled := by rw [v138, v147]
        _ ≤ volume (Cminus ∩ Metric.closedBall p r) := measure_mono v136
    apply Q26 hN p r (K := 25 / 2) (by norm_num) (by norm_num)
    show volume (Cplus ∩ Metric.closedBall p r) ≤ ENNReal.ofReal (25 / 2) * volume (Cminus ∩ Metric.closedBall p r)
    calc volume (Cplus ∩ Metric.closedBall p r)
        ≤ ENNReal.ofReal r := v28
      _ = ENNReal.ofReal (25 / 2 * (2 / 25 * r)) := by congr 1; ring
      _ = ENNReal.ofReal (25 / 2) * ENNReal.ofReal (2 / 25 * r) := ENNReal.ofReal_mul (by norm_num)
      _ ≤ ENNReal.ofReal (25 / 2) * volume (Cminus ∩ Metric.closedBall p r) := by gcongr
  · push Not at hx_big
    have v54 : -(r / 4) ≤ px p ∧ px p ≤ 0 ∧ -(r / 4) ≤ py p ∧ py p ≤ 1 + r / 4 := by
      obtain ⟨h1, h2⟩ := v1 p hp.1
      exact ⟨by linarith, hp.2, by nlinarith only [h1, v16, v7, hx_big, hp.2],
        by nlinarith only [h2, v16, v7, hx_big, hp.2]⟩
    have v44 : ∀ q : Plane, -(r / 4) ≤ px q → px q ≤ 0 →
        -(r / 4) ≤ py q → py q ≤ 1 + r / 4 → q ∈ Metric.closedBall p r := by
      intro q hqx1 hqx2 hqy1 hqy2
      refine Metric.mem_closedBall.mpr (Q10 hr.le ?_)
      have hdx : (px q - px p) ^ 2 ≤ (r / 4) ^ 2 := by
        nlinarith only [hqx1, hqx2, v54.1, v54.2.1]
      have hdy : (py q - py p) ^ 2 ≤ (3 / 4 * r) ^ 2 := by
        nlinarith only [hqy1, hqy2, v54.2.2.1, v54.2.2.2, hr4]
      nlinarith only [hdx, hdy, hr]
    by_cases hw_q : w ≤ r / 4
    · have hsub : Cminus ⊆ Metric.closedBall p r := by
        intro q hq
        obtain ⟨h1, h2⟩ := v1 q hq.1
        have hqx1 : -(r / 4) ≤ px q := by linarith [v23 q hq]
        exact v44 q hqx1 hq.2 (by nlinarith only [h1, v16, v7, hqx1, hq.2])
          (by nlinarith only [h2, v16, v7, hqx1, hq.2])
      have v101 : Cminus ∩ Metric.closedBall p r = Cminus := inter_eq_left.mpr hsub
      have v119 : volume (Cplus ∩ Metric.closedBall p r) ≤ volume Cminus := by
        have heq := hN.bisect_zero.2
        rw [Q17, Q22] at heq
        calc volume (Cplus ∩ Metric.closedBall p r) ≤ volume Cplus := measure_mono inter_subset_left
          _ = volume Cminus := heq.symm
      apply Q26 hN p r zero_le_one (by norm_num)
      show volume (Cplus ∩ Metric.closedBall p r) ≤ ENNReal.ofReal 1 * volume (Cminus ∩ Metric.closedBall p r)
      rw [v101, ENNReal.ofReal_one, one_mul]
      exact v119
    · push Not at hw_q
      let lamr := (r / 4) / w
      have v66 : 0 ≤ lamr := by positivity
      have hlamr1 : lamr ≤ 1 := (div_le_one v2).mpr hw_q.le
      let Qr : Plane := (1 - lamr) • mkP 0 (1 / 2) + lamr • Q
      have hQr_mem : Qr ∈ Cminus := v0 hM hQ_mem (by linarith) v66 (by ring)
      have v226 : px Qr = -(r / 4) := by
        simp only [Qr, Q19, Q8, Q16, lamr]
        have hQx : px Q = -w := by linarith
        rw [hQx, mul_zero, zero_add, mul_neg, div_mul_cancel₀ _ v2.ne']
      have v158 : -(r / 4) ≤ py Qr ∧ py Qr ≤ 1 + r / 4 := by
        have v210 : py Qr = (1 - lamr) * (1 / 2) + lamr * py Q := by simp [Qr]
        have hlw : lamr * w = r / 4 := div_mul_cancel₀ _ v2.ne'
        rw [v210]
        constructor
        · have := mul_le_mul_of_nonneg_left hQ_y.1 v66; linarith
        · have := mul_le_mul_of_nonneg_left hQ_y.2 v66; linarith
      let Tr : Set Plane := {q : Plane | -(r / 4) ≤ px q ∧ px q ≤ 0 ∧
        (px q / (-(r / 4))) * py Qr ≤ py q ∧ py q ≤ 1 + (px q / (-(r / 4))) * (py Qr - 1)}
      have v170 : mkP (-(r / 4)) (py Qr) ∈ Cminus := by
        have : mkP (-(r / 4)) (py Qr) = Qr := by apply Q1 <;> simp [v226]
        rwa [this]
      have v133 : Tr ⊆ Cminus ∩ Metric.closedBall p r := by
        intro q hq
        have hqm := (Q6 v0 hA hB v170 q).2 (by linarith) hq
        refine ⟨hqm, v44 q hq.1 hq.2.1 ?_ ?_⟩
        · have hlo : (px q / (-(r / 4))) * py Qr ≤ py q := hq.2.2.1
          set t := px q / (-(r / 4))
          have ht0 : 0 ≤ t := div_nonneg_of_nonpos hq.2.1 (by linarith)
          have ht1 : t ≤ 1 := by rw [div_le_iff_of_neg (by linarith)]; linarith [hq.1]
          nlinarith only [hlo, ht0, ht1, v158.1, hr]
        · have hhi : py q ≤ 1 + (px q / (-(r / 4))) * (py Qr - 1) := hq.2.2.2
          set t := px q / (-(r / 4))
          have ht0 : 0 ≤ t := div_nonneg_of_nonpos hq.2.1 (by linarith)
          have ht1 : t ≤ 1 := by rw [div_le_iff_of_neg (by linarith)]; linarith [hq.1]
          nlinarith only [hhi, ht0, ht1, v158.2, hr]
      have v132 : volume Tr = ENNReal.ofReal (r / 8) := by
        have := Q32 (y₀ := py Qr) (show -(r / 4) < 0 by linarith)
        convert this using 2; ring
      have v190 : ENNReal.ofReal (r / 8) ≤ volume (Cminus ∩ Metric.closedBall p r) := by
        rw [← v132]; exact measure_mono v133
      apply Q26 hN p r (K := 8) (by norm_num) (by norm_num)
      show volume (Cplus ∩ Metric.closedBall p r) ≤ ENNReal.ofReal 8 * volume (Cminus ∩ Metric.closedBall p r)
      calc volume (Cplus ∩ Metric.closedBall p r)
          ≤ ENNReal.ofReal r := v28
        _ = ENNReal.ofReal (8 * (r / 8)) := by congr 1; ring
        _ = ENNReal.ofReal 8 * ENNReal.ofReal (r / 8) := ENNReal.ofReal_mul (by norm_num)
        _ ≤ ENNReal.ofReal 8 * volume (Cminus ∩ Metric.closedBall p r) := by gcongr

lemma Q69 {C : Set Plane} (hN : Normalized C)
    (p : Plane) (hp : p ∈ OMA.S_mo_201359.side C (mkP 1 0) 0) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r) ≤
      volume (OMA.S_mo_201359.side C (mkP 1 0) 0 ∩ Metric.closedBall p r) := by
  rw [Q17] at hp ⊢
  let Cminus : Set Plane := {q ∈ C | px q ≤ 0}
  let Cplus  : Set Plane := {q ∈ C | 0 ≤ px q}
  have v27 : IsCompact Cminus :=
    hN.compact.inter_right (isClosed_le Q14 continuous_const)
  have hA : mkP 0 0 ∈ Cminus := ⟨Q3 hN le_rfl (by norm_num), le_rfl⟩
  by_cases hhit : (Cplus ∩ Metric.closedBall p r).Nonempty
  swap
  · have heq : C ∩ Metric.closedBall p r = Cminus ∩ Metric.closedBall p r := by
      ext q; constructor
      · rintro ⟨hqC, hqB⟩
        refine ⟨⟨hqC, ?_⟩, hqB⟩
        by_contra h
        push Not at h
        exact hhit ⟨q, ⟨hqC, h.le⟩, hqB⟩
      · rintro ⟨hqm, hqB⟩; exact ⟨hqm.1, hqB⟩
    rw [heq]
    have hle1 : ENNReal.ofReal (1 / 102400 : ℝ) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc ENNReal.ofReal (1 / 102400 : ℝ) * volume (Cminus ∩ Metric.closedBall p r)
        ≤ 1 * volume (Cminus ∩ Metric.closedBall p r) := by gcongr
      _ = volume (Cminus ∩ Metric.closedBall p r) := one_mul _
  obtain ⟨qPlus, ⟨hqPlusC, hqPlus_x⟩, hqPlusB⟩ := hhit
  have v20 : -r ≤ px p := by
    have h1 : px qPlus - px p ≤ dist qPlus p := by
      have h := Q36 (qPlus - p)
      rw [← dist_eq_norm, Q52] at h
      exact le_trans (le_abs_self _) h
    have h2 : dist qPlus p ≤ r := Metric.mem_closedBall.mp hqPlusB
    linarith
  obtain ⟨s, v11, v1⟩ := Q48 hN
  have v33 : -1 ≤ s := (abs_le.mp v11).1
  have v7 : s ≤ 1 := (abs_le.mp v11).2
  obtain ⟨Q, hQ_mem, hQ_min⟩ := v27.exists_isMinOn ⟨mkP 0 0, hA⟩ Q14.continuousOn
  set w := -px Q with hw_def
  have v23 : ∀ q ∈ Cminus, -w ≤ px q := fun q hq => by
    have h1 : px Q ≤ px q := hQ_min hq; dsimp [w]; linarith
  have v239 : 0 ≤ w := by linarith [hQ_mem.2]
  have v115 : (1 / 5 : ℝ) < w := by
    let Wset : Set Plane := {q : Plane | -w ≤ px q ∧ px q ≤ 0 ∧ px q ≤ py q ∧ py q ≤ 1 - px q}
    have hsub : Cminus ⊆ Wset := by
      intro q hq
      obtain ⟨h1, h2⟩ := v1 q hq.1
      exact ⟨v23 q hq, hq.2, by nlinarith only [h1, v33, v7, hq.2],
        by nlinarith only [h2, v33, v7, hq.2]⟩
    have v169 : volume Wset = ENNReal.ofReal (w + w ^ 2) := by
      rw [Q20 (-w) 0 (by linarith) (fun x => x) (fun x => 1 - x)
        continuous_id (by fun_prop) (fun x hx => by linarith [hx.2])]
      congr 1
      have hf : (fun x : ℝ => 1 - x - x) = fun x => (-2) * x + 1 := by ext x; ring
      rw [hf, Q9]; ring
    have v37 : volume Cminus ≤ ENNReal.ofReal (w + w ^ 2) := by
      rw [← v169]; exact measure_mono hsub
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top v37
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    have h14 : (1 / 4 : ℝ) ≤ (volume Cminus).toReal := by
      have := Q35 hN
      have := (Q23 hN).1
      linarith
    nlinarith only [hle, h14, v239]
  have v2 : 0 < w := by linarith
  have hQ_y : -w ≤ py Q ∧ py Q ≤ 1 + w := by
    obtain ⟨h1, h2⟩ := v1 Q hQ_mem.1
    have hQx : px Q = -w := by linarith
    rw [hQx] at h1 h2
    exact ⟨by nlinarith only [h1, v33, v7, v2],
      by nlinarith only [h2, v33, v7, v2]⟩
  by_cases hr4 : r ≤ 4
  · exact Q50 hN hr hr4 hp v20 v11 v1 hQ_mem hw_def v115
  · push Not at hr4
    by_cases hs0 : s ≤ 0
    · exact Q38 hN hr hr4 hp v20 hs0 v1 hQ_mem hw_def v23 v2
    · push Not at hs0
      exact Q45 hN hr hr4 hp hqPlusC hqPlus_x hqPlusB hs0 v7
        v1 hQ_mem hw_def v23 v2 hQ_y

/-! ### Step 1: Reduction from arbitrary `(C, u, t)` to `Normalized` -/

lemma Q51 {C : Set Plane} (hC : IsCompact C) (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) {t₀ : ℝ}
    (hbis : OMA.S_mo_201359.bisects C (mkP 1 0) t₀) :
    ∃ y₁ y₂ : ℝ, y₁ < y₂ ∧
      {p ∈ C | px p = t₀} = {p : Plane | px p = t₀ ∧ y₁ ≤ py p ∧ py p ≤ y₂} ∧
      OMA.S_mo_201359.chordLength C (mkP 1 0) t₀ = y₂ - y₁ := by
  have h10 : mkP 1 0 ≠ 0 := by intro h; have := congrArg px h; simp at this
  have v112 : 0 < (volume C).toReal := by
    have hpos : 0 < volume C :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume hint) (measure_mono interior_subset)
    exact ENNReal.toReal_pos hpos.ne' hC.measure_lt_top.ne
  have v38 : volume {p : Plane | px p = t₀} = 0 := by
    convert Q25 (mkP 1 0) h10 t₀ using 2; ext p; simp [Q4]
  have v10 := (Q33 C hC (mkP 1 0) h10 t₀).mp hbis
  have v64 := hbis.2
  have v114 : OMA.S_mo_201359.side C (mkP 1 0) t₀ = {p ∈ C | px p ≤ t₀} := by
    ext p; simp [OMA.S_mo_201359.side, Q4]
  have v143 : OMA.S_mo_201359.opposite C (mkP 1 0) t₀ = {p ∈ C | t₀ ≤ px p} := by
    ext p; simp [OMA.S_mo_201359.opposite, Q4]
  rw [v114] at v10 v64
  rw [v143] at v64
  have hneg : ∃ q ∈ C, px q < t₀ := by
    by_contra h; push Not at h
    have h0 : volume {p ∈ C | px p ≤ t₀} = 0 :=
      measure_mono_null (fun p hp => le_antisymm hp.2 (h p hp.1)) v38
    rw [h0] at v10; simp at v10; linarith
  have hpos : ∃ q ∈ C, t₀ < px q := by
    by_contra h; push Not at h
    have h0 : volume {p ∈ C | t₀ ≤ px p} = 0 :=
      measure_mono_null (fun p hp => le_antisymm (h p hp.1) hp.2) v38
    rw [← v64] at h0; rw [h0] at v10; simp at v10; linarith
  obtain ⟨qM, hqMC, hqMx⟩ := hneg
  obtain ⟨qP, hqPC, hqPx⟩ := hpos
  obtain ⟨z, hz⟩ := hint
  obtain ⟨ρ, hρ, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have v168 : Metric.ball z ρ ⊆ C := hball_int.trans interior_subset
  -- Exhibit two points in S = {p ∈ C | px p = t₀} with distinct y-coordinates
  have htwo : ∃ a b : Plane, a ∈ {p ∈ C | px p = t₀} ∧ b ∈ {p ∈ C | px p = t₀} ∧ py a < py b := by
    have hz1 : z + mkP 0 (ρ / 2) ∈ C := v168 (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have : ‖mkP 0 (ρ / 2)‖ = ρ / 2 := by
        have hsq : ‖mkP 0 (ρ / 2)‖ ^ 2 = (ρ / 2) ^ 2 := by rw [Q13]; simp
        nlinarith [norm_nonneg (mkP 0 (ρ / 2))]
      linarith)
    have hz2 : z - mkP 0 (ρ / 2) ∈ C := v168 (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have : ‖mkP 0 (ρ / 2)‖ = ρ / 2 := by
        have hsq : ‖mkP 0 (ρ / 2)‖ ^ 2 = (ρ / 2) ^ 2 := by rw [Q13]; simp
        nlinarith [norm_nonneg (mkP 0 (ρ / 2))]
      linarith)
    rcases lt_trichotomy (px z) t₀ with hlt | heq | hgt
    · let lam := (t₀ - px z) / (px qP - px z)
      have hd : 0 < px qP - px z := by linarith
      have v22 : 0 ≤ lam := div_nonneg (by linarith) hd.le
      have v59 : lam < 1 := (div_lt_one hd).mpr (by linarith)
      let a := (1 - lam) • (z - mkP 0 (ρ / 2)) + lam • qP
      let b := (1 - lam) • (z + mkP 0 (ρ / 2)) + lam • qP
      refine ⟨a, b, ⟨hconv hz2 hqPC (by linarith) v22 (by ring), ?_⟩,
        ⟨hconv hz1 hqPC (by linarith) v22 (by ring), ?_⟩, ?_⟩
      · simp only [a, Q19, Q8, Q52, Q16, sub_zero, lam]
        field_simp [hd.ne']; ring
      · simp only [b, Q19, Q8, Q16, add_zero, lam]
        field_simp [hd.ne']; ring
      · simp only [a, b, Q28, Q11, Q63, Q18]
        nlinarith
    · refine ⟨z - mkP 0 (ρ / 2), z + mkP 0 (ρ / 2), ⟨hz2, by simp [heq]⟩, ⟨hz1, by simp [heq]⟩, ?_⟩
      simp; linarith
    · let lam := (px z - t₀) / (px z - px qM)
      have hd : 0 < px z - px qM := by linarith
      have v22 : 0 ≤ lam := div_nonneg (by linarith) hd.le
      have v59 : lam < 1 := (div_lt_one hd).mpr (by linarith)
      let a := (1 - lam) • (z - mkP 0 (ρ / 2)) + lam • qM
      let b := (1 - lam) • (z + mkP 0 (ρ / 2)) + lam • qM
      refine ⟨a, b, ⟨hconv hz2 hqMC (by linarith) v22 (by ring), ?_⟩,
        ⟨hconv hz1 hqMC (by linarith) v22 (by ring), ?_⟩, ?_⟩
      · simp only [a, Q19, Q8, Q52, Q16, sub_zero, lam]
        field_simp [hd.ne']; ring
      · simp only [b, Q19, Q8, Q16, add_zero, lam]
        field_simp [hd.ne']; ring
      · simp only [a, b, Q28, Q11, Q63, Q18]
        nlinarith
  obtain ⟨a, b, ha, hb, hab⟩ := htwo
  let S : Set Plane := {p ∈ C | px p = t₀}
  have v47 : IsCompact S := hC.inter_right (isClosed_eq Q14 continuous_const)
  obtain ⟨pmin, hpmin, hmin⟩ := v47.exists_isMinOn ⟨a, ha⟩ Q24.continuousOn
  obtain ⟨pmax, hpmax, hmax⟩ := v47.exists_isMaxOn ⟨a, ha⟩ Q24.continuousOn
  have hlt : py pmin < py pmax := lt_of_le_of_lt (hmin ha) (lt_of_lt_of_le hab (hmax hb))
  refine ⟨py pmin, py pmax, hlt, ?_, ?_⟩
  · ext p; constructor
    · intro hp; exact ⟨hp.2, hmin hp, hmax hp⟩
    · rintro ⟨hpx, hy1, hy2⟩
      have hd : 0 < py pmax - py pmin := by linarith
      let t := (py p - py pmin) / (py pmax - py pmin)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
      have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      have v55 : p = (1 - t) • pmin + t • pmax := by
        apply Q1 <;> simp only [Q19, Q28, Q8, Q11]
        · rw [hpmin.2, hpmax.2, hpx]; ring
        · dsimp [t]; field_simp [hd.ne']; ring
      exact ⟨by rw [v55]; exact hconv hpmin.1 hpmax.1 (by linarith) ht0 (by ring), hpx⟩
  · have hch_eq : {p ∈ C | inner ℝ (mkP 1 0) p = t₀} = S := by
      ext p; simp [S, Q4]
    rw [OMA.S_mo_201359.chordLength, hch_eq]
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
      refine Q10 (by linarith) ?_
      rw [hx.2, hy.2, sub_self, zero_pow two_ne_zero, zero_add]
      have h1 : py pmin ≤ py x := hmin hx
      have h2 : py x ≤ py pmax := hmax hx
      have h3 : py pmin ≤ py y := hmin hy
      have h4 : py y ≤ py pmax := hmax hy
      nlinarith only [h1, h2, h3, h4]
    · have hdist : dist pmin pmax = py pmax - py pmin := by
        have hsq : dist pmin pmax ^ 2 = (py pmax - py pmin) ^ 2 := by
          rw [Q39, hpmin.2, hpmax.2]; ring
        nlinarith [dist_nonneg (x := pmin) (y := pmax)]
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem v47.isBounded hpmin hpmax

lemma Q74 :
    ∃ α : ℝ, 0 < α ∧
      ∀ (C : Set Plane), IsCompact C → Convex ℝ C → (interior C).Nonempty →
      ∀ (u : Plane) (t : ℝ), OMA.S_mo_201359.bisects C u t →
      (∀ (v : Plane) (s : ℝ), OMA.S_mo_201359.bisects C v s →
        OMA.S_mo_201359.chordLength C u t ≤ OMA.S_mo_201359.chordLength C v s) →
      ∀ (p : Plane), p ∈ OMA.S_mo_201359.side C u t → ∀ (r : ℝ), 0 < r →
        ENNReal.ofReal α * volume (C ∩ Metric.closedBall p r) ≤
          volume (OMA.S_mo_201359.side C u t ∩ Metric.closedBall p r) := by
  refine ⟨1 / 102400, by norm_num, ?_⟩
  intro C hC hconv hint u t hbis hmin p hp r hr
  -- Step A: Rotate by Φ = rotEquiv u hbis.1
  let Φ := Q70 u hbis.1
  have v8 : 0 < ‖u‖ := norm_pos_iff.mpr hbis.1
  have hΦ_vol : ∀ S : Set Plane, MeasurableSet S → volume (Φ '' S) = volume S := fun S hS => by
    have hpre : Φ '' S = Φ.symm ⁻¹' S := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨Φ.symm x, hx, by simp⟩
    rw [hpre]
    exact Φ.symm.measurePreserving.measure_preimage hS.nullMeasurableSet
  have hΦ_inner : ∀ v x : Plane, inner ℝ v (Φ x) = inner ℝ (Φ.symm v) x := fun v x => by
    rw [← Φ.inner_map_map (Φ.symm v) x, Φ.apply_symm_apply]
  let C₁ : Set Plane := Φ '' C
  have hC₁_comp : IsCompact C₁ := hC.image Φ.continuous
  have hC₁_conv : Convex ℝ C₁ := hconv.linear_image Φ.toLinearMap
  have hC₁_int : (interior C₁).Nonempty := by
    obtain ⟨z, hz⟩ := hint
    exact ⟨Φ z, interior_maximal (image_mono interior_subset)
      (Φ.toHomeomorph.isOpenMap _ isOpen_interior) ⟨z, hz, rfl⟩⟩
  have hbis_Φ : ∀ v s, OMA.S_mo_201359.bisects C₁ v s ↔ OMA.S_mo_201359.bisects C (Φ.symm v) s := by
    intro v s
    have hs : OMA.S_mo_201359.side C₁ v s = Φ '' OMA.S_mo_201359.side C (Φ.symm v) s := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, ⟨hy, by rwa [← hΦ_inner]⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rwa [hΦ_inner]⟩
    have ho : OMA.S_mo_201359.opposite C₁ v s = Φ '' OMA.S_mo_201359.opposite C (Φ.symm v) s := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, ⟨hy, by rwa [← hΦ_inner]⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rwa [hΦ_inner]⟩
    simp only [OMA.S_mo_201359.bisects, hs, ho,
      hΦ_vol _ (Q5 hC.measurableSet _ _),
      hΦ_vol _ (Q21 hC.measurableSet _ _)]
    constructor <;> rintro ⟨hv, heq⟩
    · exact ⟨fun h => hv (Φ.symm.injective (by simpa using h)), heq⟩
    · exact ⟨fun h => hv (by simp [h]), heq⟩
  have hch_Φ : ∀ v s, OMA.S_mo_201359.chordLength C₁ v s =
      OMA.S_mo_201359.chordLength C (Φ.symm v) s := by
    intro v s
    have heq : {q ∈ C₁ | inner ℝ v q = s} = Φ '' {q ∈ C | inner ℝ (Φ.symm v) q = s} := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, by rwa [← hΦ_inner]⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rwa [hΦ_inner]⟩
    rw [OMA.S_mo_201359.chordLength, heq, Φ.isometry.diam_image, OMA.S_mo_201359.chordLength]
  have hΦ_symm_e1 : Φ.symm (mkP 1 0) = ‖u‖⁻¹ • u := by
    apply Φ.injective
    rw [Φ.apply_symm_apply, map_smul]
    apply Q1
    · rw [Q16, Q8, Q57, real_inner_self_eq_norm_sq]
      field_simp [v8.ne']
    · rw [Q18, Q11]
      change 0 = ‖u‖⁻¹ * (-(py u / ‖u‖) * px u + px u / ‖u‖ * py u)
      ring
  set t₀ := t / ‖u‖
  have v5 : ∀ q : Plane, inner ℝ (mkP 1 0) (Φ q) ≤ t₀ ↔ inner ℝ u q ≤ t := fun q => by
    rw [hΦ_inner, hΦ_symm_e1, real_inner_smul_left]
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_left h v8.le
      rw [← mul_assoc, mul_inv_cancel₀ v8.ne', one_mul] at this
      have h2 : ‖u‖ * t₀ = t := mul_div_cancel₀ _ v8.ne'
      linarith
    · have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr v8.le)
      have h2 : ‖u‖⁻¹ * t = t₀ := by dsimp [t₀]; ring
      linarith
  have v31 : ∀ q : Plane, t₀ ≤ inner ℝ (mkP 1 0) (Φ q) ↔ t ≤ inner ℝ u q := fun q => by
    rw [hΦ_inner, hΦ_symm_e1, real_inner_smul_left]
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_left h v8.le
      rw [← mul_assoc, mul_inv_cancel₀ v8.ne', one_mul] at this
      have h2 : ‖u‖ * t₀ = t := mul_div_cancel₀ _ v8.ne'
      linarith
    · have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr v8.le)
      have h2 : ‖u‖⁻¹ * t = t₀ := by dsimp [t₀]; ring
      linarith
  have hbis₁ : OMA.S_mo_201359.bisects C₁ (mkP 1 0) t₀ := by
    have h10 : mkP 1 0 ≠ 0 := by intro h; have := congrArg px h; simp at this
    refine ⟨h10, ?_⟩
    have hs : OMA.S_mo_201359.side C₁ (mkP 1 0) t₀ = Φ '' OMA.S_mo_201359.side C u t := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, ⟨hy, (v5 y).mp hle⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, (v5 y).mpr hle⟩
    have ho : OMA.S_mo_201359.opposite C₁ (mkP 1 0) t₀ = Φ '' OMA.S_mo_201359.opposite C u t := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, ⟨hy, (v31 y).mp hle⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hle⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, (v31 y).mpr hle⟩
    rw [hs, ho, hΦ_vol _ (Q5 hC.measurableSet u t),
      hΦ_vol _ (Q21 hC.measurableSet u t), hbis.2]
  have v183 : OMA.S_mo_201359.chordLength C₁ (mkP 1 0) t₀ = OMA.S_mo_201359.chordLength C u t := by
    have heq : {q ∈ C₁ | inner ℝ (mkP 1 0) q = t₀} = Φ '' {q ∈ C | inner ℝ u q = t} := by
      ext x; constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩
        exact ⟨y, ⟨hy, le_antisymm ((v5 y).mp h.le) ((v31 y).mp h.ge)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, le_antisymm ((v5 y).mpr h.le) ((v31 y).mpr h.ge)⟩
    rw [OMA.S_mo_201359.chordLength, heq, Φ.isometry.diam_image, OMA.S_mo_201359.chordLength]
  have hmin₁ : ∀ v s, OMA.S_mo_201359.bisects C₁ v s →
      OMA.S_mo_201359.chordLength C₁ (mkP 1 0) t₀ ≤ OMA.S_mo_201359.chordLength C₁ v s := by
    intro v s hbv
    rw [v183, hch_Φ]
    exact hmin (Φ.symm v) s ((hbis_Φ v s).mp hbv)
  -- Step B: Translate by (-t₀, -y₁) and scale by ℓ⁻¹ where ℓ = y₂ - y₁ > 0
  obtain ⟨y₁, y₂, hy₁₂, hS₁_eq, hch₁_eq⟩ := Q51 hC₁_comp hC₁_conv hC₁_int hbis₁
  set ℓ := y₂ - y₁
  have hℓ : 0 < ℓ := by linarith
  let v₀ : Plane := mkP t₀ y₁
  let T : Plane → Plane := fun q => ℓ⁻¹ • (q - v₀)
  let Tinv : Plane → Plane := fun w => ℓ • w + v₀
  have v127 : ∀ q, Tinv (T q) = q := fun q => by
    simp [T, Tinv, smul_inv_smul₀ hℓ.ne']
  have v58 : ∀ w, T (Tinv w) = w := fun w => by
    simp [T, Tinv, inv_smul_smul₀ hℓ.ne']
  have v72 : ∀ S : Set Plane, volume (T '' S) = ENNReal.ofReal (ℓ⁻¹ ^ 2) * volume S := fun S => by
    have hrew : T '' S = (ℓ⁻¹ : ℝ) • ((fun x => -v₀ + x) '' S) := by
      ext z; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨-v₀ + q, ⟨q, hq, rfl⟩, by simp [T, sub_eq_neg_add]⟩
      · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, by simp [T, sub_eq_neg_add]⟩
    rw [hrew, Measure.addHaar_smul, Q47, abs_of_pos (by positivity)]
    have hadd : volume ((fun x => -v₀ + x) '' S) = volume S := by
      have : (fun x => -v₀ + x) '' S = (fun x => v₀ + x) ⁻¹' S := by
        ext x; simp
      rw [this, measure_preimage_add]
    rw [hadd]
  have v13 : ∀ x y : Plane, dist (T x) (T y) = ℓ⁻¹ * dist x y := fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    have : T x - T y = ℓ⁻¹ • (x - y) := by simp [T, smul_sub]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
  have v144 : ∀ S : Set Plane, Metric.diam (T '' S) = ℓ⁻¹ * Metric.diam S := fun S => by
    by_cases hS : S.Nonempty
    · by_cases hb : Bornology.IsBounded S
      · apply le_antisymm
        · refine Metric.diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hℓ.le) Metric.diam_nonneg) ?_
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [v13]
          exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hb hx hy) (inv_nonneg.mpr hℓ.le)
        · have hbT : Bornology.IsBounded (T '' S) := by
            obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Plane)
            refine Metric.isBounded_iff_subset_closedBall (T 0) |>.mpr ⟨ℓ⁻¹ * max R 0, ?_⟩
            rintro _ ⟨x, hx, rfl⟩
            rw [Metric.mem_closedBall, v13]
            have := Metric.mem_closedBall.mp (hR hx)
            exact mul_le_mul_of_nonneg_left (le_trans this (le_max_left R 0)) (inv_nonneg.mpr hℓ.le)
          rw [← le_div_iff₀' (inv_pos.mpr hℓ), div_inv_eq_mul]
          refine Metric.diam_le_of_forall_dist_le (mul_nonneg Metric.diam_nonneg hℓ.le) fun x hx y hy => ?_
          have h1 : dist (T x) (T y) ≤ Metric.diam (T '' S) :=
            Metric.dist_le_diam_of_mem hbT ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          rw [v13] at h1
          have := mul_le_mul_of_nonneg_right h1 hℓ.le
          rw [mul_comm (ℓ⁻¹), mul_assoc, inv_mul_cancel₀ hℓ.ne', mul_one] at this
          exact this
      · -- only used on bounded C₁ slices; handle cleanly anyway via diam = 0 if unbounded
        have hbu : ¬ Bornology.IsBounded (T '' S) := by
          intro hbt
          apply hb
          obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (T 0) |>.mp hbt
          refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨ℓ * max R 0, fun x hx => ?_⟩
          have h1 := Metric.mem_closedBall.mp (hR ⟨x, hx, rfl⟩)
          rw [v13] at h1
          rw [Metric.mem_closedBall]
          have := mul_le_mul_of_nonneg_left h1 hℓ.le
          rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] at this
          exact le_trans this (mul_le_mul_of_nonneg_left (le_max_left R 0) hℓ.le)
        rw [Metric.diam_eq_zero_of_unbounded hb, Metric.diam_eq_zero_of_unbounded hbu, mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hS]; simp
  let C₂ : Set Plane := T '' C₁
  have v86 : Continuous T := by dsimp only [T]; fun_prop
  have v74 : Continuous Tinv := by dsimp only [Tinv]; fun_prop
  let v57 : Plane ≃ₜ Plane := ⟨⟨T, Tinv, v127, v58⟩, v86, v74⟩
  have v125 : ∀ v s, OMA.S_mo_201359.bisects C₂ v s ↔
      OMA.S_mo_201359.bisects C₁ v (ℓ * s + inner ℝ v v₀) := by
    intro v s
    have v166 : ∀ q : Plane, inner ℝ v (T q) ≤ s ↔ inner ℝ v q ≤ ℓ * s + inner ℝ v v₀ := fun q => by
      simp only [T, inner_smul_right, inner_sub_right]
      constructor <;> intro h
      · have := mul_le_mul_of_nonneg_left h hℓ.le
        rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] at this; linarith
      · have := mul_le_mul_of_nonneg_left (show inner ℝ v q - inner ℝ v v₀ ≤ ℓ * s by linarith)
          (inv_nonneg.mpr hℓ.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul] at this
    have v121 : ∀ q : Plane, s ≤ inner ℝ v (T q) ↔ ℓ * s + inner ℝ v v₀ ≤ inner ℝ v q := fun q => by
      simp only [T, inner_smul_right, inner_sub_right]
      constructor <;> intro h
      · have := mul_le_mul_of_nonneg_left h hℓ.le
        rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] at this; linarith
      · have := mul_le_mul_of_nonneg_left (show ℓ * s ≤ inner ℝ v q - inner ℝ v v₀ by linarith)
          (inv_nonneg.mpr hℓ.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul] at this
    have hs : OMA.S_mo_201359.side C₂ v s = T '' OMA.S_mo_201359.side C₁ v (ℓ * s + inner ℝ v v₀) := by
      ext z; constructor
      · rintro ⟨⟨q, hq, rfl⟩, hle⟩; exact ⟨q, ⟨hq, (v166 q).mp hle⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hle⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, (v166 q).mpr hle⟩
    have ho : OMA.S_mo_201359.opposite C₂ v s =
        T '' OMA.S_mo_201359.opposite C₁ v (ℓ * s + inner ℝ v v₀) := by
      ext z; constructor
      · rintro ⟨⟨q, hq, rfl⟩, hle⟩; exact ⟨q, ⟨hq, (v121 q).mp hle⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hle⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, (v121 q).mpr hle⟩
    simp only [OMA.S_mo_201359.bisects, hs, ho, v72]
    have v50 : ENNReal.ofReal (ℓ⁻¹ ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; positivity
    have v193 : ENNReal.ofReal (ℓ⁻¹ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    constructor <;> rintro ⟨hv, heq⟩
    · exact ⟨hv, (ENNReal.mul_right_inj v50 v193).mp heq⟩
    · exact ⟨hv, by rw [heq]⟩
  have hN₂ : Normalized C₂ :=
    { compact := hC₁_comp.image v86
      convex := by
        intro x hx y hy a b ha hb hab
        rcases hx with ⟨x', hx', rfl⟩
        rcases hy with ⟨y', hy', rfl⟩
        refine ⟨a • x' + b • y', hC₁_conv hx' hy' ha hb hab, ?_⟩
        simp only [T]
        apply Q1 <;> simp only [Q19, Q28, Q52, Q63, Q8, Q11]
        · have h1 : a * px x' + b * px y' - px v₀ = a * (px x' - px v₀) + b * (px y' - px v₀) := by
            have := congrArg (· * px v₀) hab; linarith
          rw [h1]; ring
        · have h1 : a * py x' + b * py y' - py v₀ = a * (py x' - py v₀) + b * (py y' - py v₀) := by
            have := congrArg (· * py v₀) hab; linarith
          rw [h1]; ring
      int_ne := by
        obtain ⟨z, hz⟩ := hC₁_int
        have v116 : IsOpen (T '' interior C₁) := by
          change IsOpen (v57 '' interior C₁)
          exact v57.isOpenMap (interior C₁) isOpen_interior
        exact ⟨T z, interior_maximal (image_mono interior_subset) v116 ⟨z, hz, rfl⟩⟩
      bisect_zero := by
        rw [v125]
        have : ℓ * 0 + inner ℝ (mkP 1 0) v₀ = t₀ := by simp [v₀, Q4]
        rwa [this]
      chord_eq := by
        ext z; constructor
        · rintro ⟨⟨q, hq, rfl⟩, hpx⟩
          have hqx : px q = t₀ := by
            simp only [T, Q8, Q52, v₀, Q16] at hpx
            have := (mul_eq_zero.mp hpx).resolve_left (inv_ne_zero hℓ.ne')
            linarith
          have hqS : q ∈ {q ∈ C₁ | px q = t₀} := ⟨hq, hqx⟩
          rw [hS₁_eq] at hqS
          refine ⟨hpx, ?_, ?_⟩
          · simp only [T, Q11, Q63, v₀, Q18]
            exact mul_nonneg (inv_nonneg.mpr hℓ.le) (by linarith [hqS.2.1])
          · simp only [T, Q11, Q63, v₀, Q18]
            rw [inv_mul_le_iff₀ hℓ, mul_one]; dsimp [ℓ]; linarith [hqS.2.2]
        · rintro ⟨hpx, hy0, hy1⟩
          refine ⟨⟨Tinv z, ?_, v58 z⟩, hpx⟩
          have hqS : Tinv z ∈ {q : Plane | px q = t₀ ∧ y₁ ≤ py q ∧ py q ≤ y₂} := by
            refine ⟨by simp [Tinv, v₀, hpx], ?_, ?_⟩
            · simp only [Tinv, v₀, Q28, Q11, Q18]; nlinarith
            · simp only [Tinv, v₀, Q28, Q11, Q18]; dsimp [ℓ]; nlinarith
          rw [← hS₁_eq] at hqS
          exact hqS.1
      minimal := fun v s hbv => by
        rw [v125] at hbv
        have hch : {z ∈ C₂ | inner ℝ v z = s} =
            T '' {q ∈ C₁ | inner ℝ v q = ℓ * s + inner ℝ v v₀} := by
          ext z; constructor
          · rintro ⟨⟨q, hq, rfl⟩, h⟩
            refine ⟨q, ⟨hq, ?_⟩, rfl⟩
            simp only [T, inner_smul_right, inner_sub_right] at h
            have := congrArg (ℓ * ·) h
            rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] at this
            linarith
          · rintro ⟨q, ⟨hq, h⟩, rfl⟩
            refine ⟨⟨q, hq, rfl⟩, ?_⟩
            simp only [T, inner_smul_right, inner_sub_right]
            rw [show inner ℝ v q - inner ℝ v v₀ = ℓ * s by linarith,
              ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
        rw [OMA.S_mo_201359.chordLength, hch, v144]
        have hm := hmin₁ v (ℓ * s + inner ℝ v v₀) hbv
        rw [hch₁_eq] at hm
        have := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hℓ.le)
        rwa [inv_mul_cancel₀ hℓ.ne'] at this }
  -- Apply normalized_main to C₂, p₂ = T (Φ p), r₂ = ℓ⁻¹ * r
  let p₂ := T (Φ p)
  have hp₂ : p₂ ∈ OMA.S_mo_201359.side C₂ (mkP 1 0) 0 := by
    refine ⟨⟨Φ p, ⟨p, hp.1, rfl⟩, rfl⟩, ?_⟩
    simp only [p₂, T, inner_smul_right, inner_sub_right]
    have h1 : inner ℝ (mkP 1 0) (Φ p) ≤ t₀ := (v5 p).mpr hp.2
    have h2 : inner ℝ (mkP 1 0) v₀ = t₀ := by simp [v₀, Q4]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hℓ.le) (by linarith)
  have hres := Q69 hN₂ p₂ hp₂ (ℓ⁻¹ * r) (by positivity)
  -- Pull back both sets from C₂ to C
  have v79 : ∀ S : Set Plane,
      T '' (S ∩ Metric.closedBall (Φ p) r) = (T '' S) ∩ Metric.closedBall p₂ (ℓ⁻¹ * r) := by
    intro S; ext z; constructor
    · rintro ⟨q, ⟨hqS, hqB⟩, rfl⟩
      refine ⟨⟨q, hqS, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, v13]
      exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hqB) (inv_nonneg.mpr hℓ.le)
    · rintro ⟨⟨q, hqS, rfl⟩, hqB⟩
      refine ⟨q, ⟨hqS, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall] at hqB ⊢
      rw [v13] at hqB
      exact le_of_mul_le_mul_left hqB (inv_pos.mpr hℓ)
  have hball_Φ : ∀ S : Set Plane,
      Φ '' (S ∩ Metric.closedBall p r) = (Φ '' S) ∩ Metric.closedBall (Φ p) r := by
    intro S; ext z; constructor
    · rintro ⟨q, ⟨hqS, hqB⟩, rfl⟩
      exact ⟨⟨q, hqS, rfl⟩, by simpa [Metric.mem_closedBall, Φ.isometry.dist_eq] using hqB⟩
    · rintro ⟨⟨q, hqS, rfl⟩, hqB⟩
      exact ⟨q, ⟨hqS, by simpa [Metric.mem_closedBall, Φ.isometry.dist_eq] using hqB⟩, rfl⟩
  have v67 : OMA.S_mo_201359.side C₂ (mkP 1 0) 0 =
      T '' (Φ '' OMA.S_mo_201359.side C u t) := by
    ext z; constructor
    · rintro ⟨⟨_, ⟨q, hqC, rfl⟩, rfl⟩, hle⟩
      refine ⟨Φ q, ⟨q, ⟨hqC, ?_⟩, rfl⟩, rfl⟩
      simp only [T, inner_smul_right, inner_sub_right] at hle
      have hv0 : inner ℝ (mkP 1 0) v₀ = t₀ := by simp [v₀, Q4]
      have h1 : inner ℝ (mkP 1 0) (Φ q) ≤ t₀ := by
        have := mul_nonpos_iff.mp hle
        rcases this with ⟨_, h2⟩ | ⟨h2, _⟩
        · linarith
        · linarith [inv_pos.mpr hℓ]
      exact (v5 q).mp h1
    · rintro ⟨_, ⟨q, ⟨hqC, hqle⟩, rfl⟩, rfl⟩
      refine ⟨⟨Φ q, ⟨q, hqC, rfl⟩, rfl⟩, ?_⟩
      simp only [T, inner_smul_right, inner_sub_right]
      have hv0 : inner ℝ (mkP 1 0) v₀ = t₀ := by simp [v₀, Q4]
      have h1 : inner ℝ (mkP 1 0) (Φ q) ≤ t₀ := (v5 q).mpr hqle
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hℓ.le) (by linarith)
  have v217 : volume (C₂ ∩ Metric.closedBall p₂ (ℓ⁻¹ * r)) =
      ENNReal.ofReal (ℓ⁻¹ ^ 2) * volume (C ∩ Metric.closedBall p r) := by
    dsimp [C₂, C₁]
    rw [← v79, v72, ← hball_Φ,
      hΦ_vol _ (hC.measurableSet.inter Metric.isClosed_closedBall.measurableSet)]
  have v215 : volume (OMA.S_mo_201359.side C₂ (mkP 1 0) 0 ∩ Metric.closedBall p₂ (ℓ⁻¹ * r)) =
      ENNReal.ofReal (ℓ⁻¹ ^ 2) * volume (OMA.S_mo_201359.side C u t ∩ Metric.closedBall p r) := by
    rw [v67, ← v79, v72, ← hball_Φ,
      hΦ_vol _ ((Q5 hC.measurableSet u t).inter Metric.isClosed_closedBall.measurableSet)]
  rw [v217, v215] at hres
  have hres' : ENNReal.ofReal (ℓ⁻¹ ^ 2) *
      (ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r)) ≤
      ENNReal.ofReal (ℓ⁻¹ ^ 2) * volume (OMA.S_mo_201359.side C u t ∩ Metric.closedBall p r) := by
    calc ENNReal.ofReal (ℓ⁻¹ ^ 2) *
          (ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r))
        = ENNReal.ofReal (1 / 102400 : ℝ) *
          (ENNReal.ofReal (ℓ⁻¹ ^ 2) * volume (C ∩ Metric.closedBall p r)) := by ring
      _ ≤ _ := hres
  have v50 : ENNReal.ofReal (ℓ⁻¹ ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; positivity
  have hinv : (ENNReal.ofReal (ℓ⁻¹ ^ 2))⁻¹ *
      (ENNReal.ofReal (ℓ⁻¹ ^ 2) * (ENNReal.ofReal (1 / 102400 : ℝ) * volume (C ∩ Metric.closedBall p r))) ≤
      (ENNReal.ofReal (ℓ⁻¹ ^ 2))⁻¹ *
      (ENNReal.ofReal (ℓ⁻¹ ^ 2) * volume (OMA.S_mo_201359.side C u t ∩ Metric.closedBall p r)) := by
    gcongr
  rw [← mul_assoc, ENNReal.inv_mul_cancel v50 ENNReal.ofReal_ne_top, one_mul] at hinv
  rw [← mul_assoc, ENNReal.inv_mul_cancel v50 ENNReal.ofReal_ne_top, one_mul] at hinv
  exact hinv

end N0

theorem OMA.solution : type_of% @OMA.S_mo_201359.main := N0.Q74
