import OMAStatements.S_mo_261518

namespace MO261518Disproof

noncomputable section

open Set Function TopologicalSpace
open scoped Topology Manifold

abbrev Cyl := UnitAddCircle × Set.Icc (0 : ℝ) 1

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

def pt0 : UnitAddCircle := ((0 : ℝ) : UnitAddCircle)
def ptHalf : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
def ptQuarter : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
def ptThreeQuarter : UnitAddCircle := ((3 / 4 : ℝ) : UnitAddCircle)

def y0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
def y1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

lemma addCircle_coe_ne_of_mem_Ico {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (hab : a ≠ b) : ((a : ℝ) : UnitAddCircle) ≠ ((b : ℝ) : UnitAddCircle) := by
  intro h
  have h' : a ∈ Ico (0 : ℝ) (0 + 1) := by simpa using ha
  have hb' : b ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hb
  exact hab ((AddCircle.coe_eq_coe_iff_of_mem_Ico h' hb').mp h)

lemma pt0_ne_ptHalf : pt0 ≠ ptHalf :=
  addCircle_coe_ne_of_mem_Ico (by norm_num) (by norm_num) (by norm_num)

lemma ptQuarter_ne_pt0 : ptQuarter ≠ pt0 :=
  addCircle_coe_ne_of_mem_Ico (by norm_num) (by norm_num) (by norm_num)

lemma ptQuarter_ne_ptHalf : ptQuarter ≠ ptHalf :=
  addCircle_coe_ne_of_mem_Ico (by norm_num) (by norm_num) (by norm_num)

lemma ptThreeQuarter_ne_pt0 : ptThreeQuarter ≠ pt0 :=
  addCircle_coe_ne_of_mem_Ico (by norm_num) (by norm_num) (by norm_num)

lemma ptThreeQuarter_ne_ptHalf : ptThreeQuarter ≠ ptHalf :=
  addCircle_coe_ne_of_mem_Ico (by norm_num) (by norm_num) (by norm_num)

lemma coe_one_eq_coe_zero : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
  have h := AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)
  simp only [zero_add] at h
  exact h

/-! ### Section 1: ChartedSpace (EuclideanHalfSpace 2) on Cyl -/

def prodToHalfSpace2 : ℝ × EuclideanHalfSpace 1 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨WithLp.toLp 2 ![p.2.1 0, p.1], by simpa using p.2.2⟩
  invFun q := (q.1 1, ⟨WithLp.toLp 2 ![q.1 0], by simpa using q.2⟩)
  left_inv := by
    rintro ⟨x, ⟨v, hv⟩⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    fin_cases i
    rfl
  right_inv := by
    rintro ⟨q, hq⟩
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_fst
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    · apply Continuous.subtype_mk
      apply (PiLp.continuous_toLp 2 _).comp
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

def circleChart (a : ℝ) : OpenPartialHomeomorph UnitAddCircle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

def cylChart (a : ℝ)
    (eI : OpenPartialHomeomorph (Set.Icc (0 : ℝ) 1) (EuclideanHalfSpace 1)) :
    OpenPartialHomeomorph Cyl (EuclideanHalfSpace 2) :=
  ((circleChart a).prod eI).transHomeomorph prodToHalfSpace2

instance instChartedSpaceCyl : ChartedSpace (EuclideanHalfSpace 2) Cyl where
  atlas :=
    { cylChart 0 (IccLeftChart 0 1), cylChart 0 (IccRightChart 0 1),
      cylChart (1 / 2) (IccLeftChart 0 1), cylChart (1 / 2) (IccRightChart 0 1) }
  chartAt p :=
    cylChart (if p.1 = pt0 then (1 / 2 : ℝ) else 0)
      (if p.2.1 < 1 then IccLeftChart 0 1 else IccRightChart 0 1)
  mem_chart_source p := by
    change p ∈ (circleChart _).source ×ˢ _
    refine ⟨?_, ?_⟩
    · by_cases h : p.1 = pt0
      · simp only [h, ↓reduceIte, circleChart, OpenPartialHomeomorph.symm_source,
          AddCircle.openPartialHomeomorphCoe_target, mem_compl_iff, mem_singleton_iff]
        exact pt0_ne_ptHalf
      · simp only [h, ↓reduceIte, circleChart, OpenPartialHomeomorph.symm_source,
          AddCircle.openPartialHomeomorphCoe_target, mem_compl_iff, mem_singleton_iff]
        exact h
    · by_cases hy : p.2.1 < 1
      · simp only [hy, ↓reduceIte, IccLeftChart, mem_ofPred_eq]
      · simp only [hy, ↓reduceIte, IccRightChart, mem_ofPred_eq]
        have h1 : p.2.1 = 1 := le_antisymm p.2.2.2 (not_lt.mp hy)
        linarith
  chart_mem_atlas p := by
    by_cases h : p.1 = pt0 <;> by_cases hy : p.2.1 < 1 <;> simp [h, hy]

lemma mem_boundary_cyl_iff (p : Cyl) :
    p ∈ (modelWithCornersEuclideanHalfSpace 2).boundary Cyl ↔ p.2.1 = 0 ∨ p.2.1 = 1 := by
  change (extChartAt (𝓡∂ 2) p p) ∈ frontier (range (𝓡∂ 2)) ↔ p.2.1 = 0 ∨ p.2.1 = 1
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 : ℝ) = ((if p.2.1 < 1 then IccLeftChart 0 1 else IccRightChart 0 1) p.2).1 0 ↔
    p.2.1 = 0 ∨ p.2.1 = 1
  by_cases hy : p.2.1 < 1
  · simp only [hy, ↓reduceIte]
    change (0 : ℝ) = p.2.1 - 0 ↔ p.2.1 = 0 ∨ p.2.1 = 1
    constructor
    · intro h; left; linarith
    · rintro (h | h) <;> linarith
  · have h1 : p.2.1 = 1 := le_antisymm p.2.2.2 (not_lt.mp hy)
    simp only [hy, ↓reduceIte]
    change (0 : ℝ) = 1 - p.2.1 ↔ p.2.1 = 0 ∨ p.2.1 = 1
    rw [h1]
    simp

/-! ### Section 2: Open submanifolds N1 and N2 -/

def N1Open : Opens Cyl :=
  ⟨{ p : Cyl | p ≠ (pt0, y0) ∧ p ≠ (pt0, y1) },
    isOpen_compl_singleton.inter isOpen_compl_singleton⟩

def N2Open : Opens Cyl :=
  ⟨{ p : Cyl | 0 < p.2.1 ∧ p ≠ (pt0, y1) ∧ p ≠ (ptHalf, y1) },
    (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_compl_singleton.inter isOpen_compl_singleton)⟩

abbrev N1 := ↥N1Open
abbrev N2 := ↥N2Open

lemma mem_boundary_N1_iff (p : N1) :
    p ∈ (modelWithCornersEuclideanHalfSpace 2).boundary N1 ↔ p.1.2.1 = 0 ∨ p.1.2.1 = 1 := by
  rw [ModelWithCorners.boundary_open, mem_preimage, mem_boundary_cyl_iff]

lemma mem_boundary_N2_iff (q : N2) :
    q ∈ (modelWithCornersEuclideanHalfSpace 2).boundary N2 ↔ q.1.2.1 = 1 := by
  rw [ModelWithCorners.boundary_open, mem_preimage, mem_boundary_cyl_iff]
  have hpos : 0 < q.1.2.1 := q.2.1
  constructor
  · rintro (h0 | h1)
    · linarith
    · exact h1
  · intro h1; right; exact h1

/-! ### Section 3: Quotient map lemma and pi1 -/

lemma isQuotientMap_restrictPreimage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {φ : A → B} (hcont : Continuous φ) (hclosed : IsClosedMap φ) (hsurj : Surjective φ)
    (S : Set B) :
    Topology.IsQuotientMap (fun a : { a : A // φ a ∈ S } => (⟨φ a.1, a.2⟩ : S)) := by
  refine IsClosedMap.isQuotientMap ?_ ?_ ?_
  · intro F hF
    rw [isClosed_induced_iff] at hF ⊢
    rcases hF with ⟨F', hF'closed, rfl⟩
    refine ⟨φ '' F', hclosed F' hF'closed, ?_⟩
    ext ⟨b, hb⟩
    simp only [mem_preimage, mem_image, Subtype.exists]
    constructor
    · rintro ⟨a, haF', rfl⟩
      exact ⟨a, hb, haF', rfl⟩
    · rintro ⟨a, _, haF', hba⟩
      exact ⟨a, haF', congrArg Subtype.val hba⟩
  · exact (hcont.comp continuous_subtype_val).subtype_mk _
  · rintro ⟨b, hb⟩
    rcases hsurj b with ⟨a, rfl⟩
    exact ⟨⟨a, hb⟩, rfl⟩

abbrev Q := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

def piCyl (p : Q) : Cyl := (((p.1.1 : ℝ) : UnitAddCircle), p.2)

lemma continuous_piCyl : Continuous piCyl :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_fst)).prodMk
    continuous_snd

lemma surjective_piCyl : Surjective piCyl := by
  rintro ⟨z, y⟩
  have hmem : z ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]; trivial
  rcases hmem with ⟨x, hx, rfl⟩
  rw [zero_add] at hx
  exact ⟨(⟨x, hx⟩, y), rfl⟩

abbrev Q1 := { p : Q // piCyl p ∈ (N1Open : Set Cyl) }

def pi1 (p : Q1) : N1 := ⟨piCyl p.1, p.2⟩

lemma isQuotientMap_pi1 : Topology.IsQuotientMap pi1 :=
  isQuotientMap_restrictPreimage continuous_piCyl continuous_piCyl.isClosedMap surjective_piCyl
    (N1Open : Set Cyl)

def pi1Prod (p : unitInterval × Q1) : unitInterval × N1 := (p.1, pi1 p.2)

lemma isQuotientMap_pi1Prod : Topology.IsQuotientMap pi1Prod := by
  let φ : unitInterval × Q → unitInterval × Cyl := Prod.map id piCyl
  have hcont : Continuous φ := continuous_id.prodMap continuous_piCyl
  have hsurj : Surjective φ := surjective_id.prodMap surjective_piCyl
  let S : Set (unitInterval × Cyl) := Set.univ ×ˢ (N1Open : Set Cyl)
  have hq := isQuotientMap_restrictPreimage hcont hcont.isClosedMap hsurj S
  let e1 : (unitInterval × Q1) ≃ₜ { p : unitInterval × Q // φ p ∈ S } :=
    { toFun := fun p => ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
      invFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  let e2 : ↥S ≃ₜ (unitInterval × N1) :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have hcomp : pi1Prod =
      e2 ∘ (fun a : { a : unitInterval × Q // φ a ∈ S } => (⟨φ a.1, a.2⟩ : S)) ∘ e1 := rfl
  rw [hcomp]
  exact (e2.isQuotientMap.comp hq).comp e1.isQuotientMap

/-! ### Section 4: Explicit formulas for f, g, H, K, and homotopy equivalence -/

def alpha0 (x y : ℝ) : ℝ :=
  x * (1 - x) * max (1 - 2 * y) 0 / (x * (1 - x) + y)

def alpha1 (x y : ℝ) : ℝ :=
  x * (1 - x) * max (2 * y - 1) 0 / (x * (1 - x) + (1 - y))

def delta (x y : ℝ) : ℝ :=
  alpha1 x y * (1 - x) / 2 - alpha0 x y * x / 2

lemma piCyl_mem_N1_iff (p : Q) :
    piCyl p ∈ (N1Open : Set Cyl) ↔
      ¬((p.1.1 = 0 ∨ p.1.1 = 1) ∧ (p.2.1 = 0 ∨ p.2.1 = 1)) := by
  have hcoe : ((p.1.1 : ℝ) : UnitAddCircle) = pt0 ↔ p.1.1 = 0 ∨ p.1.1 = 1 := by
    by_cases h1 : p.1.1 = 1
    · simp only [h1, or_true, iff_true, pt0]
      exact coe_one_eq_coe_zero
    · have hlt : p.1.1 < 1 := lt_of_le_of_ne p.1.2.2 h1
      have hmem : p.1.1 ∈ Ico (0 : ℝ) (0 + 1) := ⟨p.1.2.1, by linarith⟩
      have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
      simp only [h1, or_false, pt0]
      exact AddCircle.coe_eq_coe_iff_of_mem_Ico hmem h0
  change (piCyl p ≠ (pt0, y0) ∧ piCyl p ≠ (pt0, y1)) ↔ _
  simp only [piCyl, ne_eq, Prod.mk.injEq, Subtype.ext_iff, y0, y1]
  rw [hcoe]
  tauto

lemma denom0_pos {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hN1 : ¬((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1))) : 0 < x * (1 - x) + y := by
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ y := hy.1
  by_contra hle
  push Not at hle
  have hy0 : y = 0 := by linarith
  have hx0 : x * (1 - x) = 0 := by linarith
  rcases mul_eq_zero.mp hx0 with rfl | hx1
  · exact hN1 ⟨Or.inl rfl, Or.inl hy0⟩
  · exact hN1 ⟨Or.inr (by linarith), Or.inl hy0⟩

lemma denom1_pos {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hN1 : ¬((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1))) : 0 < x * (1 - x) + (1 - y) := by
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  by_contra hle
  push Not at hle
  have hy1 : y = 1 := by linarith
  have hx0 : x * (1 - x) = 0 := by linarith
  rcases mul_eq_zero.mp hx0 with rfl | hx1
  · exact hN1 ⟨Or.inl rfl, Or.inr hy1⟩
  · exact hN1 ⟨Or.inr (by linarith), Or.inr hy1⟩

lemma alpha0_nonneg {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ alpha0 x y := by
  unfold alpha0
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ max (1 - 2 * y) 0 := le_max_right _ _
  have h3 : 0 ≤ x * (1 - x) + y := add_nonneg h1 hy.1
  exact div_nonneg (mul_nonneg h1 h2) h3

lemma alpha1_nonneg {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ alpha1 x y := by
  unfold alpha1
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ max (2 * y - 1) 0 := le_max_right _ _
  have h3 : 0 ≤ x * (1 - x) + (1 - y) := add_nonneg h1 (sub_nonneg.mpr hy.2)
  exact div_nonneg (mul_nonneg h1 h2) h3

lemma alpha0_eq_zero_of_half_le {x y : ℝ} (hy : 1 / 2 ≤ y) : alpha0 x y = 0 := by
  unfold alpha0
  rw [max_eq_right (by linarith : 1 - 2 * y ≤ 0), mul_zero, zero_div]

lemma alpha1_eq_zero_of_le_half {x y : ℝ} (hy : y ≤ 1 / 2) : alpha1 x y = 0 := by
  unfold alpha1
  rw [max_eq_right (by linarith : 2 * y - 1 ≤ 0), mul_zero, zero_div]

lemma alpha0_le_one {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hN1 : ¬((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1))) : alpha0 x y ≤ 1 := by
  unfold alpha0
  have hden := denom0_pos hx hy hN1
  rw [div_le_one hden]
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hmax : max (1 - 2 * y) 0 ≤ 1 := max_le (by linarith [hy.1]) (by norm_num)
  nlinarith [hy.1]

lemma alpha1_le_one {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hN1 : ¬((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1))) : alpha1 x y ≤ 1 := by
  unfold alpha1
  have hden := denom1_pos hx hy hN1
  rw [div_le_one hden]
  have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hmax : max (2 * y - 1) 0 ≤ 1 := max_le (by linarith [hy.2]) (by norm_num)
  nlinarith [hy.2]

lemma alpha0_add_alpha1_le_one {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hN1 : ¬((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1))) : alpha0 x y + alpha1 x y ≤ 1 := by
  by_cases h : y ≤ 1 / 2
  · rw [alpha1_eq_zero_of_le_half h, add_zero]; exact alpha0_le_one hx hy hN1
  · rw [alpha0_eq_zero_of_half_le (le_of_not_ge h), zero_add]; exact alpha1_le_one hx hy hN1

lemma alpha0_add_alpha1_lt_one_of_interior {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy0 : 0 < y) (hy1 : y < 1) : alpha0 x y + alpha1 x y < 1 := by
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy1.le⟩
  have hN1 : ¬((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)) := by
    rintro ⟨_, rfl | rfl⟩ <;> linarith
  by_cases h : y ≤ 1 / 2
  · rw [alpha1_eq_zero_of_le_half h, add_zero]
    unfold alpha0
    have hden := denom0_pos hx hy hN1
    rw [div_lt_one hden]
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hmax : max (1 - 2 * y) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    nlinarith
  · rw [alpha0_eq_zero_of_half_le (le_of_not_ge h), zero_add]
    unfold alpha1
    have hden := denom1_pos hx hy hN1
    rw [div_lt_one hden]
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hmax : max (2 * y - 1) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    nlinarith

lemma alpha0_at_zero_x (y : ℝ) : alpha0 0 y = 0 := by simp [alpha0]
lemma alpha0_at_one_x (y : ℝ) : alpha0 1 y = 0 := by simp [alpha0]
lemma alpha1_at_zero_x (y : ℝ) : alpha1 0 y = 0 := by simp [alpha1]
lemma alpha1_at_one_x (y : ℝ) : alpha1 1 y = 0 := by simp [alpha1]
lemma delta_at_zero_x (y : ℝ) : delta 0 y = 0 := by simp [delta, alpha0, alpha1]
lemma delta_at_one_x (y : ℝ) : delta 1 y = 0 := by simp [delta, alpha0, alpha1]

lemma alpha0_at_y0 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : alpha0 x 0 = 1 := by
  unfold alpha0
  have hpos : x * (1 - x) ≠ 0 := ne_of_gt (mul_pos hx0 (sub_pos.mpr hx1))
  rw [show (1 : ℝ) - 2 * 0 = 1 by norm_num, max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
    mul_one, add_zero, div_self hpos]

lemma alpha1_at_y1 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : alpha1 x 1 = 1 := by
  unfold alpha1
  have hpos : x * (1 - x) ≠ 0 := ne_of_gt (mul_pos hx0 (sub_pos.mpr hx1))
  rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
    mul_one, sub_self, add_zero, div_self hpos]

lemma delta_at_y0 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : delta x 0 = -x / 2 := by
  unfold delta
  rw [alpha1_eq_zero_of_le_half (by norm_num), alpha0_at_y0 hx0 hx1]
  ring

lemma delta_at_y1 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : delta x 1 = (1 - x) / 2 := by
  unfold delta
  rw [alpha0_eq_zero_of_half_le (by norm_num), alpha1_at_y1 hx0 hx1]
  ring

lemma delta_at_half (x : ℝ) : delta x (1 / 2) = 0 := by
  unfold delta
  rw [alpha0_eq_zero_of_half_le le_rfl, alpha1_eq_zero_of_le_half le_rfl]
  ring

lemma coord_N1_props (p : N1) :
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1.1 : ℝ)
    let y : ℝ := p.1.2.1
    x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧ ¬((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)) := by
  intro x y
  have hx_ico : x ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 p.1.1).2
  rw [zero_add] at hx_ico
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx_ico.1, hx_ico.2.le⟩
  have hy : y ∈ Icc (0 : ℝ) 1 := p.1.2.2
  refine ⟨hx, hy, ?_⟩
  have hcoe : ((x : ℝ) : UnitAddCircle) = p.1.1 := AddCircle.coe_equivIco
  rintro ⟨hx0 | hx1, hy0 | hy1⟩
  · apply p.2.1
    ext
    · rw [← hcoe, hx0]; rfl
    · exact hy0
  · apply p.2.2
    ext
    · rw [← hcoe, hx0]; rfl
    · exact hy1
  · linarith [hx_ico.2]
  · linarith [hx_ico.2]

def fFun (p : N1) : N2 :=
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1.1 : ℝ)
  let y : ℝ := p.1.2.1
  let h := coord_N1_props p
  let v : ℝ := (1 + alpha0 x y + alpha1 x y) / 2
  have hv0 : 0 ≤ v := by
    have := alpha0_nonneg h.1 h.2.1
    have := alpha1_nonneg h.1 h.2.1
    dsimp [v]; linarith
  have hv1 : v ≤ 1 := by
    have := alpha0_add_alpha1_le_one h.1 h.2.1 h.2.2
    dsimp [v]; linarith
  have hv_pos : 0 < v := by
    have := alpha0_nonneg h.1 h.2.1
    have := alpha1_nonneg h.1 h.2.1
    dsimp [v]; linarith
  have hne : ∀ c : UnitAddCircle, c = pt0 ∨ c = ptHalf →
      ((p.1.1 + ((delta x y : ℝ) : UnitAddCircle), (⟨v, hv0, hv1⟩ : Set.Icc (0 : ℝ) 1)) : Cyl) ≠
        (c, y1) := by
    intro c hc heq
    have hv_eq : v = 1 := congrArg (fun q : Cyl => q.2.1) heq
    have ha_sum : alpha0 x y + alpha1 x y = 1 := by dsimp [v] at hv_eq; linarith
    have hy01 : y = 0 ∨ y = 1 := by
      by_contra hnot
      push Not at hnot
      have hlt := alpha0_add_alpha1_lt_one_of_interior h.1
        (lt_of_le_of_ne h.2.1.1 (Ne.symm hnot.1)) (lt_of_le_of_ne h.2.1.2 hnot.2)
      linarith
    have hx_ico : x ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 p.1.1).2
    rw [zero_add] at hx_ico
    have hx0 : 0 < x := by
      refine lt_of_le_of_ne hx_ico.1 (fun hx0' => h.2.2 ⟨Or.inl hx0'.symm, hy01⟩)
    have hx1 : x < 1 := hx_ico.2
    have hcoe : ((x : ℝ) : UnitAddCircle) = p.1.1 := AddCircle.coe_equivIco
    have hu_eq : ((x + delta x y : ℝ) : UnitAddCircle) = c := by
      have := congrArg Prod.fst heq
      simpa [← hcoe, QuotientAddGroup.mk_add] using this
    rcases hy01 with hy0 | hy1
    · rw [hy0, delta_at_y0 hx0 hx1] at hu_eq
      have hval : x + -x / 2 = x / 2 := by ring
      rw [hval] at hu_eq
      rcases hc with rfl | rfl
      · exact addCircle_coe_ne_of_mem_Ico ⟨by linarith, by linarith⟩ (by norm_num) (by linarith) hu_eq
      · exact addCircle_coe_ne_of_mem_Ico ⟨by linarith, by linarith⟩ (by norm_num) (by linarith) hu_eq
    · rw [hy1, delta_at_y1 hx0 hx1] at hu_eq
      have hval : x + (1 - x) / 2 = (x + 1) / 2 := by ring
      rw [hval] at hu_eq
      rcases hc with rfl | rfl
      · exact addCircle_coe_ne_of_mem_Ico ⟨by linarith, by linarith⟩ (by norm_num) (by linarith) hu_eq
      · exact addCircle_coe_ne_of_mem_Ico ⟨by linarith, by linarith⟩ (by norm_num) (by linarith) hu_eq
  ⟨(p.1.1 + ((delta x y : ℝ) : UnitAddCircle), ⟨v, hv0, hv1⟩),
    ⟨hv_pos, hne pt0 (Or.inl rfl), hne ptHalf (Or.inr rfl)⟩⟩

lemma fFun_comp_pi1 (q : Q1) :
    ((fFun (pi1 q)).1 : Cyl) =
      ((((q.1.1.1 + delta q.1.1.1 q.1.2.1 : ℝ) : UnitAddCircle)),
        ⟨(1 + alpha0 q.1.1.1 q.1.2.1 + alpha1 q.1.1.1 q.1.2.1) / 2,
          by
            have := alpha0_nonneg q.1.1.2 q.1.2.2
            have := alpha1_nonneg q.1.1.2 q.1.2.2
            linarith,
          by
            have hN1 := (piCyl_mem_N1_iff q.1).mp q.2
            have := alpha0_add_alpha1_le_one q.1.1.2 q.1.2.2 hN1
            linarith⟩) := by
  dsimp [fFun, pi1, piCyl]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · dsimp only
    by_cases hx1 : q.1.1.1 = 1
    · have heq0 : (AddCircle.equivIco (1 : ℝ) 0 ((1 : ℝ) : UnitAddCircle) : ℝ) = 0 := by
        rw [coe_one_eq_coe_zero]
        exact AddCircle.equivIco_coe_of_mem (by norm_num)
      simp only [hx1, heq0, delta_at_zero_x, delta_at_one_x]
    · have hx_ico : q.1.1.1 ∈ Ico (0 : ℝ) (0 + 1) :=
        ⟨q.1.1.2.1, by linarith [lt_of_le_of_ne q.1.1.2.2 hx1]⟩
      have heqx : (AddCircle.equivIco (1 : ℝ) 0 ((q.1.1.1 : ℝ) : UnitAddCircle) : ℝ) = q.1.1.1 :=
        AddCircle.equivIco_coe_of_mem hx_ico
      rw [heqx]
  · dsimp only
    by_cases hx1 : q.1.1.1 = 1
    · have heq0 : (AddCircle.equivIco (1 : ℝ) 0 ((1 : ℝ) : UnitAddCircle) : ℝ) = 0 := by
        rw [coe_one_eq_coe_zero]
        exact AddCircle.equivIco_coe_of_mem (by norm_num)
      simp only [hx1, heq0, alpha0_at_zero_x, alpha0_at_one_x, alpha1_at_zero_x, alpha1_at_one_x]
    · have hx_ico : q.1.1.1 ∈ Ico (0 : ℝ) (0 + 1) :=
        ⟨q.1.1.2.1, by linarith [lt_of_le_of_ne q.1.1.2.2 hx1]⟩
      have heqx : (AddCircle.equivIco (1 : ℝ) 0 ((q.1.1.1 : ℝ) : UnitAddCircle) : ℝ) = q.1.1.1 :=
        AddCircle.equivIco_coe_of_mem hx_ico
      rw [heqx]

lemma continuous_alpha0_Q1 : Continuous (fun q : Q1 => alpha0 q.1.1.1 q.1.2.1) := by
  unfold alpha0
  have hx : Continuous (fun q : Q1 => q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hy : Continuous (fun q : Q1 => q.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro q
    exact ne_of_gt (denom0_pos q.1.1.2 q.1.2.2 ((piCyl_mem_N1_iff q.1).mp q.2))

lemma continuous_alpha1_Q1 : Continuous (fun q : Q1 => alpha1 q.1.1.1 q.1.2.1) := by
  unfold alpha1
  have hx : Continuous (fun q : Q1 => q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hy : Continuous (fun q : Q1 => q.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro q
    exact ne_of_gt (denom1_pos q.1.1.2 q.1.2.2 ((piCyl_mem_N1_iff q.1).mp q.2))

lemma continuous_delta_Q1 : Continuous (fun q : Q1 => delta q.1.1.1 q.1.2.1) := by
  unfold delta
  have hx : Continuous (fun q : Q1 => q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have h0 := continuous_alpha0_Q1
  have h1 := continuous_alpha1_Q1
  fun_prop

lemma continuous_fFun : Continuous fFun := by
  rw [isQuotientMap_pi1.continuous_iff]
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have hx : Continuous (fun q : Q1 => q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have h0 := continuous_alpha0_Q1
  have h1 := continuous_alpha1_Q1
  have hd := continuous_delta_Q1
  have hc : Continuous (fun q : Q1 =>
      ((((q.1.1.1 + delta q.1.1.1 q.1.2.1 : ℝ) : UnitAddCircle)),
        (⟨(1 + alpha0 q.1.1.1 q.1.2.1 + alpha1 q.1.1.1 q.1.2.1) / 2,
          by
            have := alpha0_nonneg q.1.1.2 q.1.2.2
            have := alpha1_nonneg q.1.1.2 q.1.2.2
            linarith,
          by
            have hN1 := (piCyl_mem_N1_iff q.1).mp q.2
            have := alpha0_add_alpha1_le_one q.1.1.2 q.1.2.2 hN1
            linarith⟩ : Set.Icc (0 : ℝ) 1))) := by
    refine Continuous.prodMk ?_ ?_
    · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (hx.add hd)
    · apply Continuous.subtype_mk
      fun_prop
  exact hc.congr (fun q => (fFun_comp_pi1 q).symm)

def gFun (q : N2) : N1 :=
  ⟨(q.1.1, ⟨1 / 2, by norm_num⟩), by
    refine ⟨?_, ?_⟩ <;> intro heq <;>
      have h2 := congrArg (fun p : Cyl => p.2.1) heq <;>
      norm_num [y0, y1] at h2⟩

lemma continuous_gFun : Continuous gFun := by
  apply Continuous.subtype_mk
  exact (continuous_fst.comp continuous_subtype_val).prodMk continuous_const

def HFun (p : unitInterval × N1) : N1 :=
  let t : ℝ := p.1.1
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.2.1.1 : ℝ)
  let y : ℝ := p.2.1.2.1
  let y' : ℝ := (1 - t) * y + t / 2
  have hy0 : 0 ≤ y' := by dsimp [y', t, y]; nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1]
  have hy1 : y' ≤ 1 := by dsimp [y', t, y]; nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.2]
  have hne0 : ((p.2.1.1 + ((t * delta x y : ℝ) : UnitAddCircle),
      (⟨y', hy0, hy1⟩ : Set.Icc (0 : ℝ) 1)) : Cyl) ≠ (pt0, y0) := by
    intro heq
    have hy'_eq : y' = 0 := congrArg (fun q : Cyl => q.2.1) heq
    have ht0 : t = 0 := by dsimp [y', t, y] at hy'_eq ⊢; nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1]
    have hy_eq : y = 0 := by dsimp [y'] at hy'_eq; rw [ht0] at hy'_eq; linarith
    have hz_eq : p.2.1.1 = pt0 := by
      have := congrArg Prod.fst heq
      rw [ht0, zero_mul, show ((0 : ℝ) : UnitAddCircle) = 0 from rfl, add_zero] at this
      exact this
    exact p.2.2.1 (Prod.ext hz_eq (Subtype.ext hy_eq))
  have hne1 : ((p.2.1.1 + ((t * delta x y : ℝ) : UnitAddCircle),
      (⟨y', hy0, hy1⟩ : Set.Icc (0 : ℝ) 1)) : Cyl) ≠ (pt0, y1) := by
    intro heq
    have hy'_eq : y' = 1 := congrArg (fun q : Cyl => q.2.1) heq
    have ht0 : t = 0 := by dsimp [y', t, y] at hy'_eq ⊢; nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.2]
    have hy_eq : y = 1 := by dsimp [y'] at hy'_eq; rw [ht0] at hy'_eq; linarith
    have hz_eq : p.2.1.1 = pt0 := by
      have := congrArg Prod.fst heq
      rw [ht0, zero_mul, show ((0 : ℝ) : UnitAddCircle) = 0 from rfl, add_zero] at this
      exact this
    exact p.2.2.2 (Prod.ext hz_eq (Subtype.ext hy_eq))
  ⟨(p.2.1.1 + ((t * delta x y : ℝ) : UnitAddCircle), ⟨y', hy0, hy1⟩), ⟨hne0, hne1⟩⟩

lemma continuous_HFun : Continuous HFun := by
  rw [isQuotientMap_pi1Prod.continuous_iff]
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have ht : Continuous (fun p : unitInterval × Q1 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : unitInterval × Q1 => p.2.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hy : Continuous (fun p : unitInterval × Q1 => p.2.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hd : Continuous (fun p : unitInterval × Q1 => delta p.2.1.1.1 p.2.1.2.1) :=
    continuous_delta_Q1.comp continuous_snd
  have hc : Continuous (fun p : unitInterval × Q1 =>
      ((((p.2.1.1.1 + p.1.1 * delta p.2.1.1.1 p.2.1.2.1 : ℝ) : UnitAddCircle)),
        (⟨(1 - p.1.1) * p.2.1.2.1 + p.1.1 / 2,
          by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1],
          by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.2]⟩ : Set.Icc (0 : ℝ) 1))) := by
    refine Continuous.prodMk ?_ ?_
    · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (hx.add (ht.mul hd))
    · apply Continuous.subtype_mk
      fun_prop
  refine hc.congr ?_
  rintro ⟨t, q⟩
  dsimp [HFun, pi1Prod, pi1, piCyl]
  refine Prod.ext ?_ rfl
  dsimp only
  by_cases hx1 : q.1.1.1 = 1
  · have heq0 : (AddCircle.equivIco (1 : ℝ) 0 ((1 : ℝ) : UnitAddCircle) : ℝ) = 0 := by
      rw [coe_one_eq_coe_zero]; exact AddCircle.equivIco_coe_of_mem (by norm_num)
    simp only [hx1, heq0, delta_at_zero_x, delta_at_one_x, mul_zero]
  · have hx_ico : q.1.1.1 ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨q.1.1.2.1, by linarith [lt_of_le_of_ne q.1.1.2.2 hx1]⟩
    have heqx : (AddCircle.equivIco (1 : ℝ) 0 ((q.1.1.1 : ℝ) : UnitAddCircle) : ℝ) = q.1.1.1 :=
      AddCircle.equivIco_coe_of_mem hx_ico
    rw [heqx]

def KFun (p : unitInterval × N2) : N2 :=
  let t : ℝ := p.1.1
  let v : ℝ := p.2.1.2.1
  let v' : ℝ := (1 - t) * v + t / 2
  have hv0 : 0 ≤ v' := by dsimp [v', t, v]; nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1]
  have hv1 : v' ≤ 1 := by dsimp [v', t, v]; nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.2]
  have hv_pos : 0 < v' := by
    have ht0 := p.1.2.1
    have ht1 := p.1.2.2
    have hv := p.2.2.1
    by_cases ht : t = 0
    · dsimp [v', t, v] at ht ⊢; rw [ht]; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      dsimp [v', t, v] at ht_pos ⊢; nlinarith
  have hne : ∀ c : UnitAddCircle, p.2.1 ≠ (c, y1) →
      ((p.2.1.1, (⟨v', hv0, hv1⟩ : Set.Icc (0 : ℝ) 1)) : Cyl) ≠ (c, y1) := by
    intro c hc heq
    have hz : p.2.1.1 = c := congrArg Prod.fst heq
    have hv'_eq : v' = 1 := congrArg (fun q : Cyl => q.2.1) heq
    have ht0 : t = 0 := by dsimp [v', t, v] at hv'_eq ⊢; nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.2]
    have hv_eq : v = 1 := by dsimp [v'] at hv'_eq; rw [ht0] at hv'_eq; linarith
    exact hc (Prod.ext hz (Subtype.ext hv_eq))
  ⟨(p.2.1.1, ⟨v', hv0, hv1⟩), ⟨hv_pos, hne pt0 p.2.2.2.1, hne ptHalf p.2.2.2.2⟩⟩

lemma continuous_KFun : Continuous KFun := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) ?_
  apply Continuous.subtype_mk
  have ht : Continuous (fun p : unitInterval × N2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun p : unitInterval × N2 => p.2.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  fun_prop

def fHomotopyEquiv : ContinuousMap.HomotopyEquiv N1 N2 where
  toFun := ⟨fFun, continuous_fFun⟩
  invFun := ⟨gFun, continuous_gFun⟩
  left_inv := by
    refine ⟨{
      toFun := fun p => HFun (⟨1 - p.1.1, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, p.2)
      continuous_toFun := by
        refine continuous_HFun.comp (Continuous.prodMk ?_ continuous_snd)
        apply Continuous.subtype_mk
        exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
      map_zero_left := by
        intro p
        apply Subtype.ext
        dsimp [HFun, gFun, fFun]
        ext <;> simp
      map_one_left := by
        intro p
        apply Subtype.ext
        dsimp [HFun]
        ext
        · simp [show ((0 : ℝ) : UnitAddCircle) = 0 from rfl]
        · simp }⟩
  right_inv := by
    refine ⟨{
      toFun := fun p => KFun (⟨1 - p.1.1, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, p.2)
      continuous_toFun := by
        refine continuous_KFun.comp (Continuous.prodMk ?_ continuous_snd)
        apply Continuous.subtype_mk
        exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
      map_zero_left := by
        intro q
        apply Subtype.ext
        dsimp [KFun, fFun, gFun]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · dsimp only
          rw [delta_at_half, show ((0 : ℝ) : UnitAddCircle) = 0 from rfl, add_zero]
        · dsimp only
          rw [alpha0_eq_zero_of_half_le le_rfl, alpha1_eq_zero_of_le_half le_rfl]
          norm_num
      map_one_left := by
        intro q
        apply Subtype.ext
        dsimp [KFun]
        ext
        · rfl
        · simp }⟩

/-! ### Section 5: Boundary homeomorphism ∂N1 ≃ₜ ∂N2 agreeing with f -/

abbrev BdryN1 := (modelWithCornersEuclideanHalfSpace 2).boundary N1
abbrev BdryN2 := (modelWithCornersEuclideanHalfSpace 2).boundary N2

lemma fFun_maps_bdry (p : BdryN1) : fFun p.1 ∈ (modelWithCornersEuclideanHalfSpace 2).boundary N2 := by
  rw [mem_boundary_N2_iff]
  have hp : p.1.1.2.1 = 0 ∨ p.1.1.2.1 = 1 := (mem_boundary_N1_iff p.1).mp p.2
  have h := coord_N1_props p.1
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1.1.1 : ℝ)
  have hx_ico : x ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 p.1.1.1).2
  rw [zero_add] at hx_ico
  have hx0 : 0 < x := lt_of_le_of_ne hx_ico.1 (fun hx0' => h.2.2 ⟨Or.inl hx0'.symm, hp⟩)
  have hx1 : x < 1 := hx_ico.2
  dsimp [fFun]
  rcases hp with h0 | h1
  · rw [h0, alpha0_at_y0 hx0 hx1, alpha1_eq_zero_of_le_half (by norm_num)]; norm_num
  · rw [h1, alpha0_eq_zero_of_half_le (by norm_num), alpha1_at_y1 hx0 hx1]; norm_num

lemma fFun_bdry_y0 {p : N1} (hy : p.1.2.1 = 0) :
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1.1 : ℝ)
    (fFun p).1 = (((x / 2 : ℝ) : UnitAddCircle), y1) := by
  intro x
  have h := coord_N1_props p
  have hx_ico : x ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 p.1.1).2
  rw [zero_add] at hx_ico
  have hx0 : 0 < x := lt_of_le_of_ne hx_ico.1 (fun hx0' => h.2.2 ⟨Or.inl hx0'.symm, Or.inl hy⟩)
  have hx1 : x < 1 := hx_ico.2
  have hcoe : ((x : ℝ) : UnitAddCircle) = p.1.1 := AddCircle.coe_equivIco
  dsimp [fFun]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · dsimp only
    rw [hy, delta_at_y0 hx0 hx1, ← hcoe, ← QuotientAddGroup.mk_add]
    congr 1; ring
  · dsimp only [y1]
    rw [hy, alpha0_at_y0 hx0 hx1, alpha1_eq_zero_of_le_half (by norm_num)]
    norm_num

lemma fFun_bdry_y1 {p : N1} (hy : p.1.2.1 = 1) :
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1.1 : ℝ)
    (fFun p).1 = ((((x + 1) / 2 : ℝ) : UnitAddCircle), y1) := by
  intro x
  have h := coord_N1_props p
  have hx_ico : x ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 p.1.1).2
  rw [zero_add] at hx_ico
  have hx0 : 0 < x := lt_of_le_of_ne hx_ico.1 (fun hx0' => h.2.2 ⟨Or.inl hx0'.symm, Or.inr hy⟩)
  have hx1 : x < 1 := hx_ico.2
  have hcoe : ((x : ℝ) : UnitAddCircle) = p.1.1 := AddCircle.coe_equivIco
  dsimp [fFun]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · dsimp only
    rw [hy, delta_at_y1 hx0 hx1, ← hcoe, ← QuotientAddGroup.mk_add]
    congr 1; ring
  · dsimp only [y1]
    rw [hy, alpha0_eq_zero_of_half_le (by norm_num), alpha1_at_y1 hx0 hx1]
    norm_num

def vCoord (q : BdryN2) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 q.1.1.1 : ℝ)

lemma vCoord_props (q : BdryN2) : 0 < vCoord q ∧ vCoord q < 1 ∧ vCoord q ≠ 1 / 2 := by
  have hy1 : q.1.1.2 = y1 := Subtype.ext ((mem_boundary_N2_iff q.1).mp q.2)
  have hv_ico : vCoord q ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 q.1.1.1).2
  rw [zero_add] at hv_ico
  have hcoe : ((vCoord q : ℝ) : UnitAddCircle) = q.1.1.1 := AddCircle.coe_equivIco
  refine ⟨?_, hv_ico.2, ?_⟩
  · refine lt_of_le_of_ne hv_ico.1 ?_
    intro h0
    apply q.1.2.2.1
    exact Prod.ext (by rw [← hcoe, ← h0]; rfl) hy1
  · intro hhalf
    apply q.1.2.2.2
    exact Prod.ext (by rw [← hcoe, hhalf]; rfl) hy1

lemma continuous_vCoord : Continuous vCoord := by
  rw [continuous_iff_continuousAt]
  intro q
  have hne : q.1.1.1 ≠ ((0 : ℝ) : UnitAddCircle) := by
    intro h0
    exact q.1.2.2.1 (Prod.ext h0 (Subtype.ext ((mem_boundary_N2_iff q.1).mp q.2)))
  have h1 : ContinuousAt (fun z : UnitAddCircle => (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) q.1.1.1 :=
    continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco (1 : ℝ) 0 hne)
  have h2 : ContinuousAt (fun q' : BdryN2 => q'.1.1.1) q :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt
  exact ContinuousAt.comp (f := fun q' : BdryN2 => q'.1.1.1) h1 h2

def hBdryInvFun (q : BdryN2) : BdryN1 :=
  let v := vCoord q
  have hv := vCoord_props q
  if hlt : v < 1 / 2 then
    ⟨⟨(((2 * v : ℝ) : UnitAddCircle), y0),
      by
        have hne0 : ((2 * v : ℝ) : UnitAddCircle) ≠ pt0 :=
          addCircle_coe_ne_of_mem_Ico ⟨by linarith, by linarith⟩ (by norm_num) (by linarith)
        exact ⟨fun h => hne0 (congrArg Prod.fst h), fun h => hne0 (congrArg Prod.fst h)⟩⟩,
      by rw [mem_boundary_N1_iff]; left; rfl⟩
  else
    have hgt : 1 / 2 < v := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hv.2.2)
    ⟨⟨(((2 * v - 1 : ℝ) : UnitAddCircle), y1),
      by
        have hne0 : ((2 * v - 1 : ℝ) : UnitAddCircle) ≠ pt0 :=
          addCircle_coe_ne_of_mem_Ico ⟨by linarith, by linarith⟩ (by norm_num) (by linarith)
        exact ⟨fun h => hne0 (congrArg Prod.fst h), fun h => hne0 (congrArg Prod.fst h)⟩⟩,
      by rw [mem_boundary_N1_iff]; right; rfl⟩

lemma hBdryInvFun_of_lt {q : BdryN2} (hlt : vCoord q < 1 / 2) :
    (hBdryInvFun q).1.1 = (((2 * vCoord q : ℝ) : UnitAddCircle), y0) := by
  unfold hBdryInvFun
  dsimp only
  rw [dif_pos hlt]

lemma hBdryInvFun_of_not_lt {q : BdryN2} (hnlt : ¬ vCoord q < 1 / 2) :
    (hBdryInvFun q).1.1 = (((2 * vCoord q - 1 : ℝ) : UnitAddCircle), y1) := by
  unfold hBdryInvFun
  dsimp only
  rw [dif_neg hnlt]

lemma continuous_hBdryInvFun : Continuous hBdryInvFun := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro q
  have hv := vCoord_props q
  by_cases hlt : vCoord q < 1 / 2
  · have hopen : IsOpen { q' : BdryN2 | vCoord q' < 1 / 2 } :=
      isOpen_Iio.preimage continuous_vCoord
    have hcont : Continuous (fun q' : BdryN2 => ((((2 * vCoord q' : ℝ) : UnitAddCircle)), y0)) :=
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_vCoord)).prodMk
        continuous_const
    refine hcont.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hlt] with q' hq'
    exact (hBdryInvFun_of_lt hq').symm
  · have hgt : 1 / 2 < vCoord q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hv.2.2)
    have hopen : IsOpen { q' : BdryN2 | 1 / 2 < vCoord q' } :=
      isOpen_Ioi.preimage continuous_vCoord
    have hcont : Continuous (fun q' : BdryN2 => ((((2 * vCoord q' - 1 : ℝ) : UnitAddCircle)), y1)) :=
      ((AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_const.mul continuous_vCoord).sub continuous_const)).prodMk continuous_const
    refine hcont.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hgt] with q' hq'
    exact (hBdryInvFun_of_not_lt (not_lt.mpr hq'.le)).symm

def hBdry : BdryN1 ≃ₜ BdryN2 where
  toFun p := ⟨fFun p.1, fFun_maps_bdry p⟩
  invFun := hBdryInvFun
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    have hp : p.1.1.2.1 = 0 ∨ p.1.1.2.1 = 1 := (mem_boundary_N1_iff p.1).mp p.2
    have h := coord_N1_props p.1
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p.1.1.1 : ℝ)
    have hx_ico : x ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 p.1.1.1).2
    rw [zero_add] at hx_ico
    have hx0 : 0 < x := lt_of_le_of_ne hx_ico.1 (fun hx0' => h.2.2 ⟨Or.inl hx0'.symm, hp⟩)
    have hx1 : x < 1 := hx_ico.2
    have hcoe : ((x : ℝ) : UnitAddCircle) = p.1.1.1 := AddCircle.coe_equivIco
    rcases hp with hy0 | hy1
    · have hf := fFun_bdry_y0 hy0
      have hv : vCoord ⟨fFun p.1, fFun_maps_bdry p⟩ = x / 2 := by
        dsimp [vCoord]
        rw [congrArg Prod.fst hf]
        exact AddCircle.equivIco_coe_of_mem ⟨by linarith, by linarith⟩
      have hlt : vCoord ⟨fFun p.1, fFun_maps_bdry p⟩ < 1 / 2 := by linarith
      rw [hBdryInvFun_of_lt hlt, hv]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [show 2 * (x / 2) = x by ring, hcoe]
      · exact hy0.symm
    · have hf := fFun_bdry_y1 hy1
      have hv : vCoord ⟨fFun p.1, fFun_maps_bdry p⟩ = (x + 1) / 2 := by
        dsimp [vCoord]
        rw [congrArg Prod.fst hf]
        exact AddCircle.equivIco_coe_of_mem ⟨by linarith, by linarith⟩
      have hnotlt : ¬ (vCoord ⟨fFun p.1, fFun_maps_bdry p⟩ < 1 / 2) := by linarith
      rw [hBdryInvFun_of_not_lt hnotlt, hv]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [show 2 * ((x + 1) / 2) - 1 = x by ring, hcoe]
      · exact hy1.symm
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    have hv := vCoord_props q
    have hy1 : q.1.1.2 = y1 := Subtype.ext ((mem_boundary_N2_iff q.1).mp q.2)
    have hcoe : ((vCoord q : ℝ) : UnitAddCircle) = q.1.1.1 := AddCircle.coe_equivIco
    by_cases hlt : vCoord q < 1 / 2
    · have hinv : (hBdryInvFun q).1.1 = (((2 * vCoord q : ℝ) : UnitAddCircle), y0) :=
        hBdryInvFun_of_lt hlt
      have hf := fFun_bdry_y0 (p := (hBdryInvFun q).1) (by rw [hinv]; rfl)
      rw [hf]
      have hx : (AddCircle.equivIco (1 : ℝ) 0 (hBdryInvFun q).1.1.1 : ℝ) = 2 * vCoord q := by
        rw [congrArg Prod.fst hinv]
        exact AddCircle.equivIco_coe_of_mem ⟨by linarith, by linarith⟩
      rw [hx, show 2 * vCoord q / 2 = vCoord q by ring, hcoe]
      exact Prod.ext rfl hy1.symm
    · have hgt : 1 / 2 < vCoord q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hv.2.2)
      have hinv : (hBdryInvFun q).1.1 = (((2 * vCoord q - 1 : ℝ) : UnitAddCircle), y1) :=
        hBdryInvFun_of_not_lt hlt
      have hf := fFun_bdry_y1 (p := (hBdryInvFun q).1) (by rw [hinv]; rfl)
      rw [hf]
      have hx : (AddCircle.equivIco (1 : ℝ) 0 (hBdryInvFun q).1.1.1 : ℝ) = 2 * vCoord q - 1 := by
        rw [congrArg Prod.fst hinv]
        exact AddCircle.equivIco_coe_of_mem ⟨by linarith, by linarith⟩
      rw [hx, show (2 * vCoord q - 1 + 1) / 2 = vCoord q by ring, hcoe]
      exact Prod.ext rfl hy1.symm
  continuous_toFun := (continuous_fFun.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_hBdryInvFun

/-! ### Section 6: Ends invariant and non-homeomorphism N1 ≇ₜ N2 -/

def AtMostTwoEnds (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K →
    ∃ K' : Set X, IsCompact K' ∧ K ⊆ K' ∧
      ∃ C₁ C₂ : Set X, IsPreconnected C₁ ∧ IsPreconnected C₂ ∧ K'ᶜ = C₁ ∪ C₂

lemma atMostTwoEnds_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : AtMostTwoEnds X) : AtMostTwoEnds Y := by
  intro K hK
  obtain ⟨K', hK'c, hKK', C₁, C₂, hC₁, hC₂, hEq⟩ := hX (e.symm '' K) (hK.image e.symm.continuous)
  refine ⟨e '' K', hK'c.image e.continuous, ?_, e '' C₁, e '' C₂,
    hC₁.image e e.continuous.continuousOn, hC₂.image e e.continuous.continuousOn, ?_⟩
  · intro y hy
    exact ⟨e.symm y, hKK' ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  · rw [← image_union, ← hEq, e.image_compl]

lemma isPreconnected_of_isInducing_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f) {s : Set X} (hs : IsPreconnected (f '' s)) :
    IsPreconnected s := by
  intro u v hu hv hsub hsu hsv
  rw [hf.isOpen_iff] at hu hv
  rcases hu with ⟨u', hu'open, rfl⟩
  rcases hv with ⟨v', hv'open, rfl⟩
  have hsub' : f '' s ⊆ u' ∪ v' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx
  have hsu' : (f '' s ∩ u').Nonempty := by
    rcases hsu with ⟨x, hxs, hxu⟩
    exact ⟨f x, ⟨x, hxs, rfl⟩, hxu⟩
  have hsv' : (f '' s ∩ v').Nonempty := by
    rcases hsv with ⟨x, hxs, hxv⟩
    exact ⟨f x, ⟨x, hxs, rfl⟩, hxv⟩
  rcases hs u' v' hu'open hv'open hsub' hsu' hsv' with ⟨_, ⟨x, hxs, rfl⟩, hxu, hxv⟩
  exact ⟨x, hxs, hxu, hxv⟩

lemma isPreconnected_punctured_rect_bot {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected
      ((Ioo (-ε) ε ×ˢ Ioo 0 ε) ∪ (Ioo (-ε) 0 ×ˢ Ico 0 ε) ∪ (Ioo 0 ε ×ˢ Ico 0 ε)) := by
  have hmid : IsPreconnected (Ioo (-ε) ε ×ˢ Ioo 0 ε) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  have hleft : IsPreconnected (Ioo (-ε) 0 ×ˢ Ico 0 ε) :=
    isPreconnected_Ioo.prod isPreconnected_Ico
  have hright : IsPreconnected (Ioo 0 ε ×ˢ Ico 0 ε) :=
    isPreconnected_Ioo.prod isPreconnected_Ico
  have h1 : IsPreconnected ((Ioo (-ε) ε ×ˢ Ioo 0 ε) ∪ (Ioo (-ε) 0 ×ˢ Ico 0 ε)) :=
    hmid.union (-ε / 2, ε / 2) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ hleft
  exact h1.union (ε / 2, ε / 2)
    (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ hright

lemma isPreconnected_punctured_rect_top {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected
      ((Ioo (-ε) ε ×ˢ Ioo (1 - ε) 1) ∪ (Ioo (-ε) 0 ×ˢ Ioc (1 - ε) 1) ∪
        (Ioo 0 ε ×ˢ Ioc (1 - ε) 1)) := by
  have hmid : IsPreconnected (Ioo (-ε) ε ×ˢ Ioo (1 - ε) 1) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  have hleft : IsPreconnected (Ioo (-ε) 0 ×ˢ Ioc (1 - ε) 1) :=
    isPreconnected_Ioo.prod isPreconnected_Ioc
  have hright : IsPreconnected (Ioo 0 ε ×ˢ Ioc (1 - ε) 1) :=
    isPreconnected_Ioo.prod isPreconnected_Ioc
  have h1 : IsPreconnected ((Ioo (-ε) ε ×ˢ Ioo (1 - ε) 1) ∪ (Ioo (-ε) 0 ×ˢ Ioc (1 - ε) 1)) :=
    hmid.union (-ε / 2, 1 - ε / 2) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ hleft
  exact h1.union (ε / 2, 1 - ε / 2)
    (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ hright

lemma atMostTwoEnds_N1 : AtMostTwoEnds N1 := by
  intro K hK
  let K_cyl : Set Cyl := (Subtype.val : N1 → Cyl) '' K
  have hK_cyl_closed : IsClosed K_cyl := (hK.image continuous_subtype_val).isClosed
  have hnot0 : (pt0, y0) ∉ K_cyl := by
    rintro ⟨p, _, hp⟩; exact p.2.1 hp
  have hnot1 : (pt0, y1) ∉ K_cyl := by
    rintro ⟨p, _, hp⟩; exact p.2.2 hp
  let ψ : ℝ × ℝ → Cyl := fun p =>
    (((p.1 : ℝ) : UnitAddCircle), ⟨max (min p.2 1) 0, le_max_right _ _,
      max_le (min_le_right _ _) (by norm_num)⟩)
  have hψ_cont : Continuous ψ := by
    refine ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk ?_
    exact ((continuous_snd.min continuous_const).max continuous_const).subtype_mk _
  have hopen : IsOpen (ψ ⁻¹' K_cylᶜ) := hK_cyl_closed.isOpen_compl.preimage hψ_cont
  have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈ ψ ⁻¹' K_cylᶜ := by
    change ψ (0, 0) ∉ K_cyl
    have : ψ (0, 0) = (pt0, y0) := by ext <;> simp [ψ, pt0, y0]
    rwa [this]
  have hmem1 : ((0 : ℝ), (1 : ℝ)) ∈ ψ ⁻¹' K_cylᶜ := by
    change ψ (0, 1) ∉ K_cyl
    have : ψ (0, 1) = (pt0, y1) := by ext <;> simp [ψ, pt0, y1]
    rwa [this]
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε₀, hε₀, hball0⟩ := hopen (0, 0) hmem0
  obtain ⟨ε₁, hε₁, hball1⟩ := hopen (0, 1) hmem1
  let ε : ℝ := min (min ε₀ ε₁) (1 / 4)
  have hε_pos : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hε_le0 : ε ≤ ε₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le4 : ε ≤ 1 / 4 := min_le_right _ _
  let φ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1 / 2)
  have hsub_src : Ioo (-ε) ε ⊆ φ.source := by
    intro x hx
    simp only [φ, AddCircle.openPartialHomeomorphCoe_source, mem_Ioo]
    constructor <;> linarith [hx.1, hx.2, hε_le4]
  let Vc : Set UnitAddCircle := φ '' Ioo (-ε) ε
  have hVc_open : IsOpen Vc := φ.isOpen_image_of_subset_source isOpen_Ioo hsub_src
  let U₀ : Set Cyl := Vc ×ˢ { y : Set.Icc (0 : ℝ) 1 | y.1 < ε }
  let U₁ : Set Cyl := Vc ×ˢ { y : Set.Icc (0 : ℝ) 1 | 1 - ε < y.1 }
  have hU₀_open : IsOpen U₀ := hVc_open.prod (isOpen_Iio.preimage continuous_subtype_val)
  have hU₁_open : IsOpen U₁ := hVc_open.prod (isOpen_Ioi.preimage continuous_subtype_val)
  have hU₀_disj : Disjoint U₀ K_cyl := by
    rw [Set.disjoint_left]
    rintro ⟨z, y⟩ ⟨⟨x, hx, rfl⟩, hy⟩ hKmem
    have hdist : dist (x, y.1) ((0 : ℝ), (0 : ℝ)) < ε₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg y.2.1]
      exact max_lt (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (lt_of_lt_of_le hy hε_le0)
    have hψ_eq : ψ (x, y.1) = (φ x, y) := by
      ext
      · rfl
      · dsimp [ψ]; rw [min_eq_left y.2.2, max_eq_left y.2.1]
    have := hball0 hdist
    rw [mem_preimage, hψ_eq] at this
    exact this hKmem
  have hU₁_disj : Disjoint U₁ K_cyl := by
    rw [Set.disjoint_left]
    rintro ⟨z, y⟩ ⟨⟨x, hx, rfl⟩, hy⟩ hKmem
    change 1 - ε < y.1 at hy
    have hdist : dist (x, y.1) ((0 : ℝ), (1 : ℝ)) < ε₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonpos (sub_nonpos.mpr y.2.2)]
      exact max_lt (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by linarith [hy, hε_le1])
    have hψ_eq : ψ (x, y.1) = (φ x, y) := by
      ext
      · rfl
      · dsimp [ψ]; rw [min_eq_left y.2.2, max_eq_left y.2.1]
    have := hball1 hdist
    rw [mem_preimage, hψ_eq] at this
    exact this hKmem
  have h0_mem : (pt0, y0) ∈ U₀ := by
    refine ⟨⟨0, ⟨by linarith, hε_pos⟩, rfl⟩, ?_⟩
    exact hε_pos
  have h1_mem : (pt0, y1) ∈ U₁ := by
    refine ⟨⟨0, ⟨by linarith, hε_pos⟩, rfl⟩, ?_⟩
    dsimp [y1]; linarith
  let K'_cyl : Set Cyl := (U₀ ∪ U₁)ᶜ
  have hK'_cyl_sub : K'_cyl ⊆ (N1Open : Set Cyl) := by
    intro p hp
    refine ⟨fun h => hp (Or.inl (h ▸ h0_mem)), fun h => hp (Or.inr (h ▸ h1_mem))⟩
  let K' : Set N1 := (Subtype.val : N1 → Cyl) ⁻¹' K'_cyl
  have hK'_img : (Subtype.val : N1 → Cyl) '' K' = K'_cyl := by
    ext p
    simp only [K', mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨q, _, hq, rfl⟩; exact hq
    · intro hp; exact ⟨p, hK'_cyl_sub hp, hp, rfl⟩
  have hK'_compact : IsCompact K' := by
    refine (Topology.IsInducing.isCompact_iff (f := (Subtype.val : N1 → Cyl))
      Topology.IsInducing.subtypeVal).mpr ?_
    rw [hK'_img]
    exact (hU₀_open.union hU₁_open).isClosed_compl.isCompact
  have hKK' : K ⊆ K' := by
    intro p hp hU
    rcases hU with h0 | h1
    · exact Set.disjoint_left.mp hU₀_disj h0 ⟨p, hp, rfl⟩
    · exact Set.disjoint_left.mp hU₁_disj h1 ⟨p, hp, rfl⟩
  let C₁ : Set N1 := (Subtype.val : N1 → Cyl) ⁻¹' U₀
  let C₂ : Set N1 := (Subtype.val : N1 → Cyl) ⁻¹' U₁
  have hEq : K'ᶜ = C₁ ∪ C₂ := by
    ext p
    simp only [K', K'_cyl, C₁, C₂, mem_compl_iff, mem_preimage, mem_union, not_not]
  have hC₁_img : (Subtype.val : N1 → Cyl) '' C₁ =
      ψ '' ((Ioo (-ε) ε ×ˢ Ioo 0 ε) ∪ (Ioo (-ε) 0 ×ˢ Ico 0 ε) ∪ (Ioo 0 ε ×ˢ Ico 0 ε)) := by
    ext ⟨z, y⟩
    constructor
    · rintro ⟨p, hpU0, hp_eq⟩
      have hp0 := p.2.1
      rw [hp_eq] at hp0
      change p.1 ∈ U₀ at hpU0
      rw [hp_eq] at hpU0
      rcases hpU0 with ⟨⟨x, hx, hxz⟩, hy⟩
      change y.1 < ε at hy
      have hne00 : ¬(x = 0 ∧ y.1 = 0) := by
        rintro ⟨rfl, hy0⟩
        apply hp0
        exact Prod.ext hxz.symm (Subtype.ext hy0)
      have hmemB : (x, y.1) ∈ (Ioo (-ε) ε ×ˢ Ioo 0 ε) ∪ (Ioo (-ε) 0 ×ˢ Ico 0 ε) ∪
          (Ioo 0 ε ×ˢ Ico 0 ε) := by
        by_cases hy0 : y.1 = 0
        · have hxne : x ≠ 0 := fun hx0 => hne00 ⟨hx0, hy0⟩
          rcases lt_or_gt_of_ne hxne with hxlt | hxgt
          · exact Or.inl (Or.inr ⟨⟨hx.1, hxlt⟩, ⟨y.2.1, hy⟩⟩)
          · exact Or.inr ⟨⟨hxgt, hx.2⟩, ⟨y.2.1, hy⟩⟩
        · exact Or.inl (Or.inl ⟨hx, ⟨lt_of_le_of_ne y.2.1 (Ne.symm hy0), hy⟩⟩)
      refine ⟨(x, y.1), hmemB, ?_⟩
      refine Prod.ext hxz (Subtype.ext ?_)
      dsimp [ψ]; rw [min_eq_left y.2.2, max_eq_left y.2.1]
    · rintro ⟨⟨x, t⟩, hmemB, hψeq⟩
      have hx : x ∈ Ioo (-ε) ε := by
        rcases hmemB with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
        · exact h
        · exact ⟨h.1, lt_trans h.2 hε_pos⟩
        · exact ⟨lt_trans (neg_lt_zero.mpr hε_pos) h.1, h.2⟩
      have ht : t ∈ Ico 0 ε := by
        rcases hmemB with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
        · exact ⟨h.1.le, h.2⟩
        · exact h
        · exact h
      have hnot00 : ¬(x = 0 ∧ t = 0) := by
        rintro ⟨rfl, rfl⟩
        rcases hmemB with (⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩
        · exact lt_irrefl _ h.1
        · exact lt_irrefl _ h.2
        · exact lt_irrefl _ h.1
      have hzy_in_N1 : (z, y) ∈ (N1Open : Set Cyl) := by
        rw [← hψeq]
        have htl1 : t ≤ 1 := by linarith [ht.2, hε_le4]
        have hψy : (ψ (x, t)).2.1 = t := by dsimp [ψ]; rw [min_eq_left htl1, max_eq_left ht.1]
        refine ⟨?_, ?_⟩
        · intro heq
          have ht0 : t = 0 := by rw [← hψy]; exact congrArg (fun p : Cyl => p.2.1) heq
          have hx0 : x = 0 := by
            have hcoe_eq : φ x = φ 0 := congrArg Prod.fst heq
            exact φ.injOn (hsub_src hx) (hsub_src ⟨by linarith, hε_pos⟩) hcoe_eq
          exact hnot00 ⟨hx0, ht0⟩
        · intro heq
          have ht1 : t = 1 := by rw [← hψy]; exact congrArg (fun p : Cyl => p.2.1) heq
          linarith [ht.2, hε_le4]
      refine ⟨⟨(z, y), hzy_in_N1⟩, ?_, rfl⟩
      change (z, y) ∈ U₀
      rw [← hψeq]
      have htl1 : t ≤ 1 := by linarith [ht.2, hε_le4]
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      change max (min t 1) 0 < ε
      rw [min_eq_left htl1, max_eq_left ht.1]
      exact ht.2
  have hC₂_img : (Subtype.val : N1 → Cyl) '' C₂ =
      ψ '' ((Ioo (-ε) ε ×ˢ Ioo (1 - ε) 1) ∪ (Ioo (-ε) 0 ×ˢ Ioc (1 - ε) 1) ∪
        (Ioo 0 ε ×ˢ Ioc (1 - ε) 1)) := by
    ext ⟨z, y⟩
    constructor
    · rintro ⟨p, hpU1, hp_eq⟩
      have hp1 := p.2.2
      rw [hp_eq] at hp1
      change p.1 ∈ U₁ at hpU1
      rw [hp_eq] at hpU1
      rcases hpU1 with ⟨⟨x, hx, hxz⟩, hy⟩
      change 1 - ε < y.1 at hy
      have hne01 : ¬(x = 0 ∧ y.1 = 1) := by
        rintro ⟨rfl, hy1⟩
        apply hp1
        exact Prod.ext hxz.symm (Subtype.ext hy1)
      have hmemB : (x, y.1) ∈ (Ioo (-ε) ε ×ˢ Ioo (1 - ε) 1) ∪ (Ioo (-ε) 0 ×ˢ Ioc (1 - ε) 1) ∪
          (Ioo 0 ε ×ˢ Ioc (1 - ε) 1) := by
        by_cases hy1 : y.1 = 1
        · have hxne : x ≠ 0 := fun hx0 => hne01 ⟨hx0, hy1⟩
          rcases lt_or_gt_of_ne hxne with hxlt | hxgt
          · exact Or.inl (Or.inr ⟨⟨hx.1, hxlt⟩, ⟨hy, y.2.2⟩⟩)
          · exact Or.inr ⟨⟨hxgt, hx.2⟩, ⟨hy, y.2.2⟩⟩
        · exact Or.inl (Or.inl ⟨hx, ⟨hy, lt_of_le_of_ne y.2.2 hy1⟩⟩)
      refine ⟨(x, y.1), hmemB, ?_⟩
      refine Prod.ext hxz (Subtype.ext ?_)
      dsimp [ψ]; rw [min_eq_left y.2.2, max_eq_left y.2.1]
    · rintro ⟨⟨x, t⟩, hmemB, hψeq⟩
      have hx : x ∈ Ioo (-ε) ε := by
        rcases hmemB with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
        · exact h
        · exact ⟨h.1, lt_trans h.2 hε_pos⟩
        · exact ⟨lt_trans (neg_lt_zero.mpr hε_pos) h.1, h.2⟩
      have ht : t ∈ Ioc (1 - ε) 1 := by
        rcases hmemB with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
        · exact ⟨h.1, h.2.le⟩
        · exact h
        · exact h
      have hnot01 : ¬(x = 0 ∧ t = 1) := by
        rintro ⟨rfl, rfl⟩
        rcases hmemB with (⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩
        · exact lt_irrefl _ h.2
        · exact lt_irrefl _ h.2
        · exact lt_irrefl _ h.1
      have hzy_in_N1 : (z, y) ∈ (N1Open : Set Cyl) := by
        rw [← hψeq]
        have ht0 : 0 ≤ t := by linarith [ht.1, hε_le4]
        have hψy : (ψ (x, t)).2.1 = t := by dsimp [ψ]; rw [min_eq_left ht.2, max_eq_left ht0]
        refine ⟨?_, ?_⟩
        · intro heq
          have ht0' : t = 0 := by rw [← hψy]; exact congrArg (fun p : Cyl => p.2.1) heq
          linarith [ht.1, hε_le4]
        · intro heq
          have ht1 : t = 1 := by rw [← hψy]; exact congrArg (fun p : Cyl => p.2.1) heq
          have hx0 : x = 0 := by
            have hcoe_eq : φ x = φ 0 := congrArg Prod.fst heq
            exact φ.injOn (hsub_src hx) (hsub_src ⟨by linarith, hε_pos⟩) hcoe_eq
          exact hnot01 ⟨hx0, ht1⟩
      refine ⟨⟨(z, y), hzy_in_N1⟩, ?_, rfl⟩
      change (z, y) ∈ U₁
      rw [← hψeq]
      have ht0 : 0 ≤ t := by linarith [ht.1, hε_le4]
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      change 1 - ε < max (min t 1) 0
      rw [min_eq_left ht.2, max_eq_left ht0]
      exact ht.1
  have hC₁ : IsPreconnected C₁ :=
    isPreconnected_of_isInducing_image (f := (Subtype.val : N1 → Cyl)) Topology.IsInducing.subtypeVal
      (hC₁_img ▸ (isPreconnected_punctured_rect_bot hε_pos).image ψ hψ_cont.continuousOn)
  have hC₂ : IsPreconnected C₂ :=
    isPreconnected_of_isInducing_image (f := (Subtype.val : N1 → Cyl)) Topology.IsInducing.subtypeVal
      (hC₂_img ▸ (isPreconnected_punctured_rect_top hε_pos).image ψ hψ_cont.continuousOn)
  exact ⟨K', hK'_compact, hKK', C₁, C₂, hC₁, hC₂, hEq⟩

lemma preconnected_subset_three_disjoint_open {X : Type*} [TopologicalSpace X]
    {C W₁ W₂ W₃ : Set X} (hC : IsPreconnected C)
    (h1 : IsOpen W₁) (h2 : IsOpen W₂) (h3 : IsOpen W₃)
    (h12 : Disjoint W₁ W₂) (h13 : Disjoint W₁ W₃) (h23 : Disjoint W₂ W₃)
    (hsub : C ⊆ W₁ ∪ W₂ ∪ W₃) :
    C ⊆ W₁ ∨ C ⊆ W₂ ∨ C ⊆ W₃ := by
  by_cases hC1 : (C ∩ W₁).Nonempty
  · left
    intro x hx
    by_contra hx1
    have hx23 : x ∈ W₂ ∪ W₃ := by
      rcases hsub hx with (h | h) | h
      · exact (hx1 h).elim
      · exact Or.inl h
      · exact Or.inr h
    have hdisj : Disjoint W₁ (W₂ ∪ W₃) := disjoint_union_right.mpr ⟨h12, h13⟩
    have hsub' : C ⊆ W₁ ∪ (W₂ ∪ W₃) := by simpa [union_assoc] using hsub
    rcases hC W₁ (W₂ ∪ W₃) h1 (h2.union h3) hsub' hC1 ⟨x, hx, hx23⟩ with ⟨y, _, hy1, hy23⟩
    exact Set.disjoint_left.mp hdisj hy1 hy23
  · rw [Set.not_nonempty_iff_eq_empty] at hC1
    have hsub23 : C ⊆ W₂ ∪ W₃ := by
      intro x hx
      rcases hsub hx with (h | h) | h
      · exfalso
        have : x ∈ C ∩ W₁ := ⟨hx, h⟩
        rw [hC1] at this; exact this
      · exact Or.inl h
      · exact Or.inr h
    by_cases hC2 : (C ∩ W₂).Nonempty
    · right; left
      intro x hx
      by_contra hx2
      have hx3 : x ∈ W₃ := (hsub23 hx).resolve_left hx2
      rcases hC W₂ W₃ h2 h3 hsub23 hC2 ⟨x, hx, hx3⟩ with ⟨y, _, hy2, hy3⟩
      exact Set.disjoint_left.mp h23 hy2 hy3
    · right; right
      rw [Set.not_nonempty_iff_eq_empty] at hC2
      intro x hx
      rcases hsub23 hx with h2' | h3'
      · exfalso
        have : x ∈ C ∩ W₂ := ⟨hx, h2'⟩
        rw [hC2] at this; exact this
      · exact h3'

lemma not_atMostTwoEnds_N2 : ¬ AtMostTwoEnds N2 := by
  intro hTwo
  let yHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let A0 : Set Cyl := Set.univ ×ˢ {yHalf}
  let Ihalf : Set (Set.Icc (0 : ℝ) 1) := { y : Set.Icc (0 : ℝ) 1 | 1 / 2 ≤ y.1 }
  let A1 : Set Cyl := {ptQuarter} ×ˢ Ihalf
  let A2 : Set Cyl := {ptThreeQuarter} ×ˢ Ihalf
  let K_cyl : Set Cyl := A0 ∪ A1 ∪ A2
  have hIhalf_compact : IsCompact Ihalf :=
    (isClosed_Ici.preimage continuous_subtype_val).isCompact
  have hK_cyl_compact : IsCompact K_cyl :=
    ((isCompact_univ.prod isCompact_singleton).union (isCompact_singleton.prod hIhalf_compact)).union
      (isCompact_singleton.prod hIhalf_compact)
  have hK_cyl_sub : K_cyl ⊆ (N2Open : Set Cyl) := by
    rintro ⟨z, y⟩ ((⟨_, rfl⟩ | ⟨rfl, hy⟩) | ⟨rfl, hy⟩)
    · refine ⟨by norm_num [yHalf], ?_, ?_⟩ <;> intro h <;>
        have := congrArg (fun p : Cyl => p.2.1) h <;> norm_num [yHalf, y1] at this
    · refine ⟨by linarith [mem_ofPred_eq.mp hy],
        fun h => ptQuarter_ne_pt0 (congrArg Prod.fst h),
        fun h => ptQuarter_ne_ptHalf (congrArg Prod.fst h)⟩
    · refine ⟨by linarith [mem_ofPred_eq.mp hy],
        fun h => ptThreeQuarter_ne_pt0 (congrArg Prod.fst h),
        fun h => ptThreeQuarter_ne_ptHalf (congrArg Prod.fst h)⟩
  let K : Set N2 := (Subtype.val : N2 → Cyl) ⁻¹' K_cyl
  have hK_img : (Subtype.val : N2 → Cyl) '' K = K_cyl := by
    ext p
    simp only [K, mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨q, _, hq, rfl⟩; exact hq
    · intro hp; exact ⟨p, hK_cyl_sub hp, hp, rfl⟩
  have hK_compact : IsCompact K := by
    refine (Topology.IsInducing.isCompact_iff (f := (Subtype.val : N2 → Cyl))
      Topology.IsInducing.subtypeVal).mpr ?_
    rw [hK_img]
    exact hK_cyl_compact
  obtain ⟨K', hK'c, hKK', C₁, C₂, hC₁, hC₂, hEq⟩ := hTwo K hK_compact
  let φ2 := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1 / 4)
  let φ3 := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (1 / 4)
  let V2 : Set UnitAddCircle := φ2 '' Ioo (-1 / 4) (1 / 4)
  let V3 : Set UnitAddCircle := φ3 '' Ioo (1 / 4) (3 / 4)
  have hV2_open : IsOpen V2 := by
    refine φ2.isOpen_image_of_subset_source isOpen_Ioo ?_
    intro x hx; simp only [φ2, AddCircle.openPartialHomeomorphCoe_source, mem_Ioo]
    constructor <;> linarith [hx.1, hx.2]
  have hV3_open : IsOpen V3 := by
    refine φ3.isOpen_image_of_subset_source isOpen_Ioo ?_
    intro x hx; simp only [φ3, AddCircle.openPartialHomeomorphCoe_source, mem_Ioo]
    constructor <;> linarith [hx.1, hx.2]
  have hV23_disj : Disjoint V2 V3 := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    have hx_mem : x ∈ Ico (-1 / 4 : ℝ) (-1 / 4 + 1) := ⟨hx.1.le, by linarith [hx.2]⟩
    have hx'_mem : x' ∈ Ico (-1 / 4 : ℝ) (-1 / 4 + 1) := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have heq : x' = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx'_mem hx_mem).mp hxx'
    linarith [hx.2, hx'.1]
  let W₁ : Set N2 := { q : N2 | q.1.2.1 < 1 / 2 }
  let W₂ : Set N2 := { q : N2 | 1 / 2 < q.1.2.1 ∧ q.1.1 ∈ V2 }
  let W₃ : Set N2 := { q : N2 | 1 / 2 < q.1.2.1 ∧ q.1.1 ∈ V3 }
  have hW₁_open : IsOpen W₁ :=
    isOpen_Iio.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hW₂_open : IsOpen W₂ :=
    (isOpen_Ioi.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).inter
      (hV2_open.preimage (continuous_fst.comp continuous_subtype_val))
  have hW₃_open : IsOpen W₃ :=
    (isOpen_Ioi.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).inter
      (hV3_open.preimage (continuous_fst.comp continuous_subtype_val))
  have hW12 : Disjoint W₁ W₂ := Set.disjoint_left.mpr (fun _ h1 h2 => by
    change _ < (1 : ℝ) / 2 at h1
    change (1 : ℝ) / 2 < _ ∧ _ at h2
    linarith [h1, h2.1])
  have hW13 : Disjoint W₁ W₃ := Set.disjoint_left.mpr (fun _ h1 h3 => by
    change _ < (1 : ℝ) / 2 at h1
    change (1 : ℝ) / 2 < _ ∧ _ at h3
    linarith [h1, h3.1])
  have hW23 : Disjoint W₂ W₃ := Set.disjoint_left.mpr (fun _ h2 h3 =>
    Set.disjoint_left.mp hV23_disj h2.2 h3.2)
  have hK'c_sub : K'ᶜ ⊆ W₁ ∪ W₂ ∪ W₃ := by
    intro q hq
    have hqK : q ∉ K := fun h => hq (hKK' h)
    by_cases hlt : q.1.2.1 < 1 / 2
    · exact Or.inl (Or.inl hlt)
    · have hge : 1 / 2 ≤ q.1.2.1 := not_lt.mp hlt
      have hne_half : q.1.2.1 ≠ 1 / 2 := by
        intro heq
        apply hqK
        exact Or.inl (Or.inl ⟨trivial, Subtype.ext heq⟩)
      have hgt : 1 / 2 < q.1.2.1 := lt_of_le_of_ne hge (Ne.symm hne_half)
      have hne_q1 : q.1.1 ≠ ptQuarter := by
        intro heq
        apply hqK
        exact Or.inl (Or.inr ⟨heq, hge⟩)
      have hne_q3 : q.1.1 ≠ ptThreeQuarter := by
        intro heq
        apply hqK
        exact Or.inr ⟨heq, hge⟩
      let u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 q.1.1 : ℝ)
      have hu_ico : u ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 q.1.1).2
      rw [zero_add] at hu_ico
      have hcoe : ((u : ℝ) : UnitAddCircle) = q.1.1 := AddCircle.coe_equivIco
      have hu_ne14 : u ≠ 1 / 4 := fun h => hne_q1 (by rw [← hcoe, h]; rfl)
      have hu_ne34 : u ≠ 3 / 4 := fun h => hne_q3 (by rw [← hcoe, h]; rfl)
      by_cases h1 : u < 1 / 4
      · exact Or.inl (Or.inr ⟨hgt, ⟨u, ⟨by linarith [hu_ico.1], h1⟩, hcoe⟩⟩)
      · by_cases h2 : u < 3 / 4
        · have h1' : 1 / 4 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hu_ne14)
          exact Or.inr ⟨hgt, ⟨u, ⟨h1', h2⟩, hcoe⟩⟩
        · have h2' : 3 / 4 < u := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hu_ne34)
          refine Or.inl (Or.inr ⟨hgt, ⟨u - 1, ⟨by linarith, by linarith [hu_ico.2]⟩, ?_⟩⟩)
          change ((u - 1 : ℝ) : UnitAddCircle) = q.1.1
          rw [← hcoe]
          have hper := AddCircle.coe_add_period (1 : ℝ) (u - 1)
          rw [sub_add_cancel] at hper
          exact hper.symm
  have hW1_nonempty : (W₁ ∩ K'ᶜ).Nonempty := by
    let yProj : N2 → ℝ := fun q => q.1.2.1
    have hyProj_cont : Continuous yProj :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hK'_nonempty : K'.Nonempty := by
      refine ⟨⟨(pt0, yHalf), hK_cyl_sub (Or.inl (Or.inl ⟨trivial, rfl⟩))⟩,
        hKK' (Or.inl (Or.inl ⟨trivial, rfl⟩))⟩
    obtain ⟨qmin, hqminK', hmin⟩ := hK'c.exists_isMinOn hK'_nonempty hyProj_cont.continuousOn
    have hymin_pos : 0 < qmin.1.2.1 := qmin.2.1
    let ylow : ℝ := min (qmin.1.2.1 / 2) (1 / 4)
    have hylow_pos : 0 < ylow := lt_min (by linarith) (by norm_num)
    have hylow_lt1 : ylow < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hylow_lt_half : ylow < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hylow_lt_min : ylow < qmin.1.2.1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let q1 : N2 := ⟨(pt0, ⟨ylow, hylow_pos.le, hylow_lt1.le⟩),
      ⟨hylow_pos,
        fun h => by have := congrArg (fun p : Cyl => p.2.1) h; dsimp [y1] at this; linarith,
        fun h => by have := congrArg (fun p : Cyl => p.2.1) h; dsimp [y1] at this; linarith⟩⟩
    refine ⟨q1, hylow_lt_half, ?_⟩
    intro hq1K'
    have := hmin hq1K'
    dsimp [yProj, q1] at this
    linarith
  have hnear_y1 : ∀ (c : UnitAddCircle), (c, y1) ∉ (Subtype.val : N2 → Cyl) '' K' →
      ∃ q : N2, q.1.1 = c ∧ 1 / 2 < q.1.2.1 ∧ q ∉ K' := by
    intro c hcnot
    have hK'_cyl_closed : IsClosed ((Subtype.val : N2 → Cyl) '' K') :=
      (hK'c.image continuous_subtype_val).isClosed
    let γ : ℝ → Cyl := fun t => (c, ⟨max (min t 1) 0, le_max_right _ _,
      max_le (min_le_right _ _) (by norm_num)⟩)
    have hγ_cont : Continuous γ :=
      continuous_const.prodMk (((continuous_id.min continuous_const).max continuous_const).subtype_mk _)
    have hopen : IsOpen (γ ⁻¹' ((Subtype.val : N2 → Cyl) '' K')ᶜ) :=
      hK'_cyl_closed.isOpen_compl.preimage hγ_cont
    have hmem1 : (1 : ℝ) ∈ γ ⁻¹' ((Subtype.val : N2 → Cyl) '' K')ᶜ := by
      change γ 1 ∉ _
      have : γ 1 = (c, y1) := by ext <;> simp [γ, y1]
      rwa [this]
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨δ, hδ, hball⟩ := hopen 1 hmem1
    let y : ℝ := 1 - min (δ / 2) (1 / 4)
    have hy_gt : 1 / 2 < y := by dsimp [y]; linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
    have hy_lt : y < 1 := by
      dsimp [y]
      have : 0 < min (δ / 2) (1 / 4 : ℝ) := lt_min (by linarith) (by norm_num)
      linarith
    have hdist : dist y 1 < δ := by
      rw [Real.dist_eq]
      dsimp [y]
      have hpos : 0 < min (δ / 2) (1 / 4 : ℝ) := lt_min (by linarith) (by norm_num)
      have hle : min (δ / 2) (1 / 4 : ℝ) ≤ δ / 2 := min_le_left _ _
      rw [show 1 - min (δ / 2) (1 / 4 : ℝ) - 1 = -min (δ / 2) (1 / 4 : ℝ) by ring, abs_neg,
        abs_of_pos hpos]
      linarith
    have hnot_img : γ y ∉ (Subtype.val : N2 → Cyl) '' K' := hball hdist
    have hγy : γ y = (c, ⟨y, by linarith, by linarith⟩) := by
      refine Prod.ext rfl (Subtype.ext ?_)
      dsimp [γ]; rw [min_eq_left hy_lt.le, max_eq_left (by linarith)]
    let q : N2 := ⟨(c, ⟨y, by linarith, by linarith⟩),
      ⟨by linarith,
        fun h => by have := congrArg (fun p : Cyl => p.2.1) h; dsimp [y1] at this; linarith,
        fun h => by have := congrArg (fun p : Cyl => p.2.1) h; dsimp [y1] at this; linarith⟩⟩
    refine ⟨q, rfl, hy_gt, ?_⟩
    intro hqK'
    exact hnot_img (hγy ▸ ⟨q, hqK', rfl⟩)
  have hW2_nonempty : (W₂ ∩ K'ᶜ).Nonempty := by
    have hnot : (pt0, y1) ∉ (Subtype.val : N2 → Cyl) '' K' := by
      rintro ⟨q, _, hq⟩; exact q.2.2.1 hq
    obtain ⟨q2, hq2_fst, hq2_gt, hq2not⟩ := hnear_y1 pt0 hnot
    refine ⟨q2, ⟨hq2_gt, ?_⟩, hq2not⟩
    rw [hq2_fst]
    exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hW3_nonempty : (W₃ ∩ K'ᶜ).Nonempty := by
    have hnot : (ptHalf, y1) ∉ (Subtype.val : N2 → Cyl) '' K' := by
      rintro ⟨q, _, hq⟩; exact q.2.2.2 hq
    obtain ⟨q3, hq3_fst, hq3_gt, hq3not⟩ := hnear_y1 ptHalf hnot
    refine ⟨q3, ⟨hq3_gt, ?_⟩, hq3not⟩
    rw [hq3_fst]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hC₁_sub : C₁ ⊆ W₁ ∪ W₂ ∪ W₃ := subset_trans (by rw [hEq]; exact subset_union_left) hK'c_sub
  have hC₂_sub : C₂ ⊆ W₁ ∪ W₂ ∪ W₃ := subset_trans (by rw [hEq]; exact subset_union_right) hK'c_sub
  have h1_cases := preconnected_subset_three_disjoint_open hC₁ hW₁_open hW₂_open hW₃_open
    hW12 hW13 hW23 hC₁_sub
  have h2_cases := preconnected_subset_three_disjoint_open hC₂ hW₁_open hW₂_open hW₃_open
    hW12 hW13 hW23 hC₂_sub
  rcases hW1_nonempty with ⟨p1, hp1W1, hp1K⟩
  rcases hW2_nonempty with ⟨p2, hp2W2, hp2K⟩
  rcases hW3_nonempty with ⟨p3, hp3W3, hp3K⟩
  rw [hEq] at hp1K hp2K hp3K
  rcases h1_cases with h11 | h12 | h13 <;> rcases h2_cases with h21 | h22 | h23
  · rcases hp2K with h | h
    · exact Set.disjoint_left.mp hW12 (h11 h) hp2W2
    · exact Set.disjoint_left.mp hW12 (h21 h) hp2W2
  · rcases hp3K with h | h
    · exact Set.disjoint_left.mp hW13 (h11 h) hp3W3
    · exact Set.disjoint_left.mp hW23 (h22 h) hp3W3
  · rcases hp2K with h | h
    · exact Set.disjoint_left.mp hW12 (h11 h) hp2W2
    · exact Set.disjoint_left.mp hW23 hp2W2 (h23 h)
  · rcases hp3K with h | h
    · exact Set.disjoint_left.mp hW23 (h12 h) hp3W3
    · exact Set.disjoint_left.mp hW13 (h21 h) hp3W3
  · rcases hp1K with h | h
    · exact Set.disjoint_left.mp hW12 hp1W1 (h12 h)
    · exact Set.disjoint_left.mp hW12 hp1W1 (h22 h)
  · rcases hp1K with h | h
    · exact Set.disjoint_left.mp hW12 hp1W1 (h12 h)
    · exact Set.disjoint_left.mp hW13 hp1W1 (h23 h)
  · rcases hp2K with h | h
    · exact Set.disjoint_left.mp hW23 hp2W2 (h13 h)
    · exact Set.disjoint_left.mp hW12 (h21 h) hp2W2
  · rcases hp1K with h | h
    · exact Set.disjoint_left.mp hW13 hp1W1 (h13 h)
    · exact Set.disjoint_left.mp hW12 hp1W1 (h22 h)
  · rcases hp1K with h | h
    · exact Set.disjoint_left.mp hW13 hp1W1 (h13 h)
    · exact Set.disjoint_left.mp hW13 hp1W1 (h23 h)

lemma isEmpty_homeomorph_N1_N2 : IsEmpty (N1 ≃ₜ N2) :=
  ⟨fun e => not_atMostTwoEnds_N2 (atMostTwoEnds_of_homeomorph e atMostTwoEnds_N1)⟩

/-! ### Section 7: Lifting to arbitrary universes via ULift -/

instance instSecondCountableULift {M : Type} [TopologicalSpace M] [SecondCountableTopology M] :
    SecondCountableTopology (ULift.{u} M) :=
  Homeomorph.ulift.isInducing.secondCountableTopology

instance instChartedSpaceULift {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] :
    ChartedSpace (EuclideanHalfSpace 2) (ULift.{u} M) where
  atlas := (fun e : OpenPartialHomeomorph M (EuclideanHalfSpace 2) =>
    (Homeomorph.ulift (X := M)).toOpenPartialHomeomorph.trans e) ''
      atlas (EuclideanHalfSpace 2) M
  chartAt x :=
    (Homeomorph.ulift (X := M)).toOpenPartialHomeomorph.trans
      (chartAt (EuclideanHalfSpace 2) x.down)
  mem_chart_source x := ⟨trivial, mem_chart_source (EuclideanHalfSpace 2) x.down⟩
  chart_mem_atlas x := ⟨chartAt (EuclideanHalfSpace 2) x.down, chart_mem_atlas _ _, rfl⟩

lemma mem_boundary_ulift_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] (x : ULift.{u} M) :
    x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary (ULift.{u} M) ↔
      x.down ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M :=
  Iff.rfl

def uliftBoundaryHomeomorph {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] :
    (modelWithCornersEuclideanHalfSpace 2).boundary (ULift.{u} M) ≃ₜ
      (modelWithCornersEuclideanHalfSpace 2).boundary M where
  toFun x := ⟨x.1.down, (mem_boundary_ulift_iff x.1).mp x.2⟩
  invFun y := ⟨ULift.up y.1, (mem_boundary_ulift_iff (ULift.up y.1)).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((Homeomorph.ulift (X := M)).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((Homeomorph.ulift (X := M)).symm.continuous.comp continuous_subtype_val).subtype_mk _

end

end MO261518Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261518.main) := by
  intro hmain
  let fULift :
      ContinuousMap.HomotopyEquiv (ULift MO261518Disproof.N1) (ULift MO261518Disproof.N2) :=
    Homeomorph.ulift.toHomotopyEquiv.trans
      (MO261518Disproof.fHomotopyEquiv.trans Homeomorph.ulift.symm.toHomotopyEquiv)
  let hBdryULift :
      (modelWithCornersEuclideanHalfSpace 2).boundary (ULift MO261518Disproof.N1) ≃ₜ
        (modelWithCornersEuclideanHalfSpace 2).boundary (ULift MO261518Disproof.N2) :=
    MO261518Disproof.uliftBoundaryHomeomorph.trans
      (MO261518Disproof.hBdry.trans MO261518Disproof.uliftBoundaryHomeomorph.symm)
  have hagree :
      ∀ x : (modelWithCornersEuclideanHalfSpace 2).boundary (ULift MO261518Disproof.N1),
        (hBdryULift x : ULift MO261518Disproof.N2) = fULift (x : ULift MO261518Disproof.N1) := by
    intro x
    rfl
  obtain ⟨e⟩ := hmain 2 (ULift MO261518Disproof.N1) (ULift MO261518Disproof.N2) fULift
    ⟨hBdryULift, hagree⟩
  exact MO261518Disproof.isEmpty_homeomorph_N1_N2.false
    (Homeomorph.ulift.symm.trans (e.trans Homeomorph.ulift))
