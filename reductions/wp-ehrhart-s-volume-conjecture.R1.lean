import OMAStatements.S_wp_ehrhart_s_volume_conjecture

/-!
Reduction R1 for Ehrhart's volume conjecture (`wp-ehrhart-s-volume-conjecture`).

In `main`, we prove:
* dimension `n = 0` directly (Lebesgue measure on `ℝ^0` is `Measure.dirac 0`);
* dimension `n = 1` directly (any compact convex set `K` whose only interior lattice point is `0`
  satisfies `K ⊆ [-1, 1]`, hence `volume K ≤ 2`);
* integer translation invariance reducing an arbitrary center lattice point `c ∈ ℤⁿ` to `c = 0`.

This decomposes `wp-ehrhart-s-volume-conjecture` into three strictly simpler subgoals:
* `H1`: dimension `n = 2` centered at `0` (`volume K ≤ 9 / 2`, known theorem of Ehrhart 1955);
* `H2`: convex polytopes `convexHull ℝ S` in dimensions `n ≥ 3` centered at `0`;
* `H3`: interior/centered convex polytope approximation for compact convex bodies in `n ≥ 3`.
-/

namespace OMA.R_wp_ehrhart_s_volume_conjecture_R1

open OMA.S_wp_ehrhart_s_volume_conjecture MeasureTheory

def H1 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    interior K ∩ integerLattice 2 = {0} →
    centerOfMass K = 0 →
    volume K ≤ ENNReal.ofReal ((9 : ℝ) / 2)

def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    3 ≤ n →
    (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).Nonempty →
    interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) ∩ integerLattice n = {0} →
    centerOfMass (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) = 0 →
    volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ n / (n.factorial : ℝ))

def H3 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ),
    3 ≤ n → 0 < ε →
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    interior K ∩ integerLattice n = {0} →
    centerOfMass K = 0 →
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).Nonempty ∧
      interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) ∩ integerLattice n = {0} ∧
      centerOfMass (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) = 0 ∧
      volume K ≤ volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) + ENNReal.ofReal ε

lemma ehrhart_mem_lattice_add {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ integerLattice n) : (-c + x) ∈ integerLattice n ↔ x ∈ integerLattice n := by
  constructor
  · intro hx i
    rcases hc i with ⟨zc, hzc⟩
    rcases hx i with ⟨zx, hzx⟩
    refine ⟨zx + zc, ?_⟩
    simp only [PiLp.add_apply, PiLp.neg_apply] at hzx
    push_cast
    linarith
  · intro hx i
    rcases hc i with ⟨zc, hzc⟩
    rcases hx i with ⟨zx, hzx⟩
    refine ⟨zx - zc, ?_⟩
    simp only [PiLp.add_apply, PiLp.neg_apply]
    push_cast
    linarith

lemma ehrhart_translate_props {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hne : (interior K).Nonempty)
    (hlatt : interior K ∩ integerLattice n = {c}) (hcom : centerOfMass K = c) :
    let K' : Set (EuclideanSpace ℝ (Fin n)) := (fun x => -c + x) '' K
    Convex ℝ K' ∧ IsCompact K' ∧ (interior K').Nonempty ∧
      interior K' ∩ integerLattice n = {0} ∧ centerOfMass K' = 0 ∧ volume K' = volume K := by
  intro K'
  have hc_mem : c ∈ interior K ∩ integerLattice n := by
    rw [hlatt]
    rfl
  have hc_int : c ∈ interior K := hc_mem.1
  have hc_lat : c ∈ integerLattice n := hc_mem.2
  have hconv' : Convex ℝ K' := hconv.translate (-c)
  have hcomp' : IsCompact K' := hcomp.image (continuous_const.add continuous_id)
  have hinter_eq : interior K' = (fun x => -c + x) '' interior K := by
    simpa [K', Homeomorph.addLeft] using ((Homeomorph.addLeft (-c)).image_interior K).symm
  have hne' : (interior K').Nonempty := by
    rw [hinter_eq]
    exact hne.image _
  have hlatt' : interior K' ∩ integerLattice n = {0} := by
    ext y
    constructor
    · rintro ⟨hy_int, hy_lat⟩
      rw [hinter_eq] at hy_int
      rcases hy_int with ⟨x, hx_int, rfl⟩
      have hx_lat : x ∈ integerLattice n := (ehrhart_mem_lattice_add hc_lat).mp hy_lat
      have hxc : x = c := by
        have : x ∈ ({c} : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [← hlatt]
          exact ⟨hx_int, hx_lat⟩
        exact this
      subst hxc
      simp
    · intro hy0
      rw [Set.mem_singleton_iff] at hy0
      subst hy0
      refine ⟨?_, ?_⟩
      · rw [hinter_eq]
        exact ⟨c, hc_int, by simp⟩
      · intro i
        exact ⟨0, by simp⟩
  have hK'_eq : K' = (fun x => c + x) ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [add_assoc] using hx
    · intro hy
      refine ⟨c + y, hy, ?_⟩
      simp [add_assoc]
  have hvol' : volume K' = volume K := by
    rw [hK'_eq]
    exact (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) c).measure_preimage
      hcomp.isClosed.measurableSet.nullMeasurableSet
  have hvol_pos : 0 < volume K :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hne) (measure_mono interior_subset)
  have hvol_real_ne : (volume K).toReal ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos (ne_of_gt hvol_pos) hcomp.measure_lt_top.ne)
  have hcom' : centerOfMass K' = 0 := by
    have hmp : MeasurePreserving (fun x => -c + x)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) volume :=
      measurePreserving_add_left volume (-c)
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) => -c + x) :=
      (MeasurableEquiv.addLeft (-c)).measurableEmbedding
    have hint_eq : ∫ y in K', y = ∫ x in K, (-c + x) := by
      simpa [K'] using hmp.setIntegral_image_emb hemb (fun x => x) K
    have hint_split : ∫ x in K, (-c + x) = (volume K).toReal • (-c) + ∫ x in K, x := by
      have hc_intOn : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => -c) K volume :=
        continuousOn_const.integrableOn_compact hcomp
      have hid_intOn : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => x) K volume :=
        continuousOn_id.integrableOn_compact hcomp
      rw [integral_add hc_intOn hid_intOn, setIntegral_const (-c), Measure.real_def]
    rw [centerOfMass, hvol', hint_eq, hint_split, smul_add, inv_smul_smul₀ hvol_real_ne]
    change -c + centerOfMass K = 0
    rw [hcom, neg_add_cancel]
  exact ⟨hconv', hcomp', hne', hlatt', hcom', hvol'⟩

lemma ehrhart_dim_zero {K : Set (EuclideanSpace ℝ (Fin 0))} :
    volume K ≤ ENNReal.ofReal ((((0 : ℕ) : ℝ) + 1) ^ 0 / ((0 : ℕ).factorial : ℝ)) := by
  have hle : volume K ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) :=
    measure_mono (Set.subset_univ K)
  have huniv : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [volume_euclideanSpace_eq_dirac (Fin 0)]
    simp
  rw [huniv] at hle
  have hrhs : ((((0 : ℕ) : ℝ) + 1) ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1 := by norm_num
  rw [hrhs, ENNReal.ofReal_one]
  exact hle

lemma ehrhart_dim_one {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : Convex ℝ K) (hlatt : interior K ∩ integerLattice 1 = {0}) :
    volume K ≤ ENNReal.ofReal ((((1 : ℕ) : ℝ) + 1) ^ 1 / ((1 : ℕ).factorial : ℝ)) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior K := by
    have : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := rfl
    rw [← hlatt] at this
    exact this.1
  have hsub : K ⊆ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
    intro y hy
    constructor
    · by_contra hlt
      push Not at hlt
      have hy_pos : 0 < -y 0 := by linarith
      have hy_gt : 1 < -y 0 := by linarith
      let b : ℝ := (-y 0)⁻¹
      let a : ℝ := 1 - b
      have hb_pos : 0 < b := inv_pos.mpr hy_pos
      have hb_lt : b < 1 := inv_lt_one_of_one_lt₀ hy_gt
      have ha_pos : 0 < a := sub_pos.mpr hb_lt
      have hab : a + b = 1 := by ring
      have hmem_int : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y ∈ interior K :=
        hconv.combo_interior_self_mem_interior h0 hy ha_pos hb_pos.le hab
      have hmem_lat : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y ∈ integerLattice 1 := by
        intro i
        refine ⟨-1, ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, b]
        have hne : y 0 ≠ 0 := by linarith
        push_cast
        field_simp [hne]
      have hzero : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y = 0 := by
        have hmem : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y ∈
            ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
          rw [← hlatt]
          exact ⟨hmem_int, hmem_lat⟩
        exact hmem
      have h0eval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hzero
      simp only [smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, b] at h0eval
      have hne : y 0 ≠ 0 := by linarith
      have hmul : (-y 0)⁻¹ * y 0 = -1 := by
        field_simp [hne]
      rw [hmul] at h0eval
      norm_num at h0eval
    · by_contra hgt
      push Not at hgt
      have hy_pos : 0 < y 0 := by linarith
      let b : ℝ := (y 0)⁻¹
      let a : ℝ := 1 - b
      have hb_pos : 0 < b := inv_pos.mpr hy_pos
      have hb_lt : b < 1 := inv_lt_one_of_one_lt₀ hgt
      have ha_pos : 0 < a := sub_pos.mpr hb_lt
      have hab : a + b = 1 := by ring
      have hmem_int : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y ∈ interior K :=
        hconv.combo_interior_self_mem_interior h0 hy ha_pos hb_pos.le hab
      have hmem_lat : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y ∈ integerLattice 1 := by
        intro i
        refine ⟨1, ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, b]
        have hne : y 0 ≠ 0 := ne_of_gt hy_pos
        push_cast
        field_simp [hne]
      have hzero : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y = 0 := by
        have hmem : a • (0 : EuclideanSpace ℝ (Fin 1)) + b • y ∈
            ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
          rw [← hlatt]
          exact ⟨hmem_int, hmem_lat⟩
        exact hmem
      have h0eval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hzero
      simp only [smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, b] at h0eval
      have hne : y 0 ≠ 0 := ne_of_gt hy_pos
      have hmul : (y 0)⁻¹ * y 0 = 1 := by
        field_simp [hne]
      rw [hmul] at h0eval
      norm_num at h0eval
  have hvol_box : volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} =
      ENNReal.ofReal 2 := by
    have h1 : volume {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1 : ℝ) 1} = ENNReal.ofReal 2 := by
      have hpre :
          (MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Set.Icc (-1 : ℝ) 1) =
            {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1 : ℝ) 1} := rfl
      have hm : volume (MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Set.Icc (-1 : ℝ) 1) =
          volume (Set.Icc (-1 : ℝ) 1) := by
        convert (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
          measurableSet_Icc.nullMeasurableSet
      rw [← hpre, hm, Real.volume_Icc]
      norm_num
    have hmeas_box : MeasurableSet {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1 : ℝ) 1} :=
      measurableSet_Icc.preimage (measurable_pi_apply 0)
    have hpre2 :
        (@WithLp.ofLp 2 (Fin 1 → ℝ) ⁻¹' {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1 : ℝ) 1}) =
          {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} := rfl
    rw [← hpre2, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage hmeas_box.nullMeasurableSet, h1]
  have hrhs : ((((1 : ℕ) : ℝ) + 1) ^ 1 / ((1 : ℕ).factorial : ℝ)) = 2 := by norm_num
  rw [hrhs]
  exact (measure_mono hsub).trans hvol_box.le

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_ehrhart_s_volume_conjecture.main := by
  intro h1 h2 h3 n K c hconv hcomp hne hlatt hcom
  rcases ehrhart_translate_props hconv hcomp hne hlatt hcom with
    ⟨hconv', hcomp', hne', hlatt', hcom', hvol'⟩
  rw [← hvol']
  by_cases hn0 : n = 0
  · subst hn0
    exact ehrhart_dim_zero
  · by_cases hn1 : n = 1
    · subst hn1
      exact ehrhart_dim_one hconv' hlatt'
    · by_cases hn2 : n = 2
      · subst hn2
        have h92 : ((((2 : ℕ) : ℝ) + 1) ^ 2 / ((2 : ℕ).factorial : ℝ)) = (9 : ℝ) / 2 := by
          norm_num
        rw [h92]
        exact h1 _ hconv' hcomp' hne' hlatt' hcom'
      · have hn3 : 3 ≤ n := by omega
        refine ENNReal.le_of_forall_pos_le_add ?_
        intro ε hε _
        have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
        rcases h3 n _ (ε : ℝ) hn3 hε_real hconv' hcomp' hne' hlatt' hcom' with
          ⟨S, hSne, hSlatt, hScom, hSvol⟩
        have hP := h2 n S hn3 hSne hSlatt hScom
        have hε_eq : ENNReal.ofReal (ε : ℝ) = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal
        rw [hε_eq] at hSvol
        exact hSvol.trans (by gcongr)

end OMA.R_wp_ehrhart_s_volume_conjecture_R1
