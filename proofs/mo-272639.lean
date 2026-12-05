import OMAStatements.S_mo_272639
import Mathlib

open MeasureTheory

namespace OMA.S_mo_272639_Proof

private abbrev J := Set.Icc (0 : ℝ) 1

private noncomputable abbrev mJ : Measure J :=
  Measure.comap (fun x : J => (x : ℝ)) (volume : Measure ℝ)

private noncomputable abbrev μJ : Measure (J × J) := mJ.prod mJ

/-! ### Step 1: Basic properties of `mJ` and `μJ` -/

private lemma mJ_apply {s : Set J} (hs : MeasurableSet s) :
    mJ s = volume ((Subtype.val : J → ℝ) '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 ht)
    volume hs

private lemma mJ_univ : mJ Set.univ = 1 := by
  rw [mJ_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

private instance : IsProbabilityMeasure mJ := ⟨mJ_univ⟩

private lemma μJ_univ : μJ Set.univ = 1 := by
  rw [← Set.univ_prod_univ, Measure.prod_prod, mJ_univ, one_mul]

/-! ### Step 2: Hamel-basis decomposition of `ℝ × ℝ` -/

private noncomputable abbrev hamelBasis := Module.Basis.ofVectorSpace ℚ ℝ

private abbrev HamelIdx := Module.Basis.ofVectorSpaceIndex ℚ ℝ

private noncomputable def coord (x : ℝ) : HamelIdx →₀ ℚ :=
  hamelBasis.repr x

private noncomputable def pairSupp (p : ℝ × ℝ) : Finset HamelIdx :=
  (coord p.1).support ∪ (coord p.2).support

private lemma exists_goodQ (p : ℝ × ℝ) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧
      ∀ i ∈ pairSupp p, q ≠ coord p.1 i / coord p.2 i := by
  let S : Finset ℚ := (pairSupp p).image (fun i => coord p.1 i / coord p.2 i)
  let seq : ℕ → ℚ := fun n => 1 / ((n : ℚ) + 2)
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    have ha : (a : ℚ) + 2 ≠ 0 := by positivity
    have hb : (b : ℚ) + 2 ≠ 0 := by positivity
    simp only [seq, one_div, inv_inj] at hab
    have hq : (a : ℚ) = (b : ℚ) := by linarith
    exact_mod_cast hq
  have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  obtain ⟨q, ⟨n, rfl⟩, hq_not_mem⟩ := (hinf.sdiff S.finite_toSet).nonempty
  refine ⟨seq n, ?_, ?_, ?_⟩
  · simp only [seq, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    positivity
  · simp only [seq, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith
  · intro i hi heq
    apply hq_not_mem
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, heq.symm⟩)

private noncomputable def goodQ (p : ℝ × ℝ) : ℚ :=
  (exists_goodQ p).choose

private lemma goodQ_pos (p : ℝ × ℝ) : 0 < (goodQ p : ℝ) :=
  (exists_goodQ p).choose_spec.1

private lemma goodQ_lt_one (p : ℝ × ℝ) : (goodQ p : ℝ) < 1 :=
  (exists_goodQ p).choose_spec.2.1

private lemma goodQ_avoid (p : ℝ × ℝ) {i : HamelIdx} (hi : i ∈ pairSupp p) :
    goodQ p ≠ coord p.1 i / coord p.2 i :=
  (exists_goodQ p).choose_spec.2.2 i hi

private lemma coord_sub_mul (x y : ℝ) (q : ℚ) (i : HamelIdx) :
    coord (x - (q : ℝ) * y) i = coord x i - q * coord y i := by
  have hsmul : (q : ℝ) * y = q • y := (Rat.smul_def q y).symm
  simp only [coord, hsmul, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]

private lemma support_sub_goodQ (p : ℝ × ℝ) :
    (coord (p.1 - (goodQ p : ℝ) * p.2)).support = pairSupp p := by
  ext i
  rw [Finsupp.mem_support_iff, coord_sub_mul]
  constructor
  · intro hne
    by_contra hi
    have h1 : coord p.1 i = 0 := by
      rw [← Finsupp.notMem_support_iff]
      exact fun h => hi (Finset.mem_union_left _ h)
    have h2 : coord p.2 i = 0 := by
      rw [← Finsupp.notMem_support_iff]
      exact fun h => hi (Finset.mem_union_right _ h)
    simp [h1, h2] at hne
  · intro hi
    by_cases h2 : coord p.2 i = 0
    · have h1 : i ∈ (coord p.1).support := by
        rcases Finset.mem_union.1 hi with h | h
        · exact h
        · exact absurd h2 (Finsupp.mem_support_iff.1 h)
      have h1ne : coord p.1 i ≠ 0 := Finsupp.mem_support_iff.1 h1
      simp [h2, h1ne]
    · intro hzero
      apply goodQ_avoid p hi
      have heq : coord p.1 i = goodQ p * coord p.2 i := sub_eq_zero.1 hzero
      rw [heq, mul_div_cancel_right₀ _ h2]

private lemma fiber_countable (S : Finset HamelIdx) :
    Countable {p : ℝ × ℝ // pairSupp p = S} := by
  let φ : {p : ℝ × ℝ // pairSupp p = S} → (S → ℚ) × (S → ℚ) :=
    fun p => (fun i => coord p.1.1 i.1, fun i => coord p.1.2 i.1)
  have hφ : Function.Injective φ := by
    intro a b hab
    have h1 : coord a.1.1 = coord b.1.1 := by
      ext i
      by_cases hi : i ∈ S
      · exact congrFun (congrArg Prod.fst hab) ⟨i, hi⟩
      · have ha : coord a.1.1 i = 0 := by
          rw [← Finsupp.notMem_support_iff]
          intro h
          exact hi (a.2 ▸ Finset.mem_union_left _ h)
        have hb : coord b.1.1 i = 0 := by
          rw [← Finsupp.notMem_support_iff]
          intro h
          exact hi (b.2 ▸ Finset.mem_union_left _ h)
        rw [ha, hb]
    have h2 : coord a.1.2 = coord b.1.2 := by
      ext i
      by_cases hi : i ∈ S
      · exact congrFun (congrArg Prod.snd hab) ⟨i, hi⟩
      · have ha : coord a.1.2 i = 0 := by
          rw [← Finsupp.notMem_support_iff]
          intro h
          exact hi (a.2 ▸ Finset.mem_union_right _ h)
        have hb : coord b.1.2 i = 0 := by
          rw [← Finsupp.notMem_support_iff]
          intro h
          exact hi (b.2 ▸ Finset.mem_union_right _ h)
        rw [ha, hb]
    apply Subtype.ext
    exact Prod.ext (hamelBasis.repr.injective h1) (hamelBasis.repr.injective h2)
  exact hφ.countable

private noncomputable def fiberIdx (S : Finset HamelIdx) :
    {p : ℝ × ℝ // pairSupp p = S} → ℕ :=
  letI := fiber_countable S
  (Countable.exists_injective_nat {p : ℝ × ℝ // pairSupp p = S}).choose

private lemma fiberIdx_injective (S : Finset HamelIdx) :
    Function.Injective (fiberIdx S) :=
  letI := fiber_countable S
  (Countable.exists_injective_nat {p : ℝ × ℝ // pairSupp p = S}).choose_spec

private noncomputable def tag (p : ℝ × ℝ) : ℚ × ℕ :=
  (goodQ p, fiberIdx (pairSupp p) ⟨p, rfl⟩)

private lemma eq_of_tag_eq_of_sub_eq {p p' : ℝ × ℝ}
    (htag : tag p = tag p')
    (hsub : p.1 - (goodQ p : ℝ) * p.2 = p'.1 - (goodQ p : ℝ) * p'.2) :
    p = p' := by
  have hq : goodQ p = goodQ p' := congrArg Prod.fst htag
  have hidx : fiberIdx (pairSupp p) ⟨p, rfl⟩ = fiberIdx (pairSupp p') ⟨p', rfl⟩ :=
    congrArg Prod.snd htag
  have hS : pairSupp p = pairSupp p' := by
    rw [← support_sub_goodQ p, ← support_sub_goodQ p', hsub, hq]
  have aux : ∀ {S₁ S₂ : Finset HamelIdx} (_ : S₁ = S₂)
      (a : {x : ℝ × ℝ // pairSupp x = S₁}) (b : {x : ℝ × ℝ // pairSupp x = S₂}),
      fiberIdx S₁ a = fiberIdx S₂ b → a.1 = b.1 := by
    rintro S _ rfl a b h
    exact congrArg Subtype.val (fiberIdx_injective S h)
  exact aux hS ⟨p, rfl⟩ ⟨p', rfl⟩ hidx

/-! ### Step 3: Explicit measure-preserving bijections `T q : J × J → J × J` -/

private noncomputable def shear1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (v u : J) : J :=
  if hu : (u : ℝ) = 1 then
    ⟨1, by norm_num⟩
  else if hlt : (u : ℝ) + q * (v : ℝ) < 1 then
    ⟨(u : ℝ) + q * (v : ℝ), by
      have hv0 : 0 ≤ (v : ℝ) := v.2.1
      have hu0 : 0 ≤ (u : ℝ) := u.2.1
      constructor <;> nlinarith⟩
  else
    ⟨(u : ℝ) + q * (v : ℝ) - 1, by
      have hv1 : (v : ℝ) ≤ 1 := v.2.2
      have hu1 : (u : ℝ) ≤ 1 := u.2.2
      constructor <;> nlinarith⟩

private noncomputable def invShear1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (v x : J) : J :=
  if hx : (x : ℝ) = 1 then
    ⟨1, by norm_num⟩
  else if hle : q * (v : ℝ) ≤ (x : ℝ) then
    ⟨(x : ℝ) - q * (v : ℝ), by
      have hv0 : 0 ≤ (v : ℝ) := v.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      constructor <;> nlinarith⟩
  else
    ⟨(x : ℝ) - q * (v : ℝ) + 1, by
      have hv1 : (v : ℝ) ≤ 1 := v.2.2
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      constructor <;> nlinarith⟩

private lemma invShear1_shear1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v u : J) :
    invShear1 q hq0 hq1 v (shear1 q hq0 hq1 v u) = u := by
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hv0 : 0 ≤ (v : ℝ) := v.2.1
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  apply Subtype.ext
  unfold shear1
  split_ifs with hu hlt
  · simp [invShear1, hu]
  · have hne : (u : ℝ) + q * (v : ℝ) ≠ 1 := ne_of_lt hlt
    have hle : q * (v : ℝ) ≤ (u : ℝ) + q * (v : ℝ) := by linarith
    simp [invShear1, hne, hle]
  · have hlt' : (u : ℝ) + q * (v : ℝ) - 1 < q * (v : ℝ) := by
      have : (u : ℝ) < 1 := lt_of_le_of_ne hu1 hu
      linarith
    have hne : (u : ℝ) + q * (v : ℝ) - 1 ≠ 1 := by nlinarith
    have hnle : ¬ q * (v : ℝ) ≤ (u : ℝ) + q * (v : ℝ) - 1 := not_le.2 hlt'
    simp [invShear1, hne, hnle]
    ring

private lemma shear1_invShear1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v x : J) :
    shear1 q hq0 hq1 v (invShear1 q hq0 hq1 v x) = x := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hv0 : 0 ≤ (v : ℝ) := v.2.1
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  apply Subtype.ext
  unfold invShear1
  split_ifs with hx hle
  · simp [shear1, hx]
  · have hxlt : (x : ℝ) < 1 := lt_of_le_of_ne hx1 hx
    have hne : (x : ℝ) - q * (v : ℝ) ≠ 1 := by nlinarith
    simp [shear1, hne, hxlt]
  · have hne : (x : ℝ) - q * (v : ℝ) + 1 ≠ 1 := by linarith
    have hnlt : ¬ (x : ℝ) - q * (v : ℝ) + 1 + q * (v : ℝ) < 1 := by linarith
    simp [shear1, hne, hnlt]
    ring

private noncomputable def T (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (p : J × J) : J × J :=
  (shear1 q hq0 hq1 p.2 p.1, p.2)

private lemma T_bijective {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Function.Bijective (T q hq0 hq1) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun p => (invShear1 q hq0 hq1 p.2 p.1, p.2), ?_, ?_⟩
  · intro p
    exact Prod.ext (invShear1_shear1 hq0 hq1 p.2 p.1) rfl
  · intro p
    exact Prod.ext (shear1_invShear1 hq0 hq1 p.2 p.1) rfl

private lemma measurable_T {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Measurable (T q hq0 hq1) := by
  refine Measurable.prodMk ?_ measurable_snd
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_comp_iff]
  have hval : (Subtype.val ∘ fun p : J × J => shear1 q hq0 hq1 p.2 p.1) =
      fun p : J × J =>
        if (p.1 : ℝ) = 1 then (1 : ℝ)
        else if (p.1 : ℝ) + q * (p.2 : ℝ) < 1 then (p.1 : ℝ) + q * (p.2 : ℝ)
        else (p.1 : ℝ) + q * (p.2 : ℝ) - 1 := by
    funext p
    change (shear1 q hq0 hq1 p.2 p.1 : ℝ) = _
    unfold shear1
    split_ifs <;> rfl
  rw [hval]
  have hm1 : Measurable (fun p : J × J => (p.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hm2 : Measurable (fun p : J × J => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hmadd : Measurable (fun p : J × J => (p.1 : ℝ) + q * (p.2 : ℝ)) :=
    hm1.add (measurable_const.mul hm2)
  exact Measurable.ite (measurableSet_eq_fun hm1 measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hmadd measurable_const) hmadd (hmadd.sub measurable_const))

private lemma measurable_shear1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : J) :
    Measurable (shear1 q hq0 hq1 v) :=
  measurable_fst.comp ((measurable_T hq0 hq1).comp (measurable_id.prodMk measurable_const))

private lemma volume_image_add_const (s : Set ℝ) (c : ℝ) :
    volume ((fun r : ℝ => r + c) '' s) = volume s := by
  have heq : (fun r : ℝ => r + c) '' s = (fun r : ℝ => r + (-c)) ⁻¹' s := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa using hr
    · intro hx
      exact ⟨x + -c, hx, by ring⟩
  rw [heq, measure_preimage_add_right]

private lemma measurePreserving_shear1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : J) :
    MeasurePreserving (shear1 q hq0 hq1 v) mJ mJ := by
  have hmeas := measurable_shear1 hq0 hq1 v
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  set a : ℝ := q * (v : ℝ)
  have ha0 : 0 ≤ a := mul_nonneg hq0.le v.2.1
  have ha1 : a < 1 := by nlinarith [v.2.2]
  let A1 : Set J := {x : J | (x : ℝ) < a}
  let A2 : Set J := {x : J | a ≤ (x : ℝ) ∧ (x : ℝ) < 1}
  let A3 : Set J := {x : J | (x : ℝ) = 1}
  have hA1 : MeasurableSet A1 := measurableSet_lt measurable_subtype_coe measurable_const
  have hA2 : MeasurableSet A2 :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hA3 : MeasurableSet A3 := measurableSet_eq_fun measurable_subtype_coe measurable_const
  let s1 := s ∩ A1
  let s2 := s ∩ A2
  let s3 := s ∩ A3
  have hs1 : MeasurableSet s1 := hs.inter hA1
  have hs2 : MeasurableSet s2 := hs.inter hA2
  have hs3 : MeasurableSet s3 := hs.inter hA3
  have hsunion : s = s1 ∪ s2 ∪ s3 := by
    ext x
    simp only [s1, s2, s3, A1, A2, A3, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      by_cases h1 : (x : ℝ) = 1
      · exact Or.inr ⟨hx, h1⟩
      · have hlt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 h1
        by_cases hlt : (x : ℝ) < a
        · exact Or.inl (Or.inl ⟨hx, hlt⟩)
        · exact Or.inl (Or.inr ⟨hx, not_lt.1 hlt, hlt1⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd12 : Disjoint s1 s2 :=
    Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 hx2.2.1 hx1.2
  have hd12_3 : Disjoint (s1 ∪ s2) s3 :=
    Set.disjoint_left.2 fun x hx12 hx3 => by
      rcases hx12 with hx1 | hx2
      · exact ne_of_lt (hx1.2.trans ha1) hx3.2
      · exact ne_of_lt hx2.2.2 hx3.2
  have hm_pre_1 : mJ (shear1 q hq0 hq1 v ⁻¹' s1) = mJ s1 := by
    rw [mJ_apply (hs1.preimage hmeas), mJ_apply hs1]
    have himg : (Subtype.val : J → ℝ) '' (shear1 q hq0 hq1 v ⁻¹' s1) =
        (fun r : ℝ => r + (1 - a)) '' ((Subtype.val : J → ℝ) '' s1) := by
      ext r
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hlt_a : (shear1 q hq0 hq1 v u : ℝ) < a := hu.2
        have hu_ne1 : (u : ℝ) ≠ 1 := by
          intro h1
          simp only [shear1, h1, ↓reduceDIte] at hlt_a
          linarith
        have hnotlt : ¬ (u : ℝ) + a < 1 := by
          intro hlt
          have : (shear1 q hq0 hq1 v u : ℝ) = (u : ℝ) + a := by
            simp [shear1, hu_ne1, a, hlt]
          linarith [u.2.1]
        have hval : (shear1 q hq0 hq1 v u : ℝ) = (u : ℝ) + a - 1 := by
          simp [shear1, hu_ne1, a, hnotlt]
        exact ⟨(shear1 q hq0 hq1 v u : ℝ), ⟨shear1 q hq0 hq1 v u, hu, rfl⟩, by linarith⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hx0 : 0 ≤ (x : ℝ) := x.2.1
        have hxa : (x : ℝ) < a := hx.2
        let u : J := ⟨(x : ℝ) + (1 - a), by constructor <;> linarith⟩
        have hu_ne1 : (u : ℝ) ≠ 1 := by
          change (x : ℝ) + (1 - a) ≠ 1
          linarith
        have hnotlt : ¬ (u : ℝ) + a < 1 := by
          change ¬ (x : ℝ) + (1 - a) + a < 1
          linarith
        have hsh : shear1 q hq0 hq1 v u = x := by
          apply Subtype.ext
          simp only [shear1, hu_ne1, ↓reduceDIte, a, hnotlt]
          change (x : ℝ) + (1 - a) + a - 1 = (x : ℝ)
          ring
        exact ⟨u, by simpa [hsh] using hx, rfl⟩
    rw [himg, volume_image_add_const]
  have hm_pre_2 : mJ (shear1 q hq0 hq1 v ⁻¹' s2) = mJ s2 := by
    rw [mJ_apply (hs2.preimage hmeas), mJ_apply hs2]
    have himg : (Subtype.val : J → ℝ) '' (shear1 q hq0 hq1 v ⁻¹' s2) =
        (fun r : ℝ => r + (-a)) '' ((Subtype.val : J → ℝ) '' s2) := by
      ext r
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hge_a : a ≤ (shear1 q hq0 hq1 v u : ℝ) := hu.2.1
        have hlt_1 : (shear1 q hq0 hq1 v u : ℝ) < 1 := hu.2.2
        have hu_ne1 : (u : ℝ) ≠ 1 := by
          intro h1
          simp only [shear1, h1, ↓reduceDIte] at hlt_1
          linarith
        have hlt : (u : ℝ) + a < 1 := by
          by_contra hnotlt
          have hval : (shear1 q hq0 hq1 v u : ℝ) = (u : ℝ) + a - 1 := by
            simp [shear1, hu_ne1, a, hnotlt]
          have hu_lt1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu_ne1
          linarith
        have hval : (shear1 q hq0 hq1 v u : ℝ) = (u : ℝ) + a := by
          simp [shear1, hu_ne1, a, hlt]
        exact ⟨(shear1 q hq0 hq1 v u : ℝ), ⟨shear1 q hq0 hq1 v u, hu, rfl⟩, by linarith⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxa : a ≤ (x : ℝ) := hx.2.1
        have hx1 : (x : ℝ) < 1 := hx.2.2
        let u : J := ⟨(x : ℝ) + (-a), by constructor <;> linarith⟩
        have hu_ne1 : (u : ℝ) ≠ 1 := by
          change (x : ℝ) + (-a) ≠ 1
          linarith
        have hlt : (u : ℝ) + a < 1 := by
          change (x : ℝ) + (-a) + a < 1
          linarith
        have hsh : shear1 q hq0 hq1 v u = x := by
          apply Subtype.ext
          simp only [shear1, hu_ne1, ↓reduceDIte, a, hlt]
          change (x : ℝ) + (-a) + a = (x : ℝ)
          ring
        exact ⟨u, by simpa [hsh] using hx, rfl⟩
    rw [himg, volume_image_add_const]
  have hm_pre_3 : mJ (shear1 q hq0 hq1 v ⁻¹' s3) = mJ s3 := by
    congr 1
    ext u
    simp only [Set.mem_preimage, s3, A3, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, h1⟩
      have hu1 : (u : ℝ) = 1 := by
        by_contra hne
        by_cases hlt : (u : ℝ) + a < 1
        · simp only [shear1, hne, ↓reduceDIte, a, hlt] at h1
          linarith
        · simp only [shear1, hne, ↓reduceDIte, a, hlt] at h1
          linarith [u.2.2]
      have hsh : shear1 q hq0 hq1 v u = u := by
        apply Subtype.ext
        simp [shear1, hu1]
      exact ⟨hsh ▸ hu, hu1⟩
    · rintro ⟨hu, hu1⟩
      have hsh : shear1 q hq0 hq1 v u = u := by
        apply Subtype.ext
        simp [shear1, hu1]
      exact ⟨hsh.symm ▸ hu, by rw [hsh]; exact hu1⟩
  rw [hsunion, Set.preimage_union]
  rw [measure_union (hd12_3.preimage _) (hs3.preimage hmeas)]
  rw [Set.preimage_union, measure_union (hd12.preimage _) (hs2.preimage hmeas)]
  rw [measure_union hd12_3 hs3, measure_union hd12 hs2]
  rw [hm_pre_1, hm_pre_2, hm_pre_3]

private lemma measurePreserving_T {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    MeasurePreserving (T q hq0 hq1) μJ μJ := by
  have hmeas := measurable_T hq0 hq1
  refine ⟨hmeas, ?_⟩
  ext E hE
  rw [Measure.map_apply hmeas hE]
  rw [Measure.prod_apply_symm (hE.preimage hmeas), Measure.prod_apply_symm hE]
  refine lintegral_congr fun v => ?_
  have hsec : MeasurableSet ((fun x : J => (x, v)) ⁻¹' E) :=
    hE.preimage (measurable_id.prodMk measurable_const)
  have hpre : (fun x : J => (x, v)) ⁻¹' (T q hq0 hq1 ⁻¹' E) =
      shear1 q hq0 hq1 v ⁻¹' ((fun x : J => (x, v)) ⁻¹' E) := rfl
  rw [hpre, (measurePreserving_shear1 hq0 hq1 v).measure_preimage hsec.nullMeasurableSet]

/-! ### Step 4: Countable covering of `J × J` -/

private abbrev Idx := Option (ℚ × ℕ × Bool)

private def PTrue (q : ℚ) (k : ℕ) (u y : J) : Prop :=
  ∃ x : J, (x : ℝ) < 1 ∧ tag ((x : ℝ), (y : ℝ)) = (q, k) ∧
    (q : ℝ) * (y : ℝ) ≤ (x : ℝ) ∧ (u : ℝ) = (x : ℝ) - (q : ℝ) * (y : ℝ)

private def PFalse (q : ℚ) (k : ℕ) (u y : J) : Prop :=
  ∃ x : J, (x : ℝ) < 1 ∧ tag ((x : ℝ), (y : ℝ)) = (q, k) ∧
    (x : ℝ) < (q : ℝ) * (y : ℝ) ∧ (u : ℝ) = (x : ℝ) - (q : ℝ) * (y : ℝ) + 1

private noncomputable def fIdx : Idx → (J × J) → (J × J)
  | none => Prod.swap
  | some (q, _, _) =>
    if hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1 then T (q : ℝ) hq.1 hq.2 else id

open Classical in
private noncomputable def KIdx : Idx → J → J
  | none => fun _ => ⟨1, by norm_num⟩
  | some (q, k, true) => fun u =>
    if h : ∃ y : J, PTrue q k u y then h.choose else ⟨0, by norm_num⟩
  | some (q, k, false) => fun u =>
    if h : ∃ y : J, PFalse q k u y then h.choose else ⟨0, by norm_num⟩

private lemma fIdx_valid (i : Idx) :
    Function.Bijective (fIdx i) ∧ MeasurePreserving (fIdx i) μJ μJ := by
  cases i with
  | none =>
    exact ⟨Function.bijective_iff_has_inverse.2 ⟨Prod.swap, Prod.swap_swap, Prod.swap_swap⟩,
      Measure.measurePreserving_swap⟩
  | some p =>
    rcases p with ⟨q, k, b⟩
    dsimp [fIdx]
    split_ifs with hq
    · exact ⟨T_bijective hq.1 hq.2, measurePreserving_T hq.1 hq.2⟩
    · exact ⟨Function.bijective_id, MeasurePreserving.id μJ⟩

private lemma cover_univ (p : J × J) :
    ∃ i : Idx, p ∈ fIdx i '' Set.range (fun u : J => (u, KIdx i u)) := by
  rcases p with ⟨x, y⟩
  by_cases hx1 : (x : ℝ) = 1
  · refine ⟨none, (y, KIdx none y), ⟨y, rfl⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      simpa [fIdx, KIdx] using hx1.symm
    · rfl
  · have hxlt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    set q : ℚ := goodQ ((x : ℝ), (y : ℝ))
    set k : ℕ := (tag ((x : ℝ), (y : ℝ))).2
    have hq0 : 0 < (q : ℝ) := goodQ_pos ((x : ℝ), (y : ℝ))
    have hq1 : (q : ℝ) < 1 := goodQ_lt_one ((x : ℝ), (y : ℝ))
    have htag_xy : tag ((x : ℝ), (y : ℝ)) = (q, k) := rfl
    by_cases hle : (q : ℝ) * (y : ℝ) ≤ (x : ℝ)
    · let u : J := ⟨(x : ℝ) - (q : ℝ) * (y : ℝ), by
        have hy0 : 0 ≤ (y : ℝ) := y.2.1
        constructor <;> nlinarith [x.2.2]⟩
      have hex : ∃ y' : J, PTrue q k u y' := ⟨y, x, hxlt1, htag_xy, hle, rfl⟩
      have hKeq : KIdx (some (q, k, true)) u = y := by
        have hdef : KIdx (some (q, k, true)) u = hex.choose := by
          simp [KIdx, hex]
        rw [hdef]
        obtain ⟨x', _, htag', _, hu'⟩ := hex.choose_spec
        have hpair := eq_of_tag_eq_of_sub_eq
          (p := ((x : ℝ), (y : ℝ))) (p' := ((x' : ℝ), (hex.choose : ℝ)))
          (htag_xy.trans htag'.symm)
          (by change (x : ℝ) - (q : ℝ) * (y : ℝ) = (x' : ℝ) - (q : ℝ) * (hex.choose : ℝ)
              exact hu')
        exact Subtype.ext (congrArg Prod.snd hpair).symm
      refine ⟨some (q, k, true), (u, KIdx (some (q, k, true)) u), ⟨u, rfl⟩, ?_⟩
      rw [hKeq]
      simp only [fIdx, hq0, hq1, and_self, ↓reduceDIte, T]
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      have hu_ne1 : (u : ℝ) ≠ 1 := by
        change (x : ℝ) - (q : ℝ) * (y : ℝ) ≠ 1
        nlinarith [y.2.1]
      have hlt : (u : ℝ) + (q : ℝ) * (y : ℝ) < 1 := by
        change (x : ℝ) - (q : ℝ) * (y : ℝ) + (q : ℝ) * (y : ℝ) < 1
        linarith
      simp only [shear1, hu_ne1, ↓reduceDIte, hlt]
      change (x : ℝ) - (q : ℝ) * (y : ℝ) + (q : ℝ) * (y : ℝ) = (x : ℝ)
      ring
    · have hlt_xy : (x : ℝ) < (q : ℝ) * (y : ℝ) := not_le.1 hle
      let u : J := ⟨(x : ℝ) - (q : ℝ) * (y : ℝ) + 1, by
        have hx0 : 0 ≤ (x : ℝ) := x.2.1
        have hy1 : (y : ℝ) ≤ 1 := y.2.2
        constructor <;> nlinarith⟩
      have hex : ∃ y' : J, PFalse q k u y' := ⟨y, x, hxlt1, htag_xy, hlt_xy, rfl⟩
      have hKeq : KIdx (some (q, k, false)) u = y := by
        have hdef : KIdx (some (q, k, false)) u = hex.choose := by
          simp [KIdx, hex]
        rw [hdef]
        obtain ⟨x', _, htag', _, hu'⟩ := hex.choose_spec
        have hpair := eq_of_tag_eq_of_sub_eq
          (p := ((x : ℝ), (y : ℝ))) (p' := ((x' : ℝ), (hex.choose : ℝ)))
          (htag_xy.trans htag'.symm)
          (by change (x : ℝ) - (q : ℝ) * (y : ℝ) = (x' : ℝ) - (q : ℝ) * (hex.choose : ℝ)
              change (x : ℝ) - (q : ℝ) * (y : ℝ) + 1 = (x' : ℝ) - (q : ℝ) * (hex.choose : ℝ) + 1 at hu'
              linarith)
        exact Subtype.ext (congrArg Prod.snd hpair).symm
      refine ⟨some (q, k, false), (u, KIdx (some (q, k, false)) u), ⟨u, rfl⟩, ?_⟩
      rw [hKeq]
      simp only [fIdx, hq0, hq1, and_self, ↓reduceDIte, T]
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      have hu_ne1 : (u : ℝ) ≠ 1 := by
        change (x : ℝ) - (q : ℝ) * (y : ℝ) + 1 ≠ 1
        linarith
      have hnotlt : ¬ (u : ℝ) + (q : ℝ) * (y : ℝ) < 1 := by
        change ¬ (x : ℝ) - (q : ℝ) * (y : ℝ) + 1 + (q : ℝ) * (y : ℝ) < 1
        linarith [x.2.1]
      simp only [shear1, hu_ne1, ↓reduceDIte, hnotlt]
      change (x : ℝ) - (q : ℝ) * (y : ℝ) + 1 + (q : ℝ) * (y : ℝ) - 1 = (x : ℝ)
      ring

end OMA.S_mo_272639_Proof

theorem OMA.solution : type_of% @OMA.S_mo_272639.main := by
  dsimp only
  intro h
  obtain ⟨e, he⟩ := exists_surjective_nat OMA.S_mo_272639_Proof.Idx
  let K : ℕ → OMA.S_mo_272639_Proof.J → OMA.S_mo_272639_Proof.J :=
    fun n => OMA.S_mo_272639_Proof.KIdx (e n)
  let f : ℕ → (OMA.S_mo_272639_Proof.J × OMA.S_mo_272639_Proof.J) →
      (OMA.S_mo_272639_Proof.J × OMA.S_mo_272639_Proof.J) :=
    fun n => OMA.S_mo_272639_Proof.fIdx (e n)
  have hzero : OMA.S_mo_272639_Proof.μJ Set.univ = 0 := by
    refine h K f (fun n => OMA.S_mo_272639_Proof.fIdx_valid (e n)) Set.univ
      MeasurableSet.univ.nullMeasurableSet ?_
    intro p _
    obtain ⟨i, hi⟩ := OMA.S_mo_272639_Proof.cover_univ p
    obtain ⟨n, rfl⟩ := he i
    exact Set.mem_iUnion.2 ⟨n, hi⟩
  rw [OMA.S_mo_272639_Proof.μJ_univ] at hzero
  exact one_ne_zero hzero
