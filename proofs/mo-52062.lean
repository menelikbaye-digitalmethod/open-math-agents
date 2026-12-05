import OMAStatements.S_mo_52062
import Mathlib

open Set Cardinal Submodule Module
open scoped InnerProductSpace

namespace OMA.P_mo_52062

open OMA.S_mo_52062

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem cube_norm {n : ℕ} (hn : 0 < n) {x : Euc n} (hx : x ∈ cube n) :
    ‖x‖ = 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hcoord (i : Fin n) : x i ^ 2 = (n : ℝ)⁻¹ := by
    rcases hx i with h | h <;> rw [h] <;> simp [inv_pow, hs]
  have hnorm : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hcoord, hnR.ne']
  nlinarith [norm_nonneg x]

private theorem cube_neg {n : ℕ} {x : Euc n} (hx : x ∈ cube n) : -x ∈ cube n := by
  intro i
  change -(x i) = _ ∨ -(x i) = _
  rcases hx i with h | h
  · exact Or.inr (congrArg Neg.neg h)
  · exact Or.inl (by rw [h, neg_neg])

private noncomputable def diagonal (n : ℕ) : Euc n :=
  WithLp.toLp 2 fun _ : Fin n => (Real.sqrt n)⁻¹

private theorem diagonal_mem (n : ℕ) : diagonal n ∈ cube n :=
  fun _ => Or.inl rfl

private theorem cube_finite (n : ℕ) : (cube n).Finite := by
  classical
  let signs (b : Fin n → Bool) : Euc n :=
    WithLp.toLp 2 fun i => if b i then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹
  apply (Set.finite_range signs).subset
  intro x hx
  refine ⟨fun i => decide (x i = (Real.sqrt n)⁻¹), ?_⟩
  ext i
  change (if decide (x i = (Real.sqrt n)⁻¹) then _ else _) = x i
  by_cases h : x i = (Real.sqrt n)⁻¹
  · simp [h]
  · simpa [h] using (hx i).resolve_left h |>.symm

private theorem union_small {ι X : Type} {s : ι → Set X} {c a : Cardinal}
    (hc : ℵ₀ ≤ c) (hi : Cardinal.mk ι < c) (ha : a < c)
    (hs : ∀ i, Cardinal.mk (s i) ≤ a) :
    Cardinal.mk (⋃ i, s i) < c := by
  exact (Cardinal.mk_iUnion_le s).trans_lt
    ((mul_le_mul' le_rfl (ciSup_le' hs)).trans_lt (Cardinal.mul_lt_of_lt hc hi ha))

/-- Enumerate the target by its initial ordinal and extend the disjoint family whenever needed. -/
private theorem greedyPartition {X : Type} {U : Set X} (mate : X → X)
    (good : Set X → Prop) (hsize : Cardinal.mk U ≤ 𝔠)
    (hgood : ∀ A, good A → A ⊆ U ∧ ∀ x ∈ A, mate x ∈ A)
    (hfinite : ∀ A, good A → Cardinal.mk A ≤ ℵ₀)
    (next : ∀ x ∈ U, ∀ B : Set X, Cardinal.mk B < 𝔠 →
      (∀ y ∈ B, mate y ∈ B) → x ∉ B → ∃ A, good A ∧ x ∈ A ∧ Disjoint A B) :
    ∃ parts : Set (Set X), parts.PairwiseDisjoint id ∧ ⋃₀ parts = U ∧
      ∀ A ∈ parts, good A := by
  classical
  let I := (Cardinal.mk U).ord.ToType
  have hI : Cardinal.mk I = Cardinal.mk U := by
    dsimp [I]
    simp [Cardinal.mk_toType]
  have horder : (Cardinal.mk I).ord = Ordinal.type (fun a b : I => a < b) := by
    rw [hI]
    exact (Ordinal.type_toType _).symm
  let enumerate : I ≃ U := (Cardinal.eq.mp hI).some
  let earlier (i : I) (f : ∀ j : I, j < i → Set X) : Set X :=
    ⋃ j : Set.Iio i, f j.1 j.2
  let used (B : Set X) (i : I) : Prop :=
    Cardinal.mk B < 𝔠 ∧ (∀ y ∈ B, mate y ∈ B) ∧ (enumerate i : X) ∉ B
  let step (i : I) (f : ∀ j : I, j < i → Set X) : Set X :=
    if h : used (earlier i f) i then
      (next _ (enumerate i).2 _ h.1 h.2.1 h.2.2).choose
    else ∅
  let blocks : I → Set X := wellFounded_lt.fix step
  let before (i : I) : Set X := ⋃ j : Set.Iio i, blocks j.1
  have hfix (i : I) : blocks i = step i (fun j _ => blocks j) :=
    WellFounded.fix_eq _ _ _
  have hstep (i : I) :
      (blocks i = ∅ ∨ good (blocks i) ∧ (enumerate i : X) ∈ blocks i ∧
        Disjoint (blocks i) (before i)) ∧
      (used (before i) i → (enumerate i : X) ∈ blocks i) := by
    rw [hfix i]
    change ( (if h : used (before i) i then _ else ∅) = ∅ ∨
      good (if h : used (before i) i then _ else ∅) ∧
      (enumerate i : X) ∈ (if h : used (before i) i then _ else ∅) ∧
      Disjoint (if h : used (before i) i then _ else ∅) (before i)) ∧
      (used (before i) i → (enumerate i : X) ∈ (if h : used (before i) i then _ else ∅))
    split_ifs with h
    · have H := (next _ (enumerate i).2 _ h.1 h.2.1 h.2.2).choose_spec
      exact ⟨Or.inr H, fun _ => H.2.1⟩
    · exact ⟨Or.inl rfl, fun hi => (h hi).elim⟩
  refine ⟨{A | ∃ i, A = blocks i ∧ A.Nonempty}, ?_, ?_, ?_⟩
  · rintro A ⟨i, rfl, hAi⟩ B ⟨j, rfl, hBj⟩ hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases (hstep j).1 with he | hj
      · simp [he] at hBj
      · exact (hj.2.2.mono_right (subset_iUnion (fun k : Set.Iio j => blocks k.1)
          ⟨i, hij⟩)).symm
    · exact (hne rfl).elim
    · rcases (hstep i).1 with he | hi
      · simp [he] at hAi
      · exact hi.2.2.mono_right (subset_iUnion (fun k : Set.Iio i => blocks k.1) ⟨j, hji⟩)
  · apply Subset.antisymm
    · rintro x ⟨A, ⟨i, rfl, hA⟩, hx⟩
      rcases (hstep i).1 with he | h
      · simp [he] at hx
      · exact (hgood _ h.1).1 hx
    · intro x hx
      obtain ⟨i, hi⟩ := enumerate.surjective ⟨x, hx⟩
      have hix : (enumerate i : X) = x := congrArg Subtype.val hi
      by_cases h : x ∈ before i
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
        exact ⟨blocks j.1, ⟨j.1, rfl, ⟨x, hj⟩⟩, hj⟩
      · have hsmall : Cardinal.mk (before i) < 𝔠 := by
          refine union_small aleph0_le_continuum
            ((Cardinal.mk_Iio_lt i horder).trans_le (hI.le.trans hsize))
            aleph0_lt_continuum ?_
          intro j
          rcases (hstep j.1).1 with he | hj
          · simp [he]
          · exact hfinite _ hj.1
        have hmate : ∀ y ∈ before i, mate y ∈ before i := by
          intro y hy
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
          rcases (hstep j.1).1 with he | hgoodj
          · simp [he] at hj
          · exact Set.mem_iUnion.mpr ⟨j, (hgood _ hgoodj.1).2 y hj⟩
        have hnot : (enumerate i : X) ∉ before i := by rwa [hix]
        have hb : x ∈ blocks i := by
          simpa only [hix] using (hstep i).2 ⟨hsmall, hmate, hnot⟩
        exact ⟨blocks i, ⟨i, rfl, ⟨x, hb⟩⟩, hb⟩
  · rintro A ⟨i, rfl, hA⟩
    rcases (hstep i).1 with he | h
    · simp [he] at hA
    · exact h.1

private theorem finite_nonzero_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) (s : Finset E)
    (hs : ∀ y ∈ s, ∃ v ∈ K, ⟪v, y⟫_ℝ ≠ 0) :
    ∃ v ∈ K, ∀ y ∈ s, ⟪v, y⟫_ℝ ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, K.zero_mem, by simp⟩
  | @insert y s _ ih =>
    obtain ⟨v, hv, hvs⟩ := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
    obtain ⟨w, hw, hwy⟩ := hs y (Finset.mem_insert_self _ _)
    let forbidden := (insert y s).image fun z => -⟪v, z⟫_ℝ / ⟪w, z⟫_ℝ
    obtain ⟨t, ht⟩ := forbidden.finite_toSet.exists_notMem
    refine ⟨v + t • w, K.add_mem hv (K.smul_mem t hw), ?_⟩
    intro z hz hzero
    rw [inner_add_left, real_inner_smul_left] at hzero
    by_cases hwz : ⟪w, z⟫_ℝ = 0
    · rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact hwy hwz
      · exact hvs z hzs (by simpa [hwz] using hzero)
    · apply ht
      exact Finset.mem_image.mpr ⟨z, hz, (div_eq_iff hwz).mpr (by linarith)⟩

private theorem exists_inner_in_ortho {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u y : E} (hu : ‖u‖ = 1) (hy : ‖y‖ = 1) (hpos : y ≠ u) (hneg : y ≠ -u) :
    ∃ v ∈ (ℝ ∙ u)ᗮ, ⟪v, y⟫_ℝ ≠ 0 := by
  have hspan : y ∉ ℝ ∙ u := by
    rintro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have hnorm : ‖a • u‖ = 1 := by rw [ha, hy]
    have habs : |a| = 1 := by
      simpa only [norm_smul, hu, mul_one, Real.norm_eq_abs] using hnorm
    rcases (abs_eq_abs.mp (by simpa using habs : |a| = |(1 : ℝ)|)) with ha' | ha'
    · apply hpos
      simpa [ha'] using ha.symm
    · apply hneg
      simpa [ha'] using ha.symm
  let v := y - ⟪u, y⟫_ℝ • u
  have huv : ⟪u, v⟫_ℝ = 0 := by
    simp [v, inner_sub_right, real_inner_smul_right, hu]
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  have hvne : v ≠ 0 := fun h => hspan
    (Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp h).symm⟩)
  refine ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huv, ?_⟩
  have heq : ⟪v, y⟫_ℝ = ⟪v, v⟫_ℝ := by
    rw [show y = v + ⟪u, y⟫_ℝ • u by simp [v], inner_add_right, real_inner_smul_right, hvu]
    ring
  rw [heq, real_inner_self_eq_norm_sq]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hvne)

/-- Each moving vertex of the cube meets any given point at most once along the pencil of normals. -/
private theorem reflection_injective_on_parameter
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v w y : E} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : ⟪v, w⟫_ℝ = 0)
    (hvy : ⟪v, y⟫_ℝ ≠ 0) :
    Function.Injective (fun t : ℝ => ((ℝ ∙ (v + t • w))ᗮ).reflection y) := by
  let d (t : ℝ) := v + t • w
  let a (t : ℝ) := 2 * (⟪d t, y⟫_ℝ / ‖d t‖ ^ 2)
  have hwv : ⟪w, v⟫_ℝ = 0 := (real_inner_comm v w).trans hvw
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  have hww : ⟪w, w⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  have hd (t : ℝ) : d t ≠ 0 := by
    intro ht
    apply hvv
    simpa [d, inner_add_right, real_inner_smul_right, hvw] using
      congrArg (fun x => ⟪v, x⟫_ℝ) ht
  have hformula (t : ℝ) :
      ((ℝ ∙ d t)ᗮ).reflection y = y - a t • d t := by
    rw [reflection_orthogonal_apply, reflection_singleton_apply, neg_sub]
    congr 1
    rw [two_smul ℕ, ← two_smul ℝ, smul_smul]
    simp only [a, RCLike.ofReal_real_eq_id, id_eq]
  intro t s h
  change ((ℝ ∙ d t)ᗮ).reflection y = ((ℝ ∙ d s)ᗮ).reflection y at h
  rw [hformula, hformula] at h
  have hm : a t • d t = a s • d s := sub_right_inj.mp h
  have has : a t = a s := by
    apply mul_right_cancel₀ hvv
    simpa [d, inner_add_right, real_inner_smul_right, hvw] using
      congrArg (fun x => ⟪v, x⟫_ℝ) hm
  by_cases hat : a t = 0
  · have hz (r : ℝ) (hr : a r = 0) :
        ⟪v, y⟫_ℝ + r * ⟪w, y⟫_ℝ = 0 := by
      have he : ⟪d r, y⟫_ℝ = 0 := by
        by_contra hh
        exact (mul_ne_zero (by norm_num) (div_ne_zero hh
          (pow_ne_zero _ (norm_ne_zero_iff.mpr (hd r))))) hr
      simpa [d, inner_add_left, real_inner_smul_left] using he
    have ht := hz t hat
    have hs := hz s (has ▸ hat)
    have hwy : ⟪w, y⟫_ℝ ≠ 0 := fun h => hvy (by simpa [h] using ht)
    exact mul_right_cancel₀ hwy (by linarith)
  · apply mul_right_cancel₀ hww
    apply mul_left_cancel₀ hat
    simpa [d, inner_add_right, real_inner_smul_right, hwv, ← has] using
      congrArg (fun x => ⟪w, x⟫_ℝ) hm

private theorem choose_cube_avoiding {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ finrank ℝ E)
    {C B : Set E} (hC : C.Finite) (hunit : ∀ y ∈ C, ‖y‖ = 1)
    {u : E} (huC : u ∈ C) (hu : u ∉ B) (hnu : -u ∉ B)
    (hB : Cardinal.mk B < 𝔠) :
    ∃ F : E ≃ₗᵢ[ℝ] E, F u = u ∧ Disjoint (F '' C) B := by
  classical
  let K := (ℝ ∙ u)ᗮ
  have hun := hunit u huC
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hun
  have hK : 2 ≤ finrank ℝ K := by
    have hdim := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0] at hdim
    change 1 + finrank ℝ K = _ at hdim
    omega
  have hKpos : 0 < finrank ℝ K := by omega
  haveI : Nontrivial K := Module.finrank_pos_iff.mp hKpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : K)
  have hv₀' : (v₀ : E) ≠ 0 := fun h => hv₀ (Subtype.ext h)
  let rest := C \ ({u, -u} : Set E)
  have hrest : rest.Finite := hC.subset sdiff_subset
  let targets := insert (v₀ : E) hrest.toFinset
  obtain ⟨v, hvK, hv⟩ := finite_nonzero_inner K targets (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · refine ⟨v₀, v₀.2, ?_⟩
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv₀')
    · obtain ⟨hyC, hyn⟩ := hrest.mem_toFinset.mp hy'
      exact exists_inner_in_ortho hun (hunit y hyC)
        (fun h => hyn (by simp [h])) (fun h => hyn (by simp [h])))
  have hv₀v := hv v₀ (Finset.mem_insert_self _ _)
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv₀v
  let vK : K := ⟨v, hvK⟩
  have hvK0 : vK ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  let L := (ℝ ∙ vK)ᗮ
  have hL : 0 < finrank ℝ L := by
    have hdim := (ℝ ∙ vK).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hvK0] at hdim
    change 1 + finrank ℝ L = _ at hdim
    omega
  haveI : Nontrivial L := Module.finrank_pos_iff.mp hL
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : L)
  let w : E := ((w₀ : K) : E)
  have hw0 : w ≠ 0 := fun h => hw₀ (Subtype.ext (Subtype.ext h))
  have hvw : ⟪v, w⟫_ℝ = 0 := by
    change ⟪vK, (w₀ : K)⟫_ℝ = 0
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₀.2
  let F (t : ℝ) : E ≃ₗᵢ[ℝ] E := ((ℝ ∙ (v + t • w))ᗮ).reflection
  have hFu (t : ℝ) : F t u = u := by
    apply reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (K.add_mem hvK (K.smul_mem t (w₀ : K).2))
  let bad : rest → Set ℝ := fun y => (fun t => F t y) ⁻¹' B
  have hbad : Cardinal.mk (⋃ y, bad y) < 𝔠 := by
    refine union_small aleph0_le_continuum (hrest.lt_aleph0.trans aleph0_lt_continuum) hB ?_
    intro y
    refine Cardinal.mk_preimage_of_injective _ _ (reflection_injective_on_parameter hv0 hw0 hvw ?_)
    exact hv y (Finset.mem_insert_of_mem (hrest.mem_toFinset.mpr y.2))
  have hex : ∃ t : ℝ, t ∉ ⋃ y, bad y := by
    by_contra! h
    have h' : (⋃ y, bad y) = Set.univ := eq_univ_of_forall h
    rw [h', Cardinal.mk_univ, Cardinal.mk_real] at hbad
    exact (lt_irrefl _ hbad)
  obtain ⟨t, ht⟩ := hex
  refine ⟨F t, hFu t, Set.disjoint_left.mpr ?_⟩
  rintro z ⟨y, hy, rfl⟩ hz
  by_cases hp : y = u
  · exact hu (by simpa [hp, hFu] using hz)
  by_cases hn : y = -u
  · exact hnu (by simpa [hn, hFu] using hz)
  have hym : y ∈ rest := ⟨hy, by simp [hp, hn]⟩
  exact ht (Set.mem_iUnion.mpr ⟨⟨y, hym⟩, hz⟩)

private theorem cube_one :
    cube 1 = Metric.sphere (0 : Euc 1) 1 := by
  apply Subset.antisymm
  · exact fun _ hx => mem_sphere_zero_iff_norm.mpr (cube_norm (by omega) hx)
  · intro x hx i
    have hx' := mem_sphere_zero_iff_norm.mp hx
    have hsq := EuclideanSpace.real_norm_sq_eq x
    rw [hx', Fin.sum_univ_one, one_pow] at hsq
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hh : x 0 ^ 2 = (1 : ℝ) ^ 2 := by linarith
    simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hh)

private noncomputable def corner : Euc 2 :=
  WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

private theorem cube_two :
    cube 2 = ({diagonal 2, -diagonal 2, corner, -corner} : Set (Euc 2)) := by
  let c := (Real.sqrt 2)⁻¹
  have hd0 : diagonal 2 0 = c := rfl
  have hd1 : diagonal 2 1 = c := rfl
  have hc0 : corner 0 = c := rfl
  have hc1 : corner 1 = -c := rfl
  ext x
  change (∀ i : Fin 2, x i = c ∨ x i = -c) ↔ _
  rw [Fin.forall_fin_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hext (y : Euc 2) (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩
    · exact Or.inl (hext _ (h0.trans hd0.symm) (h1.trans hd1.symm))
    · exact Or.inr (Or.inr (Or.inl (hext _ (h0.trans hc0.symm) (h1.trans hc1.symm))))
    · refine Or.inr (Or.inr (Or.inr (hext _ ?_ ?_)))
      · exact h0.trans (congrArg Neg.neg hc0).symm
      · change x 1 = -(corner 1)
        simpa [hc1] using h1
    · exact Or.inr (Or.inl (hext _ (h0.trans (congrArg Neg.neg hd0).symm)
        (h1.trans (congrArg Neg.neg hd1).symm)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl hd0, Or.inl hd1⟩
    · exact ⟨Or.inr (congrArg Neg.neg hd0), Or.inr (congrArg Neg.neg hd1)⟩
    · exact ⟨Or.inl hc0, Or.inr hc1⟩
    · exact ⟨Or.inr (congrArg Neg.neg hc0), Or.inl (by change -(corner 1) = c; simp [hc1])⟩

private theorem diagonal_inner_corner : ⟪diagonal 2, corner⟫_ℝ = 0 := by
  let c := (Real.sqrt 2)⁻¹
  change (∑ i : Fin 2, ⟪diagonal 2 i, corner i⟫_ℝ) = 0
  rw [Fin.sum_univ_two]
  change ⟪c, c⟫_ℝ + ⟪c, -c⟫_ℝ = 0
  rw [inner_neg_right, add_neg_cancel]

private theorem square_partition :
    ∃ parts : Set (Set (Euc 2)), parts.PairwiseDisjoint id ∧
      ⋃₀ parts = Metric.sphere 0 1 ∧
      ∀ s ∈ parts, ∃ f : Euc 2 ≃ᵢ Euc 2, s = f '' cube 2 := by
  classical
  haveI : Fact (finrank ℝ (Euc 2) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let orient := (Module.finBasisOfFinrankEq ℝ (Euc 2) (n := 2)
    finrank_euclideanSpace_fin).orientation
  let J := orient.rightAngleRotation
  let orbit (x : Euc 2) : Set (Euc 2) := {x, -x, J x, -J x}
  let U := Metric.sphere (0 : Euc 2) 1
  have hJ (x : Euc 2) : J (J x) = -x := orient.rightAngleRotation_rightAngleRotation x
  have horbit {x y : Euc 2} (hy : y ∈ orbit x) : orbit y = orbit x := by
    simp only [orbit, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rfl
    all_goals
      ext z
      simp only [orbit, mem_insert_iff, mem_singleton_iff, hJ, map_neg, neg_neg]
      tauto
  refine ⟨orbit '' U, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hne ((horbit hz).symm.trans (horbit hz'))
  · apply Subset.antisymm
    · rintro z ⟨s, ⟨x, hx, rfl⟩, hz⟩
      have hx' := mem_sphere_zero_iff_norm.mp hx
      apply mem_sphere_zero_iff_norm.mpr
      simp only [orbit, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simpa using hx'
    · intro x hx
      exact ⟨orbit x, ⟨x, hx, rfl⟩, by simp [orbit]⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := mem_sphere_zero_iff_norm.mp hx
    let u := diagonal 2
    let v := corner
    have hu : ‖u‖ = 1 := cube_norm (by omega) (diagonal_mem 2)
    have hv : ‖v‖ = 1 := cube_norm (by omega) (by rw [cube_two]; simp [v])
    let F : Euc 2 ≃ₗᵢ[ℝ] Euc 2 := ((ℝ ∙ (u - x))ᗮ).reflection
    have hFx : F u = x := reflection_sub (hu.trans hx'.symm)
    let G : Euc 2 ≃ₗᵢ[ℝ] Euc 2 := ((ℝ ∙ (F v - J x))ᗮ).reflection
    have hGJ : G (F v) = J x := by
      apply reflection_sub
      rw [F.norm_map, J.norm_map, hv, hx']
    have hGx : G x = x := by
      apply reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left]
      have h1 : ⟪F v, x⟫_ℝ = 0 := by
        rw [← hFx, LinearIsometryEquiv.inner_map_map, real_inner_comm]
        exact diagonal_inner_corner
      rw [h1, orient.inner_rightAngleRotation_self, sub_zero]
    let T := F.trans G
    have hTu : T u = x := by change G (F u) = x; rw [hFx, hGx]
    have hTv : T v = J x := hGJ
    refine ⟨T.toIsometryEquiv, ?_⟩
    change orbit x = T '' cube 2
    rw [cube_two]
    change orbit x = T '' ({u, -u, v, -v} : Set (Euc 2))
    simp only [orbit, Set.image_insert_eq, Set.image_singleton, map_neg, hTu, hTv]

private theorem large_partition (n : ℕ) (hn : 3 ≤ n) :
    ∃ parts : Set (Set (Euc n)), parts.PairwiseDisjoint id ∧
      ⋃₀ parts = Metric.sphere 0 1 ∧
      ∀ s ∈ parts, ∃ f : Euc n ≃ᵢ Euc n, s = f '' cube n := by
  let U := Metric.sphere (0 : Euc n) 1
  let good (A : Set (Euc n)) := ∃ F : Euc n ≃ₗᵢ[ℝ] Euc n, A = F '' cube n
  have hsize : Cardinal.mk U ≤ 𝔠 := by
    refine (Cardinal.mk_subtype_le _).trans ?_
    rw [Cardinal.mk_congr (WithLp.equiv 2 (Fin n → ℝ)), Cardinal.mk_arrow, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.mk_real]
    exact (Cardinal.power_le_power_left Cardinal.continuum_ne_zero
      (Cardinal.lt_aleph0_of_finite (Fin n)).le).trans_eq Cardinal.continuum_power_aleph0
  have hn' : 0 < n := by omega
  obtain ⟨parts, hdis, hcover, hparts⟩ := greedyPartition Neg.neg good hsize (by
    rintro A ⟨F, rfl⟩
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr ((F.norm_map y).trans (cube_norm hn' hy))
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨-y, cube_neg hy, F.map_neg y⟩) (by
    rintro A ⟨F, rfl⟩
    exact (cube_finite n).lt_aleph0.le.trans' Cardinal.mk_image_le) (by
    intro x hx B hB hmate hxB
    let u := diagonal n
    have hu := diagonal_mem n
    let F : Euc n ≃ₗᵢ[ℝ] Euc n := ((ℝ ∙ (u - x))ᗮ).reflection
    have hFx : F u = x := reflection_sub
      ((cube_norm hn' hu).trans (mem_sphere_zero_iff_norm.mp hx).symm)
    let B' := F ⁻¹' B
    have hB' : Cardinal.mk B' < 𝔠 := (Cardinal.mk_preimage_of_injective
      (F : Euc n → Euc n) B F.injective).trans_lt hB
    have huB : u ∉ B' := by
      change F u ∉ B
      rwa [hFx]
    have hnuB : -u ∉ B' := by
      intro h
      change F (-u) ∈ B at h
      rw [map_neg, hFx] at h
      exact hxB (by simpa using hmate (-x) h)
    obtain ⟨G, hGu, hG⟩ := choose_cube_avoiding
      (by rwa [finrank_euclideanSpace_fin]) (cube_finite n)
      (fun _ hy => cube_norm hn' hy) hu huB hnuB hB'
    let T := G.trans F
    refine ⟨T '' cube n, ⟨T, rfl⟩, ⟨u, hu, ?_⟩, Set.disjoint_left.mpr ?_⟩
    · change F (G u) = x
      rw [hGu, hFx]
    · rintro z ⟨y, hy, rfl⟩ hz
      exact Set.disjoint_left.mp hG (show G y ∈ G '' cube n from ⟨y, hy, rfl⟩) hz)
  exact ⟨parts, hdis, hcover, fun s hs => by
    obtain ⟨F, hF⟩ := hparts s hs
    exact ⟨F.toIsometryEquiv, hF⟩⟩

end OMA.P_mo_52062

theorem OMA.solution : type_of% @OMA.S_mo_52062.main := by
  intro n hn
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · refine ⟨{OMA.S_mo_52062.cube 1}, by simp,
      by simpa using OMA.P_mo_52062.cube_one, ?_⟩
    intro s hs
    have h : s = OMA.S_mo_52062.cube 1 := Set.mem_singleton_iff.mp hs
    refine ⟨IsometryEquiv.refl _, ?_⟩
    change s = id '' OMA.S_mo_52062.cube 1
    rwa [Set.image_id]
  rcases n with _ | n
  · exact OMA.P_mo_52062.square_partition
  · exact OMA.P_mo_52062.large_partition _ (by omega)
