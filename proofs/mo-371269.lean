import OMAStatements.S_mo_371269
import Mathlib

open OMA.S_mo_371269

open Polynomial IntermediateField in
/-- The two-generator primitive element step, needing only the second generator separable
(the proof of Mathlib's `Field.primitive_element_inf_aux`, with weaker hypotheses). -/
theorem mo371269_aux {F E : Type} [Field F] [Infinite F] [Field E] [Algebra F E] (α β : E)
    (hα : IsIntegral F α) (hβs : IsSeparable F β) : ∃ γ : E, F⟮α, β⟯ = F⟮γ⟯ := by
  have hβ := hβs.isIntegral
  let f := minpoly F α
  let g := minpoly F β
  let ιFE := algebraMap F E
  let ιEE' := algebraMap E (SplittingField (g.map ιFE))
  obtain ⟨c, hc⟩ := Field.primitive_element_inf_aux_exists_c (ιEE'.comp ιFE) (ιEE' α) (ιEE' β) f g
  let γ := α + c • β
  suffices β_in_Fγ : β ∈ F⟮γ⟯ by
    use γ
    apply le_antisymm
    · rw [adjoin_le_iff]
      have α_in_Fγ : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem β_in_Fγ c)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have α_in_Fαβ : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have β_in_Fαβ : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem α_in_Fαβ (F⟮α, β⟯.smul_mem β_in_Fαβ)
  classical
  let p := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (C (AdjoinSimple.gen F γ) - (C ↑c : F⟮γ⟯[X]) * X)) (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map ιFE).comp (C γ - C (ιFE c) * X)) (g.map ιFE)
  have map_g_ne_zero : g.map ιFE ≠ 0 := map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
  suffices p_linear : p.map (algebraMap F⟮γ⟯ E) = C h.leadingCoeff * (X - C β) by
    have finale : β = algebraMap F⟮γ⟯ E (-p.coeff 0 / p.coeff 1) := by
      simp [map_div₀, map_neg, ← coeff_map, ← coeff_map, p_linear,
        mul_sub, coeff_C, mul_div_cancel_left₀ β (mt leadingCoeff_eq_zero.mp h_ne_zero)]
    rw [finale]
    exact Subtype.mem (-p.coeff 0 / p.coeff 1)
  have h_sep : h.Separable := separable_gcd_right _ (.map hβs)
  have h_root : h.eval β = 0 := by
    apply eval_gcd_eq_zero
    · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map_algebraMap, ←
        Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [eval_map_algebraMap, minpoly.aeval]
  have h_splits : Splits (h.map ιEE') := by
    rw [← Polynomial.gcd_map]
    exact (SplittingField.splits _).of_dvd (map_ne_zero map_g_ne_zero)
      (EuclideanDomain.gcd_dvd_right _ _)
  have h_roots : ∀ x ∈ (h.map ιEE').roots, x = ιEE' β := by
    intro x hx
    rw [mem_roots_map h_ne_zero] at hx
    specialize hc (ιEE' γ - ιEE' (ιFE c) * x) (by
      have f_root := root_left_of_root_gcd hx
      rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at f_root
      exact (mem_roots_map (minpoly.ne_zero hα)).mpr f_root)
    specialize hc x (by
      rw [mem_roots_map (minpoly.ne_zero hβ), ← eval₂_map]
      exact root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, map_add, map_mul, RingHom.comp_apply]
    ring
  rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : E[X]) (?_ : E[X])
  · dsimp only [γ]
    convert! (gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
      map_C, AdjoinSimple.algebraMap_gen, Polynomial.map_mul, map_X]
    congr

open IntermediateField in
theorem OMA.solution : type_of% @OMA.S_mo_371269.main := by
  intro M L K _ _ _ _ _ _ _ _ _ hsep ⟨a, ha⟩
  have : FiniteDimensional M K := Module.Finite.trans L K
  by_cases hfin : Finite M
  · exact Field.exists_primitive_element_of_finite_bot M K
  rw [not_finite_iff_infinite] at hfin
  let a' : K := algebraMap L K a
  let Ks := separableClosure M K
  obtain ⟨g, hg⟩ := Field.exists_primitive_element M Ks
  let g' : K := g
  have hgsep : IsSeparable M g' := mem_separableClosure_iff.1 g.2
  have hKs : ∀ y : K, y ∈ Ks → y ∈ M⟮g'⟯ := by
    intro y hy
    have h1 : (⟨y, hy⟩ : Ks) ∈ M⟮g⟯ := by rw [hg]; trivial
    have h2 : y ∈ (M⟮g⟯).map Ks.val := ⟨⟨y, hy⟩, h1, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at h2
  let EL : IntermediateField L K := IntermediateField.adjoin L {g'}
  have hall : ∀ x : K, x ∈ EL := by
    intro x
    have hs : IsSeparable EL x := (Algebra.IsSeparable.isSeparable L x).tower_top EL
    let q := ringExpChar M
    have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap M K).injective q
    have : ExpChar Ks q := (algebraMap Ks K).expChar (algebraMap Ks K).injective q
    have : ExpChar EL q := (algebraMap EL K).expChar (algebraMap EL K).injective q
    have hpi : IsPurelyInseparable Ks K := separableClosure.isPurelyInseparable M K
    obtain ⟨n, hn⟩ := (isPurelyInseparable_iff_pow_mem Ks q).1 hpi x
    have hmem : x ^ q ^ n ∈ EL := by
      obtain ⟨z, hz⟩ := hn
      have hz' : x ^ q ^ n ∈ Ks := by rw [← hz]; exact z.2
      have h3 := hKs _ hz'
      have h4 : M⟮g'⟯ ≤ EL.restrictScalars M := by
        rw [adjoin_simple_le_iff]
        exact mem_adjoin_simple_self L g'
      exact h4 h3
    have hp : x ∈ perfectClosure EL K :=
      (mem_perfectClosure_iff_pow_mem q).2 ⟨n, ⟨⟨_, hmem⟩, rfl⟩⟩
    have hsc : x ∈ separableClosure EL K := mem_separableClosure_iff.2 hs
    have hbot : x ∈ (⊥ : IntermediateField EL K) := by
      rw [← separableClosure_inf_perfectClosure]; exact ⟨hsc, hp⟩
    obtain ⟨y, hy⟩ := mem_bot.1 hbot
    rw [← hy]; exact y.2
  -- every element of EL lies in M⟮a', g'⟯
  have hLin : ∀ l : L, algebraMap L K l ∈ M⟮a', g'⟯ := by
    intro l
    have h1 : l ∈ M⟮a⟯ := by rw [ha]; trivial
    let φ := IsScalarTower.toAlgHom M L K
    have h2 : φ l ∈ (M⟮a⟯).map φ := ⟨l, h1, rfl⟩
    rw [adjoin_map, Set.image_singleton] at h2
    have h3 : M⟮φ a⟯ ≤ M⟮a', g'⟯ := by
      rw [adjoin_simple_le_iff]; exact subset_adjoin M _ (Set.mem_insert _ _)
    exact h3 h2
  have hg'int : IsIntegral L g' := Algebra.IsIntegral.isIntegral g'
  have htop : M⟮a', g'⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (IntermediateField.adjoin L {g'}).toSubalgebra := hall x
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hg'int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    show Polynomial.aeval g' p ∈ _
    rw [Polynomial.aeval_eq_sum_range]
    have hg'm : g' ∈ M⟮a', g'⟯ := subset_adjoin M _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine sum_mem (fun i _ => ?_)
    rw [Algebra.smul_def]
    exact mul_mem (hLin (p.coeff i)) (pow_mem hg'm i)
  have hai : IsIntegral M a' := Algebra.IsIntegral.isIntegral a'
  obtain ⟨γ, hγ⟩ := mo371269_aux a' g' hai hgsep
  exact ⟨γ, hγ ▸ htop⟩
