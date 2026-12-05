import OMAStatements.S_mo_317137

open Polynomial OMA.S_mo_317137

/-- The quartic double cover is the degree-two, four-branch-point case of the
eigenspace obstruction in Sasha's answer (https://mathoverflow.net/a/317184). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317137.main) := by
  classical
  intro claim
  let P : Polynomial ℂ := X ^ 4 - C 1
  let K := RatFunc ℂ
  let i := algebraMap (Polynomial ℂ) K
  let a := i P
  have hdeg : P.natDegree = 4 := natDegree_X_pow_sub_C
  have hP : P ≠ 0 := fun h => by simp [h] at hdeg
  have ha : a ≠ 0 := RatFunc.algebraMap_ne_zero hP
  have hsep : P.Separable := separable_X_pow_sub_C 1 (by norm_num) one_ne_zero
  -- Multiplying P by a rational square preserves the odd orders at its four roots.
  have degree_bound (r : K) (q : Polynomial ℂ) (hq : q ≠ 0)
      (heq : r ^ 2 * a = i q) : 4 ≤ q.natDegree := by
    have hr : r ≠ 0 := by
      intro hr
      have hiq : i q ≠ 0 := RatFunc.algebraMap_ne_zero hq
      exact hiq (by simpa only [hr, zero_pow (by decide : 2 ≠ 0), zero_mul] using heq.symm)
    have hn := RatFunc.num_ne_zero hr
    have hd := RatFunc.denom_ne_zero r
    have hpoly : r.num ^ 2 * P = q * r.denom ^ 2 := by
      apply RatFunc.algebraMap_injective ℂ
      change i (r.num ^ 2 * P) = i (q * r.denom ^ 2)
      simp only [map_mul, map_pow]
      change r ^ 2 * i P = i q at heq
      rw [← RatFunc.num_div_denom r, div_pow] at heq
      have hden : i r.denom ≠ 0 := RatFunc.algebraMap_ne_zero hd
      change (i r.num) ^ 2 / (i r.denom) ^ 2 * i P = i q at heq
      rw [div_mul_eq_mul_div] at heq
      exact (div_eq_iff (pow_ne_zero 2 hden)).mp heq
    have hroots : P.roots ≤ q.roots := by
      apply Multiset.le_iff_count.mpr
      intro z
      simp only [count_roots]
      have hm := congrArg (rootMultiplicity z) hpoly
      simp only [pow_two, rootMultiplicity_mul (mul_ne_zero hn hn),
        rootMultiplicity_mul (mul_ne_zero hd hd),
        rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hn hn) hP),
        rootMultiplicity_mul (mul_ne_zero hq (mul_ne_zero hd hd))] at hm
      have := rootMultiplicity_le_one_of_separable hsep z
      omega
    simpa only [IsAlgClosed.card_roots_eq_natDegree, hdeg] using Multiset.card_le_card hroots
  have hirr : Irreducible (X ^ 2 - C a) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact ha (by simpa using hb.symm)
    have h := degree_bound b⁻¹ 1 one_ne_zero (by rw [← hb, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hb0), map_one])
    simp at h
  have hinfty : (2 : ℤ) ∣ a.intDegree := by
    change (2 : ℤ) ∣ (algebraMap (Polynomial ℂ) (RatFunc ℂ) P).intDegree
    rw [RatFunc.intDegree_polynomial, hdeg]
    decide
  obtain ⟨f, hchar, q, hq, hpow⟩ := claim 2 a (by decide) ha hirr hinfty ⟨1, by decide⟩
  let : Fact (Irreducible (X ^ 2 - C a)) := ⟨hirr⟩
  let L := CoverField 2 a
  let y : L := AdjoinRoot.root (X ^ 2 - C a)
  let j := algebraMap K L
  have hy : y ^ 2 = j a := root_X_pow_sub_C_pow 2 a
  have hy0 : y ≠ 0 := root_X_pow_sub_C_ne_zero (by decide : 1 < 2) a
  have hζ : (primitiveRoots 2 K).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  let : IsSplittingField K L (X ^ 2 - C a) := isSplittingField_AdjoinRoot_X_pow_sub_C hζ hirr
  let : IsGalois K L := isGalois_of_isSplittingField_X_pow_sub_C hζ hirr L
  -- The quotient of the two sign eigenfunctions f and y is fixed by the deck group.
  have hfixed : f / y ∈ Set.range j := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := L) (f / y)).mpr (fun σ => ?_)
    obtain ⟨ζ, rfl⟩ := (autAdjoinRootXPowSubCEquiv hζ hirr).surjective σ
    change autAdjoinRootXPowSubC 2 a ζ (f / y) = f / y
    rw [map_div₀, hchar, autAdjoinRootXPowSubC_root]
    change (ζ.val.val ^ 1 • f) / (ζ.val.val • y) = f / y
    rw [pow_one, Algebra.smul_def, Algebra.smul_def]
    exact mul_div_mul_left _ _ ((map_ne_zero j).mpr ζ.val.ne_zero)
  obtain ⟨r, hr⟩ := hfixed
  have hf : f = j r * y := ((eq_div_iff hy0).mp hr).symm
  have heq : r ^ 2 * a = i q := by
    apply j.injective
    rw [map_mul, map_pow, ← hy, ← mul_pow, ← hf]
    exact hpow
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have := degree_bound r q hq0 heq
  omega
