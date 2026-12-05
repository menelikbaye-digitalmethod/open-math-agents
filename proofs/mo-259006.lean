import OMAStatements.S_mo_259006

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_259006.main := by
  intro G _ _ _ α hdet B hB hirr
  classical
  have hmonic : B.charpoly.Monic := Matrix.charpoly_monic B
  have hp0 : B.charpoly ≠ 0 := hmonic.ne_zero
  have hu : IsUnit (OMA.S_mo_259006.groupMat α).det := isUnit_iff_ne_zero.2 hdet
  -- the characteristic polynomial over C
  have hpC : B.charpoly.map (algebraMap ℚ ℂ) = ∏ g, (X - C (α g)) := by
    rw [← Matrix.charpoly_map, hB]
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hu
    rw [← hU, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]
  have hsep : B.charpoly.Separable := hirr.separable
  have hαinj : Function.Injective α := by
    have := hsep.map (f := algebraMap ℚ ℂ)
    rw [hpC] at this
    exact Polynomial.separable_prod_X_sub_C_iff.1 this
  -- splitting field and its embedding
  have hsplC : (B.charpoly.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let ι : B.charpoly.SplittingField →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift B.charpoly hsplC
  have hpK : (B.charpoly.map (algebraMap ℚ B.charpoly.SplittingField)).Splits :=
    SplittingField.splits B.charpoly
  have hpK0 : B.charpoly.map (algebraMap ℚ B.charpoly.SplittingField) ≠ 0 :=
    Polynomial.map_ne_zero hp0
  have hmapι : (B.charpoly.map (algebraMap ℚ B.charpoly.SplittingField)).map (ι : _ →+* ℂ)
      = B.charpoly.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]; congr 1; exact ι.comp_algebraMap
  have hroot : ∀ g, ((B.charpoly.map (algebraMap ℚ B.charpoly.SplittingField)).map
      (ι : _ →+* ℂ)).IsRoot (α g) := by
    intro g
    rw [hmapι, hpC]
    simp only [IsRoot.def, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (sub_self _)
  choose β hβ using fun g => RingHom.mem_range.1 (hpK.mem_range_of_isRoot hpK0 (hroot g))
  have hβ' : ∀ g, ι (β g) = α g := fun g => hβ g
  let N : Matrix G G B.charpoly.SplittingField := Matrix.of fun k i => β (i⁻¹ * k)
  have hιinj : Function.Injective ι := fun a b hab => (ι : _ →+* ℂ).injective hab
  have hβinj : Function.Injective β := by
    intro a b hab
    apply hαinj
    rw [← hβ', ← hβ', hab]
  -- matrix identity over C
  have hBMC : B.map (algebraMap ℚ ℂ) * OMA.S_mo_259006.groupMat α
      = OMA.S_mo_259006.groupMat α * Matrix.diagonal α := by
    rw [hB, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hEK : ∀ k i : G, ∑ l, algebraMap ℚ B.charpoly.SplittingField (B k l) * β (i⁻¹ * l)
      = β (i⁻¹ * k) * β i := by
    intro k i
    apply hιinj
    have := congrFun (congrFun hBMC k) i
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
    simp only [Matrix.map_apply, OMA.S_mo_259006.groupMat, Matrix.of_apply] at this
    simp only [map_sum, map_mul, AlgHom.commutes, hβ']
    exact this
  have hMeq : OMA.S_mo_259006.groupMat α
      = (ι : _ →+* ℂ).mapMatrix N := by
    ext k i
    simp [OMA.S_mo_259006.groupMat, N, hβ']
  have hdetK : (N).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hMeq, ← RingHom.map_det, h0, map_zero]
  have huK : IsUnit (N).det := isUnit_iff_ne_zero.2 hdetK
  -- roots
  have hrootK : ∀ r : B.charpoly.SplittingField, aeval r B.charpoly = 0 ↔ ∃ h, r = β h := by
    intro r
    constructor
    · intro hr
      have h1 : aeval (ι r) B.charpoly = 0 := by
        rw [Polynomial.aeval_algHom_apply, hr, map_zero]
      rw [← Polynomial.eval_map_algebraMap, hpC] at h1
      simp only [eval_prod, eval_sub, eval_X, eval_C] at h1
      obtain ⟨g, -, hg⟩ := Finset.prod_eq_zero_iff.1 h1
      refine ⟨g, hιinj ?_⟩
      rw [hβ']
      exact sub_eq_zero.1 hg
    · rintro ⟨h, rfl⟩
      apply hιinj
      rw [← Polynomial.aeval_algHom_apply, map_zero, hβ', ← Polynomial.eval_map_algebraMap, hpC]
      simp only [eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ h) (sub_self _)
  -- one-dimensional eigenspaces
  have hBN : B.map (algebraMap ℚ B.charpoly.SplittingField) * N
      = N * Matrix.diagonal β := by
    ext k i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [Matrix.map_apply, N, Matrix.of_apply]
    exact hEK k i
  have heig : ∀ (h : G) (v : G → B.charpoly.SplittingField),
      (∀ k, ∑ l, algebraMap ℚ B.charpoly.SplittingField (B k l) * v l = v k * β h) →
      ∃ c, ∀ k, v k = c * β (h⁻¹ * k) := by
    intro h v hv
    set BK := B.map (algebraMap ℚ B.charpoly.SplittingField) with hBK
    have hv' : BK.mulVec v = β h • v := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hBK, Matrix.map_apply]
      rw [hv k, mul_comm]
    set u := N⁻¹.mulVec v with hu_def
    have hNu : N.mulVec u = v := by
      rw [hu_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huK, Matrix.one_mulVec]
    have hNinj : ∀ x y : G → B.charpoly.SplittingField, N.mulVec x = N.mulVec y → x = y := by
      intro x y hxy
      have := congrArg (fun z => N⁻¹.mulVec z) hxy
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huK, Matrix.one_mulVec] using this
    have hdu : (Matrix.diagonal β).mulVec u = β h • u := by
      apply hNinj
      rw [Matrix.mulVec_mulVec, ← hBN, ← Matrix.mulVec_mulVec, hNu, hv', Matrix.mulVec_smul, hNu]
    have hu0 : ∀ j, j ≠ h → u j = 0 := by
      intro j hj
      have := congrFun hdu j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
      have hne : β j - β h ≠ 0 := sub_ne_zero.2 (fun e => hj (hβinj e))
      have : (β j - β h) * u j = 0 := by rw [sub_mul, this, sub_self]
      exact (mul_eq_zero.1 this).resolve_left hne
    refine ⟨u h, fun k => ?_⟩
    rw [← hNu]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single h (fun j _ hj => by rw [hu0 j hj, mul_zero])
      (fun hh => absurd (Finset.mem_univ h) hh)]
    simp only [N, Matrix.of_apply]
    ring
  -- some nonzero coordinate
  have hm0 : ∃ m0, β m0 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    apply hdetK
    have : N = 0 := by
      ext k i
      simp [N, hcon]
    rw [this, Matrix.det_zero]
  obtain ⟨m0, hm0⟩ := hm0
  -- the key step
  have key : ∀ σ : B.charpoly.Gal, ∃ h : G, ∀ i, σ (β i) = β (i * h) := by
    intro σ
    have hr : aeval (σ (β 1)) B.charpoly = 0 := by
      rw [Polynomial.aeval_algHom_apply, (hrootK _).2 ⟨1, rfl⟩, map_zero]
    obtain ⟨h, hh⟩ := (hrootK _).1 hr
    have hσE : ∀ k i, ∑ l, algebraMap ℚ B.charpoly.SplittingField (B k l) * σ (β (i⁻¹ * l))
        = σ (β (i⁻¹ * k)) * σ (β i) := by
      intro k i
      have hσc : ∀ q : ℚ, σ (algebraMap ℚ B.charpoly.SplittingField q)
          = algebraMap ℚ B.charpoly.SplittingField q := fun q => σ.commutes q
      have := congrArg σ (hEK k i)
      simpa only [map_sum, map_mul, hσc] using this
    obtain ⟨c, hc⟩ := heig h (fun l => σ (β l)) (by
      intro k
      have := hσE k 1
      simpa only [inv_one, one_mul, hh] using this)
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hm0
      have := hc m0
      simpa using this
    refine ⟨h, fun i => ?_⟩
    have h1 := hσE (i * (h * m0)) i
    have h2 := hEK (i * (h * m0)) (i * h)
    simp only [hc, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h1 h2
    have h3 : c * (β m0 * (c * β (h⁻¹ * i))) = c * (β m0 * β (i * h)) := by
      rw [← h1, ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    rw [hc i]
    exact mul_left_cancel₀ hm0 (mul_left_cancel₀ hc0 h3)
  choose Φ hΦ using key
  have hΦmul : ∀ σ τ, Φ (σ * τ) = Φ τ * Φ σ := by
    intro σ τ
    apply hβinj
    have h1 := hΦ (σ * τ) 1
    rw [show (σ * τ) (β 1) = σ (τ (β 1)) from rfl, hΦ τ 1, hΦ σ, one_mul] at h1
    rw [h1, one_mul]
  have hΦone : Φ 1 = 1 := by
    apply hβinj
    have h1 := hΦ 1 1
    rw [show (1 : B.charpoly.Gal) (β 1) = β 1 from rfl, one_mul] at h1
    exact h1.symm
  have hΦinj : Function.Injective Φ := by
    intro σ τ hστ
    apply Polynomial.Gal.ext
    intro x hx
    obtain ⟨h, rfl⟩ := (hrootK x).1 (Polynomial.mem_rootSet.1 hx).2
    rw [hΦ σ, hΦ τ, hστ]
  let Ψ : B.charpoly.Gal →* G :=
    { toFun := fun σ => (Φ σ)⁻¹
      map_one' := by simp only [hΦone, inv_one]
      map_mul' := fun σ τ => by simp only [hΦmul, mul_inv_rev] }
  have hΨinj : Function.Injective Ψ := fun σ τ h => hΦinj (inv_injective h)
  have hcard : Nat.card G ≤ Nat.card B.charpoly.Gal := by
    rw [Polynomial.Gal.card_of_separable hsep, Nat.card_eq_fintype_card,
      ← Matrix.charpoly_natDegree_eq_dim B]
    have hmin := minpoly.eq_of_irreducible_of_monic hirr ((hrootK (β 1)).2 ⟨1, rfl⟩) hmonic
    calc B.charpoly.natDegree = (minpoly ℚ (β 1)).natDegree := congrArg Polynomial.natDegree hmin
      _ ≤ _ := minpoly.natDegree_le _
  exact ⟨MulEquiv.ofBijective Ψ (hΨinj.bijective_of_nat_card_le hcard)⟩
