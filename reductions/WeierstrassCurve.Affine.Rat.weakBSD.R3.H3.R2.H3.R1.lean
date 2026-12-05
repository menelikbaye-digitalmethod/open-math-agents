import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2

/-! For the Heegner-field rank bound, isolate the rank-zero and rank-one rational
cases of the Gross–Zagier–Kolyvagin theorem. The point arithmetic is proved here.

The coordinate-change and trace/antitrace lemmas are adapted from the
Apache-2.0 proof in lefttosolve2/open-math-agents PR #143719
(46f352b3075138397c179bcf00fe340d8fe0f565). This adaptation includes a quadratic term
in the completed-square model and compares cardinal ranks directly. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1

open WeierstrassCurve WeierstrassCurve.Affine

section VariableChangeEquiv

variable {F : Type*} [Field F]

lemma vc_equation_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  have hrel :
      (((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
          W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆)) =
      (C.u : F) ^ 6 *
        (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
          (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  change _ = 0 ↔ _ = 0
  rw [hrel, mul_eq_zero, or_iff_right hu6]

lemma vc_nonsingular_iff (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Nonsingular x y := by
  have : (C • W).IsElliptic := inferInstance
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular]
  exact vc_equation_iff W C x y

lemma vc_negY (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
    (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  change -((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
      W.a₁ * ((C.u : F) ^ 2 * x + C.r) - W.a₃ =
    (C.u : F) ^ 3 * (-y - (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x -
      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) +
      (C.u : F) ^ 2 * C.s * x + C.t
  field_simp
  ring

lemma vc_slope [DecidableEq F] (W : WeierstrassCurve F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
      ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) =
    (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t ≠
        W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [vc_negY]
      intro heq
      apply hy
      have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    have hden : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden_rel :
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) -
          W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
        (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      rw [vc_negY]; ring
    have hnum_rel :
        (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
          C.s * ((C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁)) := by
      simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [hden_rel]
    change (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) / _ = _
    rw [hnum_rel]
    field_simp
  · have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro heq
      apply hx
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) ≠ 0 := sub_ne_zero.mpr hx'
    field_simp
    ring

lemma vc_addX (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, variableChange_def, Units.val_inv_eq_inv_val]
  change ((C.u : F) * ℓ + C.s) ^ 2 + W.a₁ * ((C.u : F) * ℓ + C.s) - W.a₂ -
      ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) =
    (C.u : F) ^ 2 * (ℓ ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ℓ -
      (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - x₁ - x₂) + C.r
  field_simp
  ring

lemma vc_addY (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ +
      (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
  rw [vc_addX]
  have hneg :
      ((C.u : F) * ℓ + C.s) * (((C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r) -
        ((C.u : F) ^ 2 * x₁ + C.r)) +
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
      (C.u : F) ^ 3 * (ℓ * ((C • W).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) +
        (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by ring
  rw [hneg, vc_negY]

lemma exists_variableChangeAddEquiv [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point,
      ∀ x y (h : (C • W).toAffine.Nonsingular x y),
        ∃ h' : W.toAffine.Nonsingular ((C.u : F)^2*x + C.r)
          ((C.u : F)^3*y + (C.u : F)^2*C.s*x + C.t),
          e (Point.some x y h) = Point.some _ _ h' := by
  let e : (C • W).toAffine.Point ≃+ W.toAffine.Point := {
    toFun P := match P with
      | 0 => 0
      | Point.some x y h =>
        Point.some ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          ((vc_nonsingular_iff W C x y).mpr h)
    invFun Q := match Q with
      | 0 => 0
      | Point.some x y h =>
        Point.some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
          ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
          ((vc_nonsingular_iff W C _ _).mp (by
            have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have hx : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.r = x := by
              field_simp; ring
            have hy : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
                (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.t = y := by
              field_simp; ring
            rw [hx, hy]
            exact h))
    left_inv P := by
      cases P with
      | zero => rfl
      | some x y h =>
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        simp only [Point.some.injEq]
        constructor <;> (field_simp; ring)
    right_inv Q := by
      cases Q with
      | zero => rfl
      | some x y h =>
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        simp only [Point.some.injEq]
        constructor <;> (field_simp; ring)
    map_add' P Q := by
      cases P with
      | zero =>
        change _ = 0 + _
        rw [zero_add]; rfl
      | some x₁ y₁ h₁ =>
        cases Q with
        | zero =>
          change _ = _ + 0
          rw [add_zero]; rfl
        | some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
          · rw [Point.add_of_Y_eq hxy.1 hxy.2]
            have hx' : (C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r := by rw [hxy.1]
            have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
                W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                  ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) := by
              rw [vc_negY, hxy.1, hxy.2]
            exact (Point.add_of_Y_eq hx' hy').symm
          · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have hxy' : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
                (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
                  W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                    ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
              rintro ⟨hx', hy'⟩
              apply hxy
              have hx : x₁ = x₂ := by
                have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination hx'
                exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
              refine ⟨hx, ?_⟩
              rw [vc_negY, hx] at hy'
              have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₂ y₂) = 0 := by
                linear_combination hy'
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
            rw [Point.add_some hxy]
            dsimp only
            rw [Point.add_some hxy']
            simp only [Point.some.injEq]
            rw [vc_slope W C h₁.1 h₂.1 hxy]
            exact ⟨(vc_addX W C x₁ x₂ _).symm, (vc_addY W C x₁ x₂ y₁ _).symm⟩
  }
  exact ⟨e, fun _ _ h => ⟨(vc_nonsingular_iff W C _ _).mpr h, rfl⟩⟩

lemma exists_eqPointAddEquiv [DecidableEq F] {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    ∃ e : W₁.toAffine.Point ≃+ W₂.toAffine.Point,
      ∀ x y (ha : W₁.toAffine.Nonsingular x y) (hb : W₂.toAffine.Nonsingular x y),
        e (Point.some x y ha) = Point.some x y hb := by
  subst h
  exact ⟨AddEquiv.refl _, fun _ _ _ _ => rfl⟩

end VariableChangeEquiv

section GaloisInvolution

lemma exists_galois_involution {K F : Type*} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [IsGalois K F]
    (hdeg : Module.finrank K F = 2) {d : K} (hd : ¬IsSquare d) {t : F}
    (ht2 : t ^ 2 = algebraMap K F d) :
    ∃ σ : F ≃ₐ[K] F, (∀ x, σ (σ x) = x) ∧ σ t = -t ∧
      (∀ x : F, σ x = x ↔ x ∈ Set.range (algebraMap K F)) := by
  classical
  have hcard : Nat.card (F ≃ₐ[K] F) = 2 := by
    rw [IsGalois.card_aut_eq_finrank K F, hdeg]
  have : Finite (F ≃ₐ[K] F) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite (F ≃ₐ[K] F)
  have hfcard : Fintype.card (F ≃ₐ[K] F) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hne_triv : ∃ σ : F ≃ₐ[K] F, σ ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton (F ≃ₐ[K] F) := ⟨fun a b => by rw [h a, h b]⟩
    have := (Fintype.card_le_one_iff_subsingleton (α := F ≃ₐ[K] F)).mpr hsub
    omega
  obtain ⟨σ, hσne⟩ := hne_triv
  have hall : ∀ f : F ≃ₐ[K] F, f = 1 ∨ f = σ := by
    let pair : Finset (F ≃ₐ[K] F) := {1, σ}
    have hpair : pair.card = 2 := Finset.card_pair hσne.symm
    have huniv : pair = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hpair, hfcard])
    intro f
    have hf : f ∈ pair := by rw [huniv]; exact Finset.mem_univ f
    simpa [pair] using hf
  have hσ2 : σ * σ = 1 := by
    rcases hall (σ * σ) with h | h
    · exact h
    · exfalso
      exact hσne (mul_left_cancel (a := σ) (h.trans (mul_one σ).symm))
  have hinv : ∀ x : F, σ (σ x) = x := fun x => by
    change (σ * σ) x = x
    rw [hσ2]
    rfl
  have hfix : ∀ x : F, σ x = x ↔ x ∈ Set.range (algebraMap K F) := by
    intro x
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro hx f
      rcases hall f with rfl | rfl
      · rfl
      · exact hx
    · intro hx
      exact hx σ
  have hσt : σ t = -t := by
    have hsq : (σ t) ^ 2 = t ^ 2 := by
      rw [← map_pow, ht2, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso
      obtain ⟨s, hs⟩ := (hfix t).mp h
      apply hd
      refine ⟨s, ?_⟩
      apply (algebraMap K F).injective
      rw [map_mul, hs, ← sq, ht2]
    · exact h
  exact ⟨σ, hinv, hσt, hfix⟩

end GaloisInvolution

section RankLemma

universe u

lemma rank_le_of_ker_two_torsion {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (Φ : M →ₗ[ℤ] N) (hker : ∀ x : M, Φ x = 0 → (2 : ℤ) • x = 0) :
    Module.rank ℤ M ≤ Module.rank ℤ N := by
  rw [Module.rank_def]
  refine ciSup_le fun ⟨s, hs⟩ => ?_
  have hs' : LinearIndependent ℤ (fun x : s => (x : M)) := hs
  have hli : LinearIndependent ℤ (fun x : s => Φ (x : M)) := by
    rw [linearIndependent_iff'] at hs' ⊢
    intro t g hg i hi
    have hΦ0 : Φ (∑ j ∈ t, g j • (j : M)) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using hg
    have h2 : (2 : ℤ) • (∑ j ∈ t, g j • (j : M)) = 0 := hker _ hΦ0
    have h2' : ∑ j ∈ t, ((2 : ℤ) * g j) • (j : M) = 0 := by
      rw [Finset.smul_sum] at h2
      simpa only [smul_smul] using h2
    have hgi : (2 : ℤ) * g i = 0 := hs' t (fun j => 2 * g j) h2' i hi
    omega
  exact hli.cardinal_le_rank

lemma rank_prod_int {M N : Type u} [AddCommGroup M] [AddCommGroup N] :
    Module.rank ℤ (M × N) = Module.rank ℤ M + Module.rank ℤ N := by
  let K : Submodule ℤ (M × N) := LinearMap.ker (LinearMap.fst ℤ M N)
  have hq : Module.rank ℤ ((M × N) ⧸ K) = Module.rank ℤ M :=
    (LinearMap.quotKerEquivOfSurjective (LinearMap.fst ℤ M N) Prod.fst_surjective).rank_eq
  have hk : Module.rank ℤ K = Module.rank ℤ N := by
    let e : K ≃ₗ[ℤ] N := {
      toFun := fun x => x.1.2
      invFun := fun y => ⟨(0, y), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => by
        have hx : x = 0 := h
        subst hx
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    exact e.rank_eq
  rw [← hq, ← hk]
  exact (rank_quotient_add_rank_of_isDomain K).symm

end RankLemma

lemma quadratic_rank_le {K F : Type} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
    [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    (a b c d : K) (t : F) (hdeg : Module.finrank K F = 2) (hd : ¬IsSquare d)
    (ht : t ≠ 0) (ht2 : t ^ 2 = algebraMap K F d) :
    let A : Affine K := ⟨0,a,0,b,c⟩
    let D : Affine K := ⟨0,d*a,0,d^2*b,d^3*c⟩
    A.IsElliptic → D.IsElliptic →
    Module.rank ℤ (A⁄F).Point ≤ Module.rank ℤ A.Point + Module.rank ℤ D.Point := by
  intro A D hA hD
  have : A.IsElliptic := hA
  have : D.IsElliptic := hD
  have hAF : (A⁄F).IsElliptic := by
    change (A.map (algebraMap K F)).IsElliptic
    infer_instance
  have hDF : (D⁄F).IsElliptic := by
    change (D.map (algebraMap K F)).IsElliptic
    infer_instance
  obtain ⟨eAK, _⟩ := exists_eqPointAddEquiv (W₁ := (A⁄K)) (W₂ := A) A.map_id
  obtain ⟨eDK, _⟩ := exists_eqPointAddEquiv (W₁ := (D⁄K)) (W₂ := D) D.map_id
  rw [← eAK.toIntLinearEquiv.rank_eq, ← eDK.toIntLinearEquiv.rank_eq]
  -- Step 2: nontrivial Galois involution σ on F/K
  obtain ⟨σ, hσ_inv, hσt, hσ_fix⟩ := exists_galois_involution hdeg hd ht2
  -- Step 3: embeddings ι_A, ι_D and Galois action σ_pt on (A⁄F).Point
  let ι_A : (A⁄K).Point →+ (A⁄F).Point := Point.baseChange K F
  have hι_A_inj : Function.Injective ι_A := Point.map_injective (Algebra.ofId K F)
  let σ_pt : (A⁄F).Point →+ (A⁄F).Point := Point.map σ.toAlgHom
  have hσ_pt_inv : ∀ P : (A⁄F).Point, σ_pt (σ_pt P) = P := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [σ_pt, Point.map_some, AlgEquiv.coe_toAlgHom, Point.some.injEq]
      exact ⟨hσ_inv x, hσ_inv y⟩
  let C_twist : VariableChange F := ⟨(Units.mk0 t ht)⁻¹, 0, 0, 0⟩
  have hCD : C_twist • (A⁄F) = (D⁄F) := by
    ext <;> simp [variableChange_def, C_twist, A, D, WeierstrassCurve.baseChange, ← ht2] <;> left <;> ring
  obtain ⟨eV, heV⟩ := exists_variableChangeAddEquiv (A⁄F) C_twist
  obtain ⟨eEq, heEq⟩ := exists_eqPointAddEquiv hCD.symm
  let e_twist : (D⁄F).Point ≃+ (A⁄F).Point := eEq.trans eV
  let ι_D : (D⁄K).Point →+ (A⁄F).Point := e_twist.toAddMonoidHom.comp (Point.baseChange K F)
  have hι_D_inj : Function.Injective ι_D :=
    e_twist.injective.comp (Point.map_injective (Algebra.ofId K F))
  -- Step 4: descent for fixed and anti-fixed points
  have hdesc_A : ∀ P : (A⁄F).Point, σ_pt P = P → ∃ R : (A⁄K).Point, ι_A R = P := by
    intro P hP
    cases P with
    | zero => exact ⟨0, map_zero ι_A⟩
    | some x y h =>
      have hxy : σ x = x ∧ σ y = y := by
        simpa only [σ_pt, Point.map_some, AlgEquiv.coe_toAlgHom, Point.some.injEq] using hP
      obtain ⟨x₀, hx₀⟩ := (hσ_fix x).mp hxy.1
      obtain ⟨y₀, hy₀⟩ := (hσ_fix y).mp hxy.2
      have hns : (A⁄K).Nonsingular x₀ y₀ := by
        refine (A.baseChange_nonsingular (Algebra.ofId K F).injective x₀ y₀).mp ?_
        change (A⁄F).Nonsingular (algebraMap K F x₀) (algebraMap K F y₀)
        rw [hx₀, hy₀]
        exact h
      refine ⟨Point.some x₀ y₀ hns, ?_⟩
      simp only [ι_A, Point.baseChange, Point.map_some, Point.some.injEq]
      exact ⟨hx₀, hy₀⟩
  have hdesc_D : ∀ Q : (A⁄F).Point, σ_pt Q = -Q → ∃ S : (D⁄K).Point, ι_D S = Q := by
    intro Q hQ
    cases Q with
    | zero => exact ⟨0, map_zero ι_D⟩
    | some x y h =>
      have hnegY : (A⁄F).negY x y = -y := by
        simp [WeierstrassCurve.Affine.negY, A, WeierstrassCurve.baseChange]
      have hxy : σ x = x ∧ σ y = -y := by
        have hQ' : Point.some (σ x) (σ y) ((A.baseChange_nonsingular σ.toAlgHom.injective x y).mpr h) =
            Point.some x (-y) (by rw [← hnegY]; exact (A⁄F).nonsingular_neg x y |>.mpr h) := by
          simpa only [σ_pt, Point.map_some, AlgEquiv.coe_toAlgHom, Point.neg_some, hnegY] using hQ
        exact Point.some.injEq _ _ _ _ _ _ |>.mp hQ'
      let x' : F := t ^ 2 * x
      let y' : F := t ^ 3 * y
      have hx'_fix : σ x' = x' := by
        dsimp only [x']
        rw [map_mul, map_pow, hσt, hxy.1]
        ring
      have hy'_fix : σ y' = y' := by
        dsimp only [y']
        rw [map_mul, map_pow, hσt, hxy.2]
        ring
      obtain ⟨x₀, hx₀⟩ := (hσ_fix x').mp hx'_fix
      obtain ⟨y₀, hy₀⟩ := (hσ_fix y').mp hy'_fix
      have hns_twist : (C_twist • (A⁄F)).toAffine.Nonsingular x' y' := by
        refine (vc_nonsingular_iff (A⁄F) C_twist x' y').mp ?_
        have hx_eq : (C_twist.u : F) ^ 2 * x' + C_twist.r = x := by
          simp only [C_twist, Units.val_inv_eq_inv_val, Units.val_mk0, add_zero, x']
          field_simp
        have hy_eq : (C_twist.u : F) ^ 3 * y' + (C_twist.u : F) ^ 2 * C_twist.s * x' + C_twist.t = y := by
          simp only [C_twist, Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, zero_mul, add_zero, y']
          field_simp
        rw [hx_eq, hy_eq]
        exact h
      have hns_DF : (D⁄F).Nonsingular x' y' := by
        rwa [← hCD]
      have hns_D : (D⁄K).Nonsingular x₀ y₀ := by
        refine (D.baseChange_nonsingular (Algebra.ofId K F).injective x₀ y₀).mp ?_
        change (D⁄F).Nonsingular (algebraMap K F x₀) (algebraMap K F y₀)
        rw [hx₀, hy₀]
        exact hns_DF
      refine ⟨Point.some x₀ y₀ hns_D, ?_⟩
      have h1 : Point.baseChange K F (Point.some x₀ y₀ hns_D) = Point.some x' y' hns_DF := by
        simp only [Point.baseChange, Point.map_some, Point.some.injEq]
        exact ⟨hx₀, hy₀⟩
      change eV (eEq (Point.baseChange K F (Point.some x₀ y₀ hns_D))) = Point.some x y h
      rw [h1, heEq x' y' hns_DF hns_twist]
      obtain ⟨_, heV'⟩ := heV x' y' hns_twist
      rw [heV']
      simp only [Point.some.injEq, C_twist, Units.val_inv_eq_inv_val, Units.val_mk0,
        mul_zero, zero_mul, add_zero, x', y']
      constructor <;> field_simp
  -- Step 5: Mordell-Weil-free rank/finrank inequality via trace + antitrace
  have hex_A : ∀ P : (A⁄F).Point, ∃ R : (A⁄K).Point, ι_A R = P + σ_pt P := fun P =>
    hdesc_A (P + σ_pt P) (by rw [map_add, hσ_pt_inv, add_comm])
  have hex_D : ∀ P : (A⁄F).Point, ∃ S : (D⁄K).Point, ι_D S = P - σ_pt P := fun P =>
    hdesc_D (P - σ_pt P) (by rw [map_sub, hσ_pt_inv, neg_sub])
  let desc_A : (A⁄F).Point →+ (A⁄K).Point := {
    toFun := fun P => Classical.choose (hex_A P)
    map_zero' := hι_A_inj (by
      rw [Classical.choose_spec (hex_A 0), map_zero, map_zero, add_zero])
    map_add' := fun P Q => hι_A_inj (by
      rw [Classical.choose_spec (hex_A (P + Q)), map_add ι_A,
          Classical.choose_spec (hex_A P), Classical.choose_spec (hex_A Q), map_add σ_pt]
      abel)
  }
  let desc_D : (A⁄F).Point →+ (D⁄K).Point := {
    toFun := fun P => Classical.choose (hex_D P)
    map_zero' := hι_D_inj (by
      rw [Classical.choose_spec (hex_D 0), map_zero, map_zero, sub_zero])
    map_add' := fun P Q => hι_D_inj (by
      rw [Classical.choose_spec (hex_D (P + Q)), map_add ι_D,
          Classical.choose_spec (hex_D P), Classical.choose_spec (hex_D Q), map_add σ_pt]
      abel)
  }
  let Φ : (A⁄F).Point →ₗ[ℤ] (A⁄K).Point × (D⁄K).Point :=
    LinearMap.prod desc_A.toIntLinearMap desc_D.toIntLinearMap
  have hker : ∀ P : (A⁄F).Point, Φ P = 0 → (2 : ℤ) • P = 0 := by
    intro P hP
    have h1 : desc_A P = 0 := congrArg Prod.fst hP
    have h2 : desc_D P = 0 := congrArg Prod.snd hP
    have hsum : P + σ_pt P = 0 := by
      have := Classical.choose_spec (hex_A P)
      change ι_A (desc_A P) = P + σ_pt P at this
      rw [h1, map_zero] at this
      exact this.symm
    have hdiff : P - σ_pt P = 0 := by
      have := Classical.choose_spec (hex_D P)
      change ι_D (desc_D P) = P - σ_pt P at this
      rw [h2, map_zero] at this
      exact this.symm
    have hpp : P + P = 0 := by
      calc P + P = (P + σ_pt P) + (P - σ_pt P) := by abel
        _ = 0 + 0 := by rw [hsum, hdiff]
        _ = 0 := add_zero 0
    rw [two_zsmul]
    exact hpp
  exact (rank_le_of_ker_two_torsion Φ hker).trans_eq rank_prod_int

lemma quadratic_rank_le_rat (E : Affine ℚ) [E.IsElliptic] (d : ℤ) (hd : d < 0)
    (K : Type) [Field K] [NumberField K] [DecidableEq K] (hdeg : Module.finrank ℚ K = 2)
    (r : K) (hr : r ^ 2 = (d : K)) :
    let D : Affine ℚ := ⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩
    D.IsElliptic ∧
      Module.rank ℤ (E⁄K).Point ≤ Module.rank ℤ E.Point + Module.rank ℤ D.Point := by
  intro D
  let C : VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let A : Affine ℚ := ⟨0, E.b₂ / 4, 0, E.b₄ / 2, E.b₆ / 4⟩
  have hCA : C • E = A := by
    ext <;> simp [C, A, variableChange_def, b₂, b₄, b₆] <;> ring
  have hA : A.IsElliptic := hCA ▸ (inferInstance : (C • E).IsElliptic)
  have hD' : D = (⟨0, (d : ℚ) * A.a₂, 0, (d : ℚ)^2 * A.a₄, (d : ℚ)^3 * A.a₆⟩ : Affine ℚ) := by
    ext <;> dsimp [D, A] <;> ring
  have hdQ : (d : ℚ) < 0 := by exact_mod_cast hd
  have hdne : (d : ℚ) ≠ 0 := ne_of_lt hdQ
  have hns : ¬IsSquare (d : ℚ) := by
    rintro ⟨t, ht⟩
    nlinarith [sq_nonneg t]
  have hΔ : D.Δ = (d : ℚ)^6 * A.Δ := by
    rw [hD']
    simp [A, Δ, b₂, b₄, b₆, b₈]
    ring
  have hD : D.IsElliptic := by
    rw [isElliptic_iff, hΔ, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hdne) (isUnit_iff_ne_zero.mp hA.isUnit)
  refine ⟨hD, ?_⟩
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hdeg⟩
  have hr' : r ^ 2 = algebraMap ℚ K (d : ℚ) := by simpa only [map_intCast] using hr
  have hrne : r ≠ 0 := by
    intro h
    exact ((map_ne_zero (algebraMap ℚ K)).mpr hdne) (by simpa [h] using hr'.symm)
  have hAF : C.map (algebraMap ℚ K) • (E⁄K) = A⁄K := by
    change C.map (algebraMap ℚ K) • E.map (algebraMap ℚ K) = A.map (algebraMap ℚ K)
    rw [map_variableChange, hCA]
  have hEF : (E⁄K).IsElliptic := by
    change (E.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  obtain ⟨eC, _⟩ := exists_variableChangeAddEquiv E C
  obtain ⟨eA, _⟩ := exists_eqPointAddEquiv hCA.symm
  obtain ⟨eCF, _⟩ := exists_variableChangeAddEquiv (E⁄K) (C.map (algebraMap ℚ K))
  obtain ⟨eAF, _⟩ := exists_eqPointAddEquiv hAF.symm
  have hRankA := (eA.trans eC).toIntLinearEquiv.rank_eq
  have hRankAF := (eAF.trans eCF).toIntLinearEquiv.rank_eq
  rw [← hRankA, ← hRankAF]
  have h := quadratic_rank_le A.a₂ A.a₄ A.a₆ (d : ℚ) r hdeg hns hrne hr'
  rw [hD']
  exact h hA (hD' ▸ hD)


/-- The algebraic rank vanishes when the rational continuation has order zero. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      Module.rank ℤ E.Point = 0

/-- The algebraic rank is at most one when the rational continuation has order one. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
      Module.rank ℤ E.Point ≤ 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H3 := by
  intro rankZero rankOne E hE d L L₁ hd _ hL h₁ hL₁ h₀ K _ _ _ hdeg ⟨r, hr⟩
  let D : Affine ℚ := ⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩
  obtain ⟨hDE, hRank⟩ := quadratic_rank_le_rat E d hd K hdeg r hr
  let : D.IsElliptic := hDE
  change Module.rank ℤ (E⁄K).Point ≤ Module.rank ℤ E.Point + Module.rank ℤ D.Point at hRank
  rw [rankZero D L₁ hL₁ h₀, add_zero] at hRank
  exact hRank.trans (rankOne E L hL h₁)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1
