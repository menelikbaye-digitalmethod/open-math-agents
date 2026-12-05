import OMAStatements.S_mo_335355

open TrivSqZeroExt
open scoped DualNumber WeierstrassCurve.Projective

namespace OMA.S_mo_335355

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private theorem tangentVector_injective : Function.Injective (tangentVector W) := by
  intro a b hab
  have h : (⟦![inr a, 1, 0]⟧ : WeierstrassCurve.Projective.PointClass R[ε]) =
      ⟦![inr b, 1, 0]⟧ := congrArg (fun p : Lie W => p.val.val) hab
  obtain ⟨u, hu⟩ := Quotient.exact h
  have hY := congrFun hu 1
  change (u : R[ε]) * 1 = 1 at hY
  rw [mul_one] at hY
  have hX := congrFun hu 0
  change (u : R[ε]) * inr b = inr a at hX
  rw [hY, one_mul] at hX
  exact (congrArg snd hX).symm

private theorem tangentVector_surjective : Function.Surjective (tangentVector W) := by
  intro p
  obtain ⟨P, hP, hEq, _⟩ := p.val.property
  have hRed : (⟦fstHom R R R ∘ P⟧ : WeierstrassCurve.Projective.PointClass R) =
      ⟦![0, 1, 0]⟧ := by
    have h : (⟦fstHom R R R ∘ P⟧ : WeierstrassCurve.Projective.PointClass R) =
        (reducePoint W p.val).val :=
      congrArg (mapPointClass (fstHom R R R).toRingHom) hP
    exact h.trans (congrArg (fun q : CurvePoint W => q.val) p.property)
  obtain ⟨u, hu⟩ := Quotient.exact hRed
  have hX := congrFun hu 0
  change (u : R) * 0 = (P 0).fst at hX
  rw [mul_zero] at hX
  have hY := congrFun hu 1
  change (u : R) * 1 = (P 1).fst at hY
  rw [mul_one] at hY
  have hZ := congrFun hu 2
  change (u : R) * 0 = (P 2).fst at hZ
  rw [mul_zero] at hZ
  have hyUnit : IsUnit (P 1) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (hY ▸ u.isUnit)
  let v : R[ε]ˣ := hyUnit.unit
  let Q : Fin 3 → R[ε] := (↑v⁻¹ : R[ε]) • P
  have hQy : Q 1 = 1 := by
    change (↑v⁻¹ : R[ε]) * P 1 = 1
    rw [← hyUnit.unit_spec]
    exact Units.inv_mul v
  let a := (Q 0).snd
  let b := (Q 2).snd
  have hQx : Q 0 = inr a := by
    apply TrivSqZeroExt.ext
    · change (↑v⁻¹ : R[ε]).fst * (P 0).fst = 0
      rw [← hX, mul_zero]
    · rfl
  have hQz : Q 2 = inr b := by
    apply TrivSqZeroExt.ext
    · change (↑v⁻¹ : R[ε]).fst * (P 2).fst = 0
      rw [← hZ, mul_zero]
    · rfl
  have hQeq : (dualCurve W).toProjective.Equation Q :=
    (WeierstrassCurve.Projective.equation_smul P v⁻¹.isUnit).mpr hEq
  rw [WeierstrassCurve.Projective.equation_iff] at hQeq
  have hz : (inr b : R[ε]) = 0 := by
    simpa [hQx, hQy, hQz, pow_succ, mul_assoc, TrivSqZeroExt.inr_mul_inr] using hQeq
  have hvec : Q = ![inr a, 1, 0] := by
    funext i
    fin_cases i
    · exact hQx
    · exact hQy
    · exact hQz.trans hz
  refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
  change (⟦![inr a, 1, 0]⟧ : WeierstrassCurve.Projective.PointClass R[ε]) = p.val.val
  rw [← hvec]
  exact (WeierstrassCurve.Projective.smul_eq P v⁻¹.isUnit).trans hP

private theorem scalePoint_tangentVector (r a : R) :
    scalePoint W r (tangentVector W a).val = (tangentVector W (r * a)).val := by
  apply Subtype.ext
  let f := TrivSqZeroExt.map (r • (LinearMap.id : R →ₗ[R] R))
  change (⟦f.toRingHom ∘ ![inr a, 1, 0]⟧ : WeierstrassCurve.Projective.PointClass R[ε]) =
    ⟦![inr (r * a), 1, 0]⟧
  have hf : f.toRingHom (inr a) = (inr (r * a) : R[ε]) := by
    change TrivSqZeroExt.map (r • (LinearMap.id : R →ₗ[R] R)) (inr a) = _
    simp only [TrivSqZeroExt.map_inr, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  rw [WeierstrassCurve.Projective.comp_fin3, hf, map_one, map_zero]

private theorem actsByScalar_iff (f : PointedAction W) (r : R) :
    ActsByScalar f r ↔ f.onLie (tangentVector W 1) = tangentVector W r := by
  constructor
  · intro h
    apply Subtype.ext
    simpa only [scalePoint_tangentVector, mul_one] using h (tangentVector W 1)
  · intro h p
    obtain ⟨a, rfl⟩ := tangentVector_surjective W p
    have ha : scalePoint W a (tangentVector W 1).val = (tangentVector W a).val := by
      rw [scalePoint_tangentVector, mul_one]
    change f.onDual (tangentVector W a).val = scalePoint W r (tangentVector W a).val
    calc
      f.onDual (tangentVector W a).val =
          scalePoint W a (f.onLie (tangentVector W 1)).val := by
        rw [← ha]
        exact f.commutesScaling _ _
      _ = (tangentVector W (a * r)).val := by rw [h, scalePoint_tangentVector]
      _ = scalePoint W r (tangentVector W a).val := by rw [scalePoint_tangentVector, mul_comm]

private theorem existsUnique_scalar (f : PointedAction W) : ∃! r : R, ActsByScalar f r := by
  obtain ⟨r, hr⟩ := tangentVector_surjective W (f.onLie (tangentVector W 1))
  refine ⟨r, (actsByScalar_iff W f r).mpr hr.symm, ?_⟩
  intro s hs
  exact tangentVector_injective W (((actsByScalar_iff W f s).mp hs).symm.trans hr.symm)

end OMA.S_mo_335355

open OMA.S_mo_335355

theorem OMA.solution : type_of% @OMA.S_mo_335355.main := by
  constructor
  · intro R _ W
    exact ⟨⟨tangentVector_injective W, tangentVector_surjective W⟩, existsUnique_scalar W⟩
  · intro A _ μ _ n hn E hE E₁ Eₙ Endₙ Sₙ action normalized δ deltaTilde
    ext φ
    change (∃ h : φ ∈ Sₙ, ActsByScalar (normalized ⟨φ, h⟩) _ ∧
      ActsByScalar (action ⟨φ, h⟩) _) ↔ _
    simp only [actsByScalar_iff]
    rfl
