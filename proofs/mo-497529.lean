import OMAStatements.S_mo_497529

open scoped Pointwise
open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_497529.main := by
  classical
  intro G _ _ H n ρ χ f _ hf heig T g c
  let _ := H.fintypeQuotientOfFiniteIndex
  let R := MvPolynomial (Fin n) ℂ
  let s (q : G ⧸ H) : G := T.2.leftQuotientEquiv q
  let s' (q : G ⧸ H) : G := (g • T).2.leftQuotientEquiv q
  let p := (MulAction.toPerm g : Equiv.Perm (G ⧸ H)).symm
  let a (q : G ⧸ H) : H :=
    ⟨(s q)⁻¹ * s' q, QuotientGroup.leftRel_apply.mp <| Quotient.exact'
      ((T.2.leftQuotientEquiv.symm_apply_apply q).trans
        ((g • T).2.leftQuotientEquiv.symm_apply_apply q).symm)⟩
  let fRep (q : G ⧸ H) : R := ρ (MulOpposite.op (s q)⁻¹) f
  let F : R := ∏ q, fRep q
  change ρ (MulOpposite.op g) F = (c : ℂ) • F ↔ c = MonoidHom.transfer χ g
  have htrans : MonoidHom.transfer χ g = ∏ q, χ (a q) := by
    rw [MonoidHom.transfer_def χ T g]
    rfl
  have hprod : F ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q _ hzero => hf ?_
    exact (ρ (MulOpposite.op (s q)⁻¹)).injective (hzero.trans (map_zero _).symm)
  have hrep (q : G ⧸ H) : (s q)⁻¹ * g = (a q : G) * (s (p q))⁻¹ := by
    have hs' : s' q = g * s (p q) := by
      simpa only [s', s, p, MulAction.toPerm_symm_apply, smul_eq_mul] using
        Subgroup.smul_apply_eq_smul_apply_inv_smul g T q
    change (s q)⁻¹ * g = ((s q)⁻¹ * s' q) * (s (p q))⁻¹
    rw [hs']
    simp [mul_assoc]
  have haction (x y : G) (r : R) :
      ρ (MulOpposite.op y) (ρ (MulOpposite.op x) r) = ρ (MulOpposite.op (x * y)) r := by
    rw [MulOpposite.op_mul, map_mul]
    rfl
  have hfactor (q : G ⧸ H) :
      ρ (MulOpposite.op g) (fRep q) =
        algebraMap ℂ R (χ (a q) : ℂ) * fRep (p q) := by
    change ρ (MulOpposite.op g) (ρ (MulOpposite.op (s q)⁻¹) f) =
      algebraMap ℂ R (χ (a q) : ℂ) * ρ (MulOpposite.op (s (p q))⁻¹) f
    rw [haction, hrep, ← haction, heig, Algebra.smul_def, map_mul]
    rw [AlgEquiv.commutes]
  have hF :
      ρ (MulOpposite.op g) F = ((MonoidHom.transfer χ g : ℂˣ) : ℂ) • F := by
    change ρ (MulOpposite.op g) (∏ q, fRep q) =
      ((MonoidHom.transfer χ g : ℂˣ) : ℂ) • (∏ q, fRep q)
    have hreindex : (∏ q, fRep (p q)) = ∏ q, fRep q :=
      Fintype.prod_equiv p _ _ fun _ => rfl
    calc
      _ = ∏ q, ρ (MulOpposite.op g) (fRep q) := map_prod _ _ _
      _ = ∏ q, algebraMap ℂ R (χ (a q) : ℂ) * fRep (p q) :=
        Finset.prod_congr rfl fun q _ => hfactor q
      _ = ((MonoidHom.transfer χ g : ℂˣ) : ℂ) • (∏ q, fRep q) := by
        rw [Finset.prod_mul_distrib, hreindex, htrans]
        change (∏ q, ((algebraMap ℂ R).toMonoidHom.comp (Units.coeHom ℂ)) (χ (a q))) * (∏ q, fRep q) = _
        rw [← map_prod, Algebra.smul_def]
        rfl
  constructor
  · intro hc
    apply Units.ext
    exact smul_left_injective ℂ hprod (hc.symm.trans hF)
  · rintro rfl
    exact hF
