import OMAStatements.S_mo_232332

namespace NodalGluing

open OMA.S_mo_232332 Polynomial

noncomputable def branchPoint (k : Type*) [Field k] : gluedRing k →+* k :=
  (evalRingHom 1).comp ((RingHom.fst _ _).comp (gluedRing k).val.toRingHom)

theorem not_etale (k : Type*) [Field k] (hk : (2 : k) ≠ 0) :
    ¬ Algebra.Etale (nodeRing k) (gluedRing k) := by
  intro h
  let : Algebra.FormallyUnramified (nodeRing k) (gluedRing k) :=
    (Algebra.Etale.iff_formallyUnramified_and_smooth.mp h).1
  let : Algebra (gluedRing k) k := (branchPoint k).toAlgebra
  let : Algebra (nodeRing k) k := ((branchPoint k).comp (pullback k)).toAlgebra
  let : IsScalarTower (nodeRing k) (gluedRing k) k :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D : Derivation (nodeRing k) (gluedRing k) k := {
    toFun := fun p => p.val.1.derivative.eval 1 - p.val.2.derivative.eval 1
    map_add' := by
      intro p q
      change ((p.val.1 + q.val.1).derivative).eval 1 -
        ((p.val.2 + q.val.2).derivative).eval 1 = _
      simp only [map_add, eval_add]
      ring
    map_smul' := by
      intro r p
      change ((r.val * p.val.1).derivative).eval 1 -
        ((r.val * p.val.2).derivative).eval 1 =
          r.val.eval 1 * (p.val.1.derivative.eval 1 - p.val.2.derivative.eval 1)
      have hp : p.val.1.eval 1 = p.val.2.eval 1 := p.property.1
      simp only [derivative_mul, eval_add, eval_mul]
      rw [hp]
      ring
    map_one_eq_zero' := by
      change (1 : Polynomial k).derivative.eval 1 - (1 : Polynomial k).derivative.eval 1 = 0
      exact sub_self _
    leibniz' := by
      intro p q
      change ((p.val.1 * q.val.1).derivative).eval 1 -
        ((p.val.2 * q.val.2).derivative).eval 1 =
          p.val.1.eval 1 * (q.val.1.derivative.eval 1 - q.val.2.derivative.eval 1) +
          q.val.1.eval 1 * (p.val.1.derivative.eval 1 - p.val.2.derivative.eval 1)
      have hp : p.val.1.eval 1 = p.val.2.eval 1 := p.property.1
      have hq : q.val.1.eval 1 = q.val.2.eval 1 := q.property.1
      simp only [derivative_mul, eval_add, eval_mul]
      rw [hp, hq]
      ring }
  let p : gluedRing k := ⟨(nodeX k, 0), by
    constructor <;> simp [nodeX, sq]⟩
  have hD : D p = 2 := by
    change (nodeX k).derivative.eval 1 - (0 : Polynomial k).derivative.eval 1 = 2
    simp [nodeX, derivative_pow]
  have hzero : D p = 0 := by
    rw [← D.liftKaehlerDifferential_comp_D]
    rw [show KaehlerDifferential.D (nodeRing k) (gluedRing k) p = 0 from
      Subsingleton.elim _ _, map_zero]
  exact hk (hD.symm.trans hzero)

end NodalGluing

open OMA.S_mo_232332 NodalGluing in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232332.main) := by
  intro h
  have hq : (2 : ℚ) ≠ 0 := by norm_num
  exact not_etale ℚ hq (h ℚ hq).1
