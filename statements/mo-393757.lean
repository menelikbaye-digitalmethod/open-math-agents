import Mathlib

namespace OMA.S_mo_393757

structure PrincipalBundle (X G : Type) [Group G] where
  total : Type
  proj : total → X
  act : total → G → total
  act_one : ∀ p : total, act p 1 = p
  act_mul : ∀ (p : total) (g h : G), act (act p g) h = act p (g * h)
  proj_act : ∀ (p : total) (g : G), proj (act p g) = proj p
  proj_surj : Function.Surjective proj
  fiber_trans : ∀ p q : total, proj p = proj q → ∃ g : G, act p g = q
  fiber_free : ∀ (p : total) (g : G), act p g = p → g = 1

def fiberProduct {X G G' : Type} [Group G] [Group G']
    (P : PrincipalBundle X G) (P' : PrincipalBundle X G') : PrincipalBundle X (G × G') where
  total := {q : P.total × P'.total // P.proj q.1 = P'.proj q.2}
  proj q := P.proj q.1.1
  act q gg' := ⟨(P.act q.1.1 gg'.1, P'.act q.1.2 gg'.2), by
    rw [P.proj_act, P'.proj_act, q.2]⟩
  act_one q := by
    apply Subtype.ext
    ext <;> simp [P.act_one, P'.act_one]
  act_mul q a b := by
    apply Subtype.ext
    ext <;> simp [P.act_mul, P'.act_mul]
  proj_act q gg' := P.proj_act q.1.1 gg'.1
  proj_surj x := by
    obtain ⟨p, hp⟩ := P.proj_surj x
    obtain ⟨p', hp'⟩ := P'.proj_surj x
    exact ⟨⟨(p, p'), hp.trans hp'.symm⟩, hp⟩
  fiber_trans p q hpq := by
    obtain ⟨g, hg⟩ := P.fiber_trans p.1.1 q.1.1 hpq
    obtain ⟨g', hg'⟩ := P'.fiber_trans p.1.2 q.1.2 (p.2.symm.trans (hpq.trans q.2))
    refine ⟨(g, g'), ?_⟩
    apply Subtype.ext
    ext <;> assumption
  fiber_free p gg' h := by
    have h1 : P.act p.1.1 gg'.1 = p.1.1 := congrArg (fun z => z.1.1) h
    have h2 : P'.act p.1.2 gg'.2 = p.1.2 := congrArg (fun z => z.1.2) h
    ext
    · exact P.fiber_free p.1.1 gg'.1 h1
    · exact P'.fiber_free p.1.2 gg'.2 h2

def extTensorRep {k G G' V W : Type} [Field k] [Group G] [Group G']
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (ρ' : Representation k G' W) :
    Representation k (G × G') (TensorProduct k V W) where
  toFun gg' := TensorProduct.map (ρ gg'.1) (ρ' gg'.2)
  map_one' := by
    apply TensorProduct.ext'
    intro v w
    simp
  map_mul' a b := by
    apply TensorProduct.ext'
    intro v w
    simp [Module.End.mul_apply]

def commutingMulRep {k G G' V : Type} [Field k] [Group G] [Group G']
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (ρ' : Representation k G' V)
    (hcomm : ∀ (g : G) (g' : G') (v : V), ρ g (ρ' g' v) = ρ' g' (ρ g v)) :
    Representation k (G × G') V where
  toFun gg' := (ρ gg'.1).comp (ρ' gg'.2)
  map_one' := by
    ext v
    simp
  map_mul' a b := by
    ext v
    simp [Module.End.mul_apply, hcomm b.1 a.2]

def assocSetoid {k X G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) :
    Setoid ({p : P.total // P.proj p = x} × V) where
  r a b := ∃ g : G, b.1.1 = P.act a.1.1 g ∧ ρ g b.2 = a.2
  iseqv :=
    { refl := fun a => ⟨1, (P.act_one a.1.1).symm, by simp⟩
      symm := by
        rintro a b ⟨g, h1, h2⟩
        refine ⟨g⁻¹, ?_, ?_⟩
        · rw [h1, P.act_mul, mul_inv_cancel, P.act_one]
        · rw [← h2, Representation.inv_self_apply]
      trans := by
        rintro a b c ⟨g, hg1, hg2⟩ ⟨h, hh1, hh2⟩
        refine ⟨g * h, ?_, ?_⟩
        · rw [hh1, hg1, P.act_mul]
        · rw [map_mul, Module.End.mul_apply, hh2, hg2] }

def AssocFiber {k X G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) : Type :=
  Quotient (assocSetoid P x ρ)

def assocMk {k X G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V)
    (p : P.total) (hp : P.proj p = x) (v : V) : AssocFiber P x ρ :=
  Quotient.mk (assocSetoid P x ρ) (⟨p, hp⟩, v)

private noncomputable def assocBasePt {X G : Type} [Group G]
    (P : PrincipalBundle X G) (x : X) : {p : P.total // P.proj p = x} :=
  ⟨Classical.choose (P.proj_surj x), Classical.choose_spec (P.proj_surj x)⟩

private noncomputable def assocDelta {X G : Type} [Group G]
    (P : PrincipalBundle X G) (p q : P.total) (hpq : P.proj p = P.proj q) : G :=
  Classical.choose (P.fiber_trans p q hpq)

noncomputable def assocFiberEquivBase {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) :
    AssocFiber P x ρ ≃ V where
  toFun := Quotient.lift
    (fun a => ρ (assocDelta P (assocBasePt P x).1 a.1.1
      ((assocBasePt P x).2.trans a.1.2.symm)) a.2)
    (by
      intro a b ⟨g, h1, h2⟩
      have ha : P.act (assocBasePt P x).1 (assocDelta P (assocBasePt P x).1 a.1.1
          ((assocBasePt P x).2.trans a.1.2.symm)) = a.1.1 :=
        Classical.choose_spec (P.fiber_trans (assocBasePt P x).1 a.1.1
          ((assocBasePt P x).2.trans a.1.2.symm))
      have hb : P.act (assocBasePt P x).1 (assocDelta P (assocBasePt P x).1 b.1.1
          ((assocBasePt P x).2.trans b.1.2.symm)) = b.1.1 :=
        Classical.choose_spec (P.fiber_trans (assocBasePt P x).1 b.1.1
          ((assocBasePt P x).2.trans b.1.2.symm))
      have hfree : P.act b.1.1
          ((assocDelta P (assocBasePt P x).1 a.1.1 ((assocBasePt P x).2.trans a.1.2.symm) * g)⁻¹ *
            assocDelta P (assocBasePt P x).1 b.1.1 ((assocBasePt P x).2.trans b.1.2.symm)) =
          b.1.1 := by
        conv_lhs =>
          lhs
          rw [h1, ← ha, P.act_mul]
        rw [P.act_mul, mul_inv_cancel_left, hb]
      have huniq : assocDelta P (assocBasePt P x).1 a.1.1
          ((assocBasePt P x).2.trans a.1.2.symm) * g =
          assocDelta P (assocBasePt P x).1 b.1.1 ((assocBasePt P x).2.trans b.1.2.symm) :=
        eq_of_inv_mul_eq_one (P.fiber_free _ _ hfree)
      rw [← h2, ← Module.End.mul_apply, ← map_mul, huniq])
  invFun v := Quotient.mk (assocSetoid P x ρ) (assocBasePt P x, v)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h a =>
      apply Quotient.sound
      refine ⟨assocDelta P (assocBasePt P x).1 a.1.1
        ((assocBasePt P x).2.trans a.1.2.symm), ?_, rfl⟩
      exact (Classical.choose_spec (P.fiber_trans (assocBasePt P x).1 a.1.1
        ((assocBasePt P x).2.trans a.1.2.symm))).symm
  right_inv v := by
    dsimp only
    rw [Quotient.lift_mk]
    have hspec : P.act (assocBasePt P x).1 (assocDelta P (assocBasePt P x).1 (assocBasePt P x).1
        ((assocBasePt P x).2.trans (assocBasePt P x).2.symm)) = (assocBasePt P x).1 :=
      Classical.choose_spec (P.fiber_trans (assocBasePt P x).1 (assocBasePt P x).1
        ((assocBasePt P x).2.trans (assocBasePt P x).2.symm))
    have h1 : assocDelta P (assocBasePt P x).1 (assocBasePt P x).1
        ((assocBasePt P x).2.trans (assocBasePt P x).2.symm) = 1 :=
      P.fiber_free _ _ hspec
    rw [h1]
    simp

noncomputable instance instAddCommGroupAssocFiber {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) :
    AddCommGroup (AssocFiber P x ρ) :=
  (assocFiberEquivBase P x ρ).addCommGroup

noncomputable instance instModuleAssocFiber {k X G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) :
    Module k (AssocFiber P x ρ) :=
  (assocFiberEquivBase P x ρ).module k

theorem main :
    (∀ (k X G G' V W : Type) [Field k] [Group G] [Group G']
        [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        (P : PrincipalBundle X G) (P' : PrincipalBundle X G')
        (ρ : Representation k G V) (ρ' : Representation k G' W),
      ∃ ψ : ∀ x : X,
          TensorProduct k (AssocFiber P x ρ) (AssocFiber P' x ρ') ≃ₗ[k]
            AssocFiber (fiberProduct P P') x (extTensorRep ρ ρ'),
        ∀ (x : X) (p : P.total) (hp : P.proj p = x)
          (p' : P'.total) (hp' : P'.proj p' = x) (v : V) (w : W),
          ψ x (TensorProduct.tmul k (assocMk P x ρ p hp v) (assocMk P' x ρ' p' hp' w)) =
            assocMk (fiberProduct P P') x (extTensorRep ρ ρ') ⟨(p, p'), hp.trans hp'.symm⟩
              hp (TensorProduct.tmul k v w)) ∧
    (∀ (k X G G' V : Type) [Field k] [Group G] [Group G']
        [AddCommGroup V] [Module k V] [Module.Finite k V]
        (P : PrincipalBundle X G) (P' : PrincipalBundle X G')
        (ρ : Representation k G V) (ρ' : Representation k G' V)
        (hcomm : ∀ (g : G) (g' : G') (v : V), ρ g (ρ' g' v) = ρ' g' (ρ g v)),
      1 < Module.finrank k V →
      ∀ x : X,
        IsEmpty
          (AssocFiber (fiberProduct P P') x (commutingMulRep ρ ρ' hcomm) ≃ₗ[k]
            TensorProduct k (AssocFiber P x ρ) (AssocFiber P' x ρ'))) ∧
    (∀ (k X G G' V : Type) [Field k] [Group G] [Group G']
        [AddCommGroup V] [Module k V]
        (P : PrincipalBundle X G) (P' : PrincipalBundle X G')
        (ρ : Representation k G V) (ρ' : Representation k G' V)
        (hcomm : ∀ (g : G) (g' : G') (v : V), ρ g (ρ' g' v) = ρ' g' (ρ g v)),
      Module.finrank k V = 1 →
      ∀ e : V, e ≠ 0 →
      ∃ φ : ∀ x : X,
          TensorProduct k (AssocFiber P x ρ) (AssocFiber P' x ρ') ≃ₗ[k]
            AssocFiber (fiberProduct P P') x (commutingMulRep ρ ρ' hcomm),
        ∀ (x : X) (p : P.total) (hp : P.proj p = x)
          (p' : P'.total) (hp' : P'.proj p' = x) (a b : k),
          φ x (TensorProduct.tmul k (assocMk P x ρ p hp (a • e))
              (assocMk P' x ρ' p' hp' (b • e))) =
            assocMk (fiberProduct P P') x (commutingMulRep ρ ρ' hcomm)
              ⟨(p, p'), hp.trans hp'.symm⟩ hp ((a * b) • e)) := by
  sorry

end OMA.S_mo_393757
