import OMAStatements.S_mo_438082
import Mathlib

open OMA.S_mo_438082
open scoped ContDiff

noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_438082.main := by
  classical
  intro G M gG gM E aE mE tG tE HG HT tHG tHT VG VT nVG sVG nVT sVT IG IT cG cT
  let toRep (A : EquivariantBundleAction (G := G) E) : ActionGroupoidRep (G := G) E := {
    map := fun g x => (A.linear g x).choose
    identity := by
      intro x v
      rw [← (A.linear 1 x).choose_spec v]
      exact A.action.one_smul ⟨x, v⟩
    composition := by
      intro g h x v
      rw [← (A.linear (g * h) x).choose_spec v,
        ← (A.linear g (h • x)).choose_spec ((A.linear h x).choose v),
        ← (A.linear h x).choose_spec v]
      exact A.action.mul_smul g h ⟨x, v⟩ }
  let toAct (R : ActionGroupoidRep (G := G) E) : EquivariantBundleAction (G := G) E := {
    action := {
      smul := fun g p => ⟨g • p.1, R.map g p.1 p.2⟩
      one_smul := fun ⟨x, v⟩ => R.identity x v
      mul_smul := fun g h ⟨x, v⟩ => R.composition g h x v }
    covers := fun _ _ => rfl
    linear := fun g x => ⟨R.map g x, fun _ => rfl⟩ }
  have eval (A : EquivariantBundleAction (G := G) E) (g : G) (p : Sigma E) :
      (⟨g • p.1, (toRep A).map g p.1 p.2⟩ : Sigma E) = A.action.smul g p :=
    ((A.linear g p.1).choose_spec p.2).symm
  have act_ext : ∀ {A B : EquivariantBundleAction (G := G) E},
      A.action = B.action → A = B := by
    intro A B hab
    cases A
    cases B
    exact EquivariantBundleAction.mk.injEq .. |>.mpr hab
  have rep_ext : ∀ {R S : ActionGroupoidRep (G := G) E},
      R.map = S.map → R = S := by
    intro R S hm
    cases R
    cases S
    simpa only [ActionGroupoidRep.mk.injEq] using hm
  refine ⟨{ toFun := fun A => ⟨toRep A.val, ?_⟩
            invFun := fun R => ⟨toAct R.val, R.property⟩
            left_inv := ?_
            right_inv := ?_ }, ?_⟩
  · convert A.property using 1
    funext p
    exact eval A.val p.1 p.2
  · intro A
    apply Subtype.ext
    have h : (toAct (toRep A.val)).action = A.val.action := by
      apply MulAction.ext
      funext g p
      exact eval A.val g p
    exact act_ext h
  · intro R
    apply Subtype.ext
    have h : (toRep (toAct R.val)).map = R.val.map := by
      funext g x
      ext v
      have hh := eval (toAct R.val) g (⟨x, v⟩ : Sigma E)
      exact eq_of_heq (Sigma.mk.inj hh).2
    exact rep_ext h
  · intro A g x v
    exact eval A.val g ⟨x, v⟩
