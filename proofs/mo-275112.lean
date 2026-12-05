import OMAStatements.S_mo_275112
import Mathlib

open OMA.S_mo_275112

private theorem mapEqvGen {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (h : ∀ ⦃x y⦄, r x y → Relation.EqvGen s (f x) (f y))
    {x y : A} (hxy : Relation.EqvGen r x y) : Relation.EqvGen s (f x) (f y) := by
  induction hxy with
  | rel _ _ hr => exact h hr
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private def portEdge {E : Type} (w : Equiv.Perm E) : Port E → E
  | .blackBefore e => e
  | .whiteBefore e => e
  | .blackAfter e => w e
  | .whiteAfter e => w e

private def faceToLink {E : Type} (b w : Equiv.Perm E) :
    Cycles (b * w.symm) ≃ LinkComponents b w where
  toFun := Quotient.map Port.blackBefore (by
    intro x y h
    apply mapEqvGen Port.blackBefore _ h
    intro e f hef
    change b (w.symm e) = f at hef
    subst f
    exact .trans _ _ _ (.rel _ _ (.before e)) <|
      .trans _ (Port.whiteAfter (w.symm e)) _
        (by simpa using Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Strand.white (b := b) (w := w) (w.symm e)))) <|
      .trans _ _ _ (.symm _ _ (.rel _ _ (.after (w.symm e))))
        (.rel _ _ (.black (w.symm e))))
  invFun := Quotient.map (portEdge w) (by
    intro x y h
    apply mapEqvGen (portEdge w) _ h
    intro p q hpq
    cases hpq with
    | black e => exact .rel _ _ (by change b (w.symm (w e)) = b e; simp)
    | white e => exact .refl _
    | before e => exact .refl _
    | after e => exact .refl _)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ e => rfl
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      change Quotient.mk _ (Port.blackBefore (portEdge w p)) = Quotient.mk _ p
      apply Quotient.sound
      cases p with
      | blackBefore e => exact .refl _
      | whiteBefore e => exact .rel _ _ (.before e)
      | whiteAfter e =>
        exact .trans _ _ _ (.rel _ _ (.before (w e))) (.symm _ _ (.rel _ _ (.white e)))
      | blackAfter e =>
        exact .trans _ _ _ (.rel _ _ (.before (w e))) <|
          .trans _ _ _ (.symm _ _ (.rel _ _ (.white e))) (.symm _ _ (.rel _ _ (.after e)))

private def reverseCycles {E : Type} (w : Equiv.Perm E) : Cycles w.symm ≃ Cycles w where
  toFun := Quotient.map id (by
    intro x y h
    apply mapEqvGen id _ h
    intro e f hef
    exact .symm _ _ (.rel _ _ (by change w f = e; rw [← hef, w.apply_symm_apply])))
  invFun := Quotient.map id (by
    intro x y h
    apply mapEqvGen id _ h
    intro e f hef
    exact .symm _ _ (.rel _ _ (by change w.symm f = e; rw [← hef, w.symm_apply_apply])))
  left_inv := by intro x; induction x using Quotient.inductionOn; rfl
  right_inv := by intro x; induction x using Quotient.inductionOn; rfl

theorem OMA.solution : type_of% @OMA.S_mo_275112.main := by
  intro E _ _ b w _ _ hplanar
  let equiv := faceToLink b w
  refine ⟨⟨equiv, fun e => rfl⟩, ?_⟩
  rw [← hplanar]
  unfold dessinEuler
  rw [Nat.card_congr (reverseCycles w), Nat.card_congr equiv]
  ring
