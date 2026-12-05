import OMAStatements.S_mo_474898
import Mathlib

open OMA.S_mo_474898

namespace OMA.P_mo_474898

variable {M : Type*} (A : PRAModel M)

private theorem sign_eq_zero : ∀ a, A.sign a = A.zero → a = A.zero := by
  let x : Term (Option M) := .var none
  refine A.induction_qf (.implies (.equal (.sign x) .zero) (.equal x .zero)) ?_ ?_
  · exact fun _ => rfl
  · intro a _ h
    change A.sign (A.succ a) = A.zero at h
    rw [A.sign_succ] at h
    exact False.elim (A.succ_ne_zero A.zero h)

private theorem pred_eq_zero : ∀ a, A.pred a = A.zero → a = A.zero ∨ a = A.succ A.zero := by
  let x : Term (Option M) := .var none
  refine A.induction_qf
    (.implies (.equal (.pred x) .zero) (.disj (.equal x .zero) (.equal x (.succ .zero)))) ?_ ?_
  · exact fun _ => Or.inl rfl
  · intro a _ h
    change A.pred (A.succ a) = A.zero at h
    rw [A.pred_succ] at h
    exact Or.inr (congrArg A.succ h)

private theorem pred_eq_one : ∀ a, A.pred a = A.succ A.zero → a = A.succ (A.succ A.zero) := by
  let x : Term (Option M) := .var none
  refine A.induction_qf
    (.implies (.equal (.pred x) (.succ .zero)) (.equal x (.succ (.succ .zero)))) ?_ ?_
  · intro h
    change A.pred A.zero = A.succ A.zero at h
    rw [A.pred_zero] at h
    exact False.elim (A.succ_ne_zero A.zero h.symm)
  · intro a _ h
    change A.pred (A.succ a) = A.succ A.zero at h
    rw [A.pred_succ] at h
    exact congrArg A.succ h

private theorem succ_pred_of_ne_zero : ∀ a, a ≠ A.zero → A.succ (A.pred a) = a := by
  let x : Term (Option M) := .var none
  refine A.induction_qf
    (.implies (.implies (.equal x .zero) .falsum) (.equal (.succ (.pred x)) x)) ?_ ?_
  · intro h
    exact False.elim (h rfl)
  · intro a _ _
    exact congrArg A.succ (A.pred_succ a)

private theorem zero_add : ∀ b, A.add A.zero b = b := by
  let x : Term (Option M) := .var none
  refine A.induction_qf (.equal (.add .zero x) x) (A.add_zero A.zero) ?_
  intro b ih
  change A.add A.zero b = b at ih
  change A.add A.zero (A.succ b) = A.succ b
  rw [A.add_succ, ih]

private theorem add_succ_left (a : M) : ∀ b, A.add (A.succ a) b = A.succ (A.add a b) := by
  let x : Term (Option M) := .var none
  let t : Term (Option M) := .var (some a)
  refine A.induction_qf (.equal (.add (.succ t) x) (.succ (.add t x))) ?_ ?_
  · change A.add (A.succ a) A.zero = A.succ (A.add a A.zero)
    rw [A.add_zero, A.add_zero]
  · intro b ih
    change A.add (A.succ a) b = A.succ (A.add a b) at ih
    change A.add (A.succ a) (A.succ b) = A.succ (A.add a (A.succ b))
    rw [A.add_succ, A.add_succ, ih]

-- Adding back the subtrahend recovers the minuend when the difference is nonzero.
private theorem restore_sub (a : M) : ∀ b, A.sub a b ≠ A.zero → A.add (A.sub a b) b = a := by
  let x : Term (Option M) := .var none
  let t : Term (Option M) := .var (some a)
  refine A.induction_qf
    (.implies (.implies (.equal (.sub t x) .zero) .falsum) (.equal (.add (.sub t x) x) t)) ?_ ?_
  · intro _
    change A.add (A.sub a A.zero) A.zero = a
    rw [A.add_zero, A.sub_zero]
  · intro b ih h
    change A.sub a b ≠ A.zero → A.add (A.sub a b) b = a at ih
    change A.sub a (A.succ b) ≠ A.zero at h
    change A.add (A.sub a (A.succ b)) (A.succ b) = a
    rw [A.sub_succ] at h ⊢
    have hsub : A.sub a b ≠ A.zero := fun hz => h (by rw [hz, A.pred_zero])
    rw [A.add_succ, ← add_succ_left A, succ_pred_of_ne_zero A _ hsub]
    exact ih hsub

theorem sub_eq_one (x y : M) (h : A.sub (A.succ x) y = A.succ A.zero) : x = y := by
  have hsub : A.sub (A.succ x) y ≠ A.zero := by
    rw [h]
    exact A.succ_ne_zero A.zero
  have hsum := restore_sub A (A.succ x) y hsub
  rw [h, add_succ_left A, zero_add A] at hsum
  exact (A.succ_inj hsum).symm

theorem less_term_step (x y : M) (h : A.lessTerm x (A.succ y) = A.zero) :
    A.lessTerm x y = A.zero ∨ x = y := by
  change A.sign (A.sub (A.succ x) (A.succ y)) = A.zero at h
  rw [A.sub_succ] at h
  rcases pred_eq_zero A _ (sign_eq_zero A _ h) with hzero | hone
  · left
    change A.sign (A.sub (A.succ x) y) = A.zero
    rw [hzero, A.sign_zero]
  · exact Or.inr (sub_eq_one A x y hone)

theorem pred_of_one (a : M) (h : A.pred a = A.succ A.zero) :
    a = A.succ (A.succ A.zero) :=
  pred_eq_one A a h

end OMA.P_mo_474898

open OMA.P_mo_474898

theorem OMA.solution : type_of% @OMA.S_mo_474898.main := by
  intro M A
  exact ⟨less_term_step A, sub_eq_one A, pred_of_one A⟩
