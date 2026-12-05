import OMAStatements.S_mo_313441
import Mathlib

universe u
open OMA.S_mo_313441

private def T : ℕ → Type u → Type u
  | 0, _ => PUnit
  | n+1, X => T n X → X

private def act : ∀ n {X Y : Type u}, (X ≃ Y) → (T n X ≃ T n Y)
  | 0, _, _, _ => Equiv.refl _
  | n+1, _, _, e => (act n e).arrowCongr e

private theorem act_id (X : Type u) (n : ℕ) : act n (Equiv.refl X) = Equiv.refl _ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun q => Equiv.arrowCongr q (Equiv.refl X)) ih).trans Equiv.arrowCongr_refl

private theorem act_comp {X Y Z : Type u} (e : X ≃ Y) (d : Y ≃ Z) (n : ℕ) :
    act n (e.trans d) = (act n e).trans (act n d) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun q => Equiv.arrowCongr q (e.trans d)) ih).trans (Equiv.arrowCongr_trans _ _ _ _)

theorem OMA.solution : type_of% @OMA.S_mo_313441.main := by
  refine ⟨{ obj := T, map := act, identity := fun n X => act_id X n,
            composition := fun n {_ _ _} e d => act_comp e d n,
            terminal := ?_, ev := fun _ _ p => p.1 p.2,
            exponential := ?_, natural_ev := ?_, cardinality := ?_ }⟩
  · intro X S
    refine ⟨fun _ => PUnit.unit, trivial, ?_⟩
    intro f _
    funext s
    exact Subsingleton.elim (α := PUnit) _ _
  · intro n X S f
    refine ⟨fun s a => f (s,a), fun _ _ => rfl, ?_⟩
    intro g hg
    funext s a
    exact hg s a
  · intro n X Y e b a
    change e (b ((act n e).symm (act n e a))) = e (b a)
    rw [Equiv.symm_apply_apply]
  · intro n X
    induction n with
    | zero => exact Cardinal.mk_punit
    | succ n ih => simp only [T, tower, Cardinal.mk_arrow, Cardinal.lift_id, ih]
