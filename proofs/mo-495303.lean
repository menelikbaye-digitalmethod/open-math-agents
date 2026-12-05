import OMAStatements.S_mo_495303
import Mathlib

open OMA.S_mo_495303

private noncomputable def tbl {A : Type} [DecidableEq A] (z o : A) (f : (Fin 3 → A) → A) :
    List (Fin 3 → A) → Term A
  | [] => .unary (fun _ => z) (.var 0)
  | a :: tl => .binary (fun u r => if u = o then f a else r)
      (.binary (fun u w => if u = o ∧ w = a 2 then o else z)
        (.binary (fun p q => if p = a 0 ∧ q = a 1 then o else z) (.var 0) (.var 1)) (.var 2))
      (tbl z o f tl)

theorem OMA.solution : type_of% @OMA.S_mo_495303.main := by
  intro A f; classical
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨.var 0, fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨z, o, hzo⟩ := exists_pair_ne A
    rcases finite_or_infinite A with _ | _
    · let _ := Fintype.ofFinite A
      have hr (x : Fin 3 → A) (l : List (Fin 3 → A)) : (tbl z o f l).run x = if x ∈ l then f x else z := by
        induction l with
        | nil => simp [tbl, Term.run]
        | cons a tl ih =>
          have he : (x 0 = a 0 ∧ x 1 = a 1) ∧ x 2 = a 2 ↔ x = a :=
            ⟨fun ⟨⟨h0, h1⟩, h2⟩ => funext fun i => by fin_cases i <;> assumption, fun h => by simp [h]⟩
          by_cases hx : x = a
          · subst hx; simp [tbl, Term.run]
          · have hne : ¬ ((x 0 = a 0 ∧ x 1 = a 1) ∧ x 2 = a 2) := mt he.1 hx
            by_cases h01 : x 0 = a 0 ∧ x 1 = a 1
            · simp [tbl, Term.run, hx, h01, hzo, ih, show x 2 ≠ a 2 by tauto]
            · simp [tbl, Term.run, hx, h01, hzo, ih]
      exact ⟨tbl z o f Finset.univ.toList, fun x => by simp [hr]⟩
    · obtain ⟨e⟩ := Cardinal.eq.1 (show Cardinal.mk (A × A) = Cardinal.mk A by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk A)])
      refine ⟨.binary (fun v c => f ![(e.symm v).1, (e.symm v).2, c])
        (.binary (fun a b => e (a, b)) (.var 0) (.var 1)) (.var 2), fun x => ?_⟩
      simp only [Term.run, Equiv.symm_apply_apply]; congr 1; funext i; fin_cases i <;> rfl
