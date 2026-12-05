import OMAStatements.S_mo_215056
import Mathlib

namespace OMA.S_mo_215056
open OMA.S_mo_215056.Tree

private theorem countPlug {A B C D : Type} [Fintype B] [DecidableEq B] [DecidableEq D] {k : A → ℕ} {l : C → ℕ}
    (v : A → C) (e : ∀ a, k a = l (v a)) (f : B → Tree l D) (s : Tree k B) (d : D) :
    (plug v e f s).leaves d = ∑ b, s.leaves b * (f b).leaves d := by
  induction s with
  | leaf b => simp [plug, leaves, ite_mul]
  | node a g ih =>
    simp only [plug, leaves, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Fintype.sum_equiv (finCongr (e a).symm) _ _ (fun j => ih _)

private def tr : Tree (fun _ : Fin 2 => 2) (Fin 3) :=
  .node 0 (Fin.cases (.node 1 (fun j => .leaf j.castSucc)) (fun _ => .leaf 2))
private def ins (s : Bool) (i : Fin 2) : Tree (fun _ : Fin 1 => 2) (Fin 2) :=
  .node 0 (fun j => .leaf (if s && decide (i = 0) then 1-j else j))

end OMA.S_mo_215056

open OMA.S_mo_215056 OMA.S_mo_215056.Tree

theorem OMA.solution : type_of% @OMA.S_mo_215056.main := by
  constructor
  · intro n r K m L t u ht hu b
    clear ht
    induction t with
    | leaf => rfl
    | node i g ih =>
      simp only [compose, countPlug, (hu i).2, one_mul, leaves]
      exact Finset.sum_congr rfl (fun j _ => ih j)
  · refine ⟨2, 3, fun _ => 2, fun _ => 1, fun _ _ => 2, tr, ins false, ins true, ?_, ?_, ?_⟩
    · constructor <;> intro i <;> fin_cases i <;> decide
    · intro i
      fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> first | rfl | (constructor <;> intro j <;> fin_cases j <;> decide)
    · intro h
      let obs : Tree (fun _ : Sigma (fun _ : Fin 2 => Fin 1) => 2) ℕ → Bool := fun t => match t with
        | .leaf _ => false
        | .node _ g => match g 0 with
          | .leaf _ => false
          | .node .. => true
      have he := congrArg obs h
      change true = false at he
      contradiction
