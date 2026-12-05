import FormalConjectures.Other.EquationalTheories_677_255

/-! The term-tree countermodel, with the nested cancellation cases discharged
from the constructor alternatives and strict subtree-size bounds. -/

namespace EquationalTheories_677_255.OMA

inductive T | a | node : T → T → T
open T

def SubT : T → T → Prop
  | _, a => False
  | x, node l r => x = l ∨ x = r ∨ SubT x l ∨ SubT x r

lemma sub_size : ∀ x y : T, SubT x y → sizeOf x < sizeOf y
  | _, a, h => h.elim
  | x, node l r, h => by
    rcases h with rfl | rfl | h | h
    · simp; try omega
    · simp; try omega
    · have := sub_size x l h; simp; try omega
    · have := sub_size x r h; simp; try omega

open scoped Classical in
noncomputable def op : T → T → T
  | x, a => node x a
  | x, node l r => if h : SubT x (node l r) then if r = op (op x l) x then l else node x (node l r)
      else node x (node l r)
termination_by _ y => sizeOf y
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := sub_size x _ h; simp at this; omega)

noncomputable instance : Magma T := ⟨op⟩

lemma op_eq (x y : T) : op x y = node x y ∨
    ∃ l r, y = node l r ∧ op x y = l ∧ SubT x y ∧ r = op (op x l) x := by
  cases y with
  | a => exact .inl (by rw [op])
  | node l r =>
    rw [op]; split_ifs with h1 h2
    · exact .inr ⟨l, r, rfl, rfl, h1, h2⟩
    · exact .inl rfl
    · exact .inl rfl

lemma op_sz (p q : T) : op p q = node p q ∨ (sizeOf p < sizeOf q ∧ sizeOf (op p q) < sizeOf q ∧ SubT p q) := by
  rcases op_eq p q with h | ⟨l, r, rfl, h1, h2, _⟩
  · exact .inl h
  · exact .inr ⟨sub_size _ _ h2, by rw [h1]; simp; omega, h2⟩

lemma lemB (x y : T) : op x (op (op y x) y) = node x (op (op y x) y) := by
  rcases op_eq x (op (op y x) y) with h | ⟨l, r, hequ, _, hs, hr⟩
  · exact h
  have := sub_size _ _ hs
  have := op_sz (op y x) y
  have := op_sz y x
  have := op_eq x (node y x)
  have := op_sz (node x (node y x)) x
  have := op_sz (op x (op y x)) x
  have := op_sz x (op y x)
  grind

end EquationalTheories_677_255.OMA

open EquationalTheories_677_255 EquationalTheories_677_255.OMA in
theorem OMA.solution : type_of% @EquationalTheories_677_255.Equation677_not_implies_Equation255 := by
  refine ⟨T, inferInstance, fun x y => ?_, fun h => ?_⟩
  · show x = op y (op x (op (op y x) y))
    rw [lemB, op]
    have hs : SubT y (T.node x (op (op y x) y)) := by
      rcases op_sz y x with hz | ⟨_, _, hyx⟩
      · rcases op_sz (op y x) y with hu | ⟨h1, _, _⟩
        · exact .inr (.inr (.inr (hu ▸ .inr (.inl rfl))))
        · rw [hz] at h1; simp at h1; omega
      · exact .inr (.inr (.inl hyx))
    simp [hs]
  · have h1 := h .a
    have : (((.a : T) ◇ .a) ◇ .a) ◇ .a = .node (.node (.node .a .a) .a) .a := by
      show op (op (op .a .a) .a) .a = _; rw [op, op, op]
    rw [this] at h1; cases h1
