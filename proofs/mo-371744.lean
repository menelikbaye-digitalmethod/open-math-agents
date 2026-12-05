import OMAStatements.S_mo_371744
import Mathlib

/-!
Proof for mo-371744: the inverse map sends an order ideal to its set of maximal elements. In a
finite poset every element of a lower set lies below a maximal one, and the maximal elements of
the lower closure of an antichain are exactly its elements (`IsAntichain.maximal_mem_lowerClosure_iff_mem`).
The order statement is `lowerClosure_le` with `mem_lowerClosure`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371744.main := by
  intro P _ _
  refine ⟨{
    toFun := fun A => lowerClosure A.1
    invFun := fun L => ⟨{x | Maximal (· ∈ L) x}, setOfPred_maximal_antichain _⟩
    left_inv := ?_
    right_inv := ?_ }, fun _ => rfl, ?_⟩
  · rintro ⟨A, hA⟩
    apply Subtype.ext
    ext x
    exact hA.maximal_mem_lowerClosure_iff_mem
  · intro L
    apply le_antisymm
    · rw [lowerClosure_le]
      intro x hx
      exact hx.1
    · intro x hx
      obtain ⟨b, hxb, hb⟩ := Finite.exists_le_maximal (p := (· ∈ L)) hx
      exact mem_lowerClosure.2 ⟨b, hb, hxb⟩
  · intro A B
    change lowerClosure A.1 ≤ lowerClosure B.1 ↔ _
    rw [lowerClosure_le]
    constructor
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := mem_lowerClosure.1 (h hx)
      exact ⟨y, hy, hxy⟩
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := h x hx
      exact mem_lowerClosure.2 ⟨y, hy, hxy⟩
