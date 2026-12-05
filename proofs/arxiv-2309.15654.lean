import OMAStatements.S_arxiv_2309_15654
import Mathlib

open OMA.S_arxiv_2309_15654 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_15654.main := by
  intro S C _ _ _ arity value oligomorphic n m atoms
  classical
  let f : (Fin n → C) → WithTop ℚ := fun b => ∑ i, atomicCost value b (atoms i)
  have hatom : ∀ (e : Equiv.Perm C), Preserves value e → ∀ (b : Fin n → C) (A : Atom arity n),
      atomicCost value (e ∘ b) A = atomicCost value b A := by
    intro e he b A
    cases A with
    | relation r vars =>
      simp only [atomicCost]
      exact he r (b ∘ vars)
    | equal i j =>
      simp only [atomicCost, Function.comp_apply, e.injective.eq_iff]
    | empty i => rfl
  have hconst : ∀ a b : Fin n → C, (tupleOrbits value n).r a b → f a = f b := by
    rintro a _ ⟨e, he, rfl⟩
    simp only [f, hatom e he]
  have := oligomorphic n
  have : Nonempty (Quotient (tupleOrbits value n)) :=
    ⟨Quotient.mk _ (fun _ => Classical.arbitrary C)⟩
  let g : Quotient (tupleOrbits value n) → WithTop ℚ :=
    Quotient.lift f (fun a b h => hconst a b h)
  obtain ⟨q, hq⟩ := Finite.exists_min g
  refine ⟨q.out, ⟨q.out, rfl⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  have h1 : g q = f q.out := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have h2 := hq (Quotient.mk _ b)
  rw [h1] at h2
  exact h2
