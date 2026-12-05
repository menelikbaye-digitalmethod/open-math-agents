import OMAStatements.S_mo_93231
import Mathlib

open OMA.S_mo_93231

theorem OMA.solution : type_of% @OMA.S_mo_93231.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b G H _ _ label
    constructor
    · simp
    · unfold Feasible
      simp only [List.all_eq_true, Finset.mem_toList, Finset.mem_univ, true_implies,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, Prod.forall]
      constructor <;> rintro ⟨f, hf⟩ <;> refine ⟨f, ?_⟩
      · intro i j
        constructor <;> tauto
      · constructor <;> intro i j h <;> specialize hf i j <;> tauto
  · intro a G
    simp [Feasible, SimpleGraph.top_adj]
  · intro a H
    constructor
    · rintro ⟨f, he, hl⟩
      have hi : Function.Injective f := fun _ _ h => Fin.ext (hl _ _ h)
      let e := Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩
      refine ⟨e, ?_⟩
      intro i j h
      exact he i j (SimpleGraph.pathGraph_adj.mpr (Or.inl h))
    · rintro ⟨e, he⟩
      refine ⟨e, ?_, fun i j h => congrArg Fin.val (e.injective h)⟩
      intro i j h
      rcases SimpleGraph.pathGraph_adj.mp h with h | h
      · exact he i j h
      · exact (he j i h).symm
