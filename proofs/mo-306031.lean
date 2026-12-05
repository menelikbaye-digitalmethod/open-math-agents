import OMAStatements.S_mo_306031
import Mathlib

namespace OMA.P_mo_306031

/-- A list of booleans that is fixed by negating every entry is empty. -/
theorem swap_fixed (l : List Bool) (h : l = l.map not) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [List.map_cons, List.cons.injEq] at h
    cases a <;> simp at h

end OMA.P_mo_306031

/-- No monad morphism from the bag monad to the list monad exists. The bag with the two
elements true and false is fixed by the swap of Bool, so by naturality its image is a list
fixed by negation, hence empty. Pushing forward along true to the singleton bag of true and
false to the empty bag, the image of a bag of two bags is empty as well; but its join is the
singleton bag of true, whose image is the one-element list by the unit law, contradicting the
multiplication law. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306031.main) := by
  rintro ⟨θ, hnat, hunit, hmul⟩
  have h1 : θ Bool ({true, false} : Multiset Bool) = [] := by
    apply OMA.P_mo_306031.swap_fixed
    have := hnat Bool Bool not ({true, false} : Multiset Bool)
    rw [← this]
    congr 1
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Bool.not_true, Bool.not_false]
    exact Multiset.cons_swap _ _ _
  let f : Bool → Multiset Bool := fun b => if b then {true} else 0
  have h2 : θ (Multiset Bool) (({true, false} : Multiset Bool).map f) = [] := by
    rw [hnat, h1]; rfl
  have h3 := hmul Bool (({true, false} : Multiset Bool).map f)
  rw [h2] at h3
  have h4 : (({true, false} : Multiset Bool).map f).join = {true} := by
    simp [f]
  rw [h4, hunit] at h3
  simp at h3
