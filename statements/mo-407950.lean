import Mathlib

/-!
# Size of 3-SAT assignments

Source: https://mathoverflow.net/questions/407950
Credit: @bry789123-star

The post observes that not every set of truth assignments is the solution set of a
3-SAT formula, and gives the example stated here: no 3-SAT formula in 4 variables,
with any number `M` of clauses, has exactly 15 satisfying assignments.
A clause is a disjunction of three literals `(variable, sign)`; an assignment `σ`
satisfies it when `σ` gives some literal's variable that literal's sign.
The post's actual question (the growth of the number of expressible sets of
assignments) is not what is stated here.
-/

namespace OMA.S_mo_407950

theorem main : ∀ (M : ℕ) (f : Fin M → Fin 3 → Fin 4 × Bool),
    (Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2)).card ≠ 15 := by
  sorry

end OMA.S_mo_407950
