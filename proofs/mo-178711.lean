import OMAStatements.S_mo_178711

/-!
The statement is false for `K = 1`. For `K = 1` every term of the objective is an empty product,
so `value N 1 y = N` for every `y`: every admissible point is a maximizer. For `N = 2` the
admissible point `(0, 1)` is therefore a maximizer with two distinct values, more than `K = 1`.
-/

open OMA.S_mo_178711

namespace MO178711

theorem value_one (N : ℕ) (y : Fin N → ℝ) : value N 1 y = N := by
  have h : ∀ x : Fin N, ({x} : Finset (Fin N)).filter (fun j => x < j) = ∅ := fun x => by
    rw [Finset.filter_singleton, if_neg (lt_irrefl x)]
  simp [value, Finset.powersetCard_one, h]

end MO178711

open MO178711 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro H
  have hx : admissible 2 ![0, 1] := by
    refine ⟨?_, fun i => ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp
  have h := H 2 1 le_rfl (by norm_num) ![0, 1] hx (fun y _ => by rw [value_one, value_one])
  have hc : ((Finset.univ : Finset (Fin 2)).image ![(0 : ℝ), 1]).card = 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  omega
