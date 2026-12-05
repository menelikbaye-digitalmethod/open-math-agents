import OMAStatements.S_mo_129287
import Mathlib

namespace OMA.P129287

open MvPolynomial

lemma perm_aux {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), (e ∘ Fin.succAbove (e.symm j)) = Fin.succAbove j ∘ τ := by
  have hex : ∀ k : Fin n, ∃ z, Fin.succAbove j z = e (Fin.succAbove (e.symm j) k) := by
    intro k
    apply Fin.exists_succAbove_eq
    intro h
    have : Fin.succAbove (e.symm j) k = e.symm j := by
      apply e.injective; simpa using h
    exact Fin.succAbove_ne _ _ this
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have : e (Fin.succAbove (e.symm j) a) = e (Fin.succAbove (e.symm j) b) := by
      rw [← hf a, ← hf b, hab]
    exact (Fin.succAbove_right_injective) (e.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  funext k
  simp [hf k]

end OMA.P129287

open OMA.S_mo_129287 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_129287.main := by
  intro R _ n p u hp e
  have key : ∀ j : Fin (n + 1), rename (⇑e ∘ Fin.succAbove (e.symm j)) p = rename (Fin.succAbove j) p := by
    intro j
    obtain ⟨τ, hτ⟩ := OMA.P129287.perm_aux e j
    rw [hτ, ← rename_rename]
    have := hp τ
    rw [this]
  simp only [map_sum, map_mul]
  rw [← Equiv.sum_comp e.symm]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : rename (⇑e) (Polynomial.aeval (X (e.symm j) : MvPolynomial (Fin (n + 1)) R) u)
      = Polynomial.aeval (X j : MvPolynomial (Fin (n + 1)) R) u := by
    rw [← Polynomial.aeval_algHom_apply]
    simp
  rw [h1, rename_rename, key j]
