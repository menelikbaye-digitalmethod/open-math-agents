import OMAStatements.S_mo_350645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350645.main := by
  intro p q _ hle f hstay hslice y
  have fill (k : ℕ) : ∃ x : Fin p → ℂ,
      ∀ i : Fin q, i.val < k → MvPolynomial.eval x (f i) = y i := by
    induction k with
    | zero =>
      exact ⟨fun _ => 0, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      by_cases hk : k < q
      · let i : Fin q := ⟨k, hk⟩
        obtain ⟨g, hg, hs⟩ := hslice i x
        obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hg (y i)
        refine ⟨Function.update x (i.castLE hle) z, fun j hj => ?_⟩
        by_cases hjk : j.val < k
        · exact (hstay j i hjk x z).trans (hx j hjk)
        · have he : j = i := Fin.ext (by dsimp [i]; omega)
          subst j
          exact (hs z).trans hz
      · exact ⟨x, fun i _hi => hx i (by have := i.isLt; omega)⟩
  obtain ⟨x, hx⟩ := fill q
  exact ⟨x, funext fun i => hx i i.isLt⟩
