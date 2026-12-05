import OMAStatements.S_mo_507706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have h2 : (2 : K) ≠ 0 := by
    intro h
    exact h1 (by linear_combination h3 - h)
  let ι : Fin 3 → K := fun i => ((i : ℕ) : K)
  have hroot : ∀ y : K, y ^ 3 - y = 0 → ∃ i : Fin 3, ι i = y := by
    intro y hy
    have : y * (y - 1) * (y - 2) = 0 := by linear_combination hy - (y ^ 2 - y) * h3
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨0, by simp [ι, h]⟩
      · exact ⟨1, by simp [ι]; linear_combination -h⟩
    · exact ⟨2, by simp [ι]; linear_combination -h⟩
  constructor
  · rintro ⟨x, hE, hV⟩
    choose f hf using fun v => hroot (x v) (hV v)
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v huv heq
    have hx : x u = x v := by rw [← hf u, ← hf v, heq]
    have := hE u v huv
    rw [hx, sub_self] at this
    apply h2
    linear_combination this
  · rintro ⟨c⟩
    have hEd : ∀ a b : Fin 3, a ≠ b → (ι a - ι b - 1) * (ι a - ι b - 2) = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp only [ι, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hab ⊢ <;>
        first
        | (exfalso; exact hab rfl)
        | linear_combination 2 * h3
        | linear_combination 4 * h3
        | ring
    have hVd : ∀ a : Fin 3, ι a ^ 3 - ι a = 0 := by
      intro a
      fin_cases a <;>
        simp only [ι, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first
        | linear_combination 2 * h3
        | ring
    exact ⟨fun v => ι (c v), fun u v huv => hEd _ _ (c.valid huv), fun v => hVd _⟩
