import OMAStatements.S_oeis_a191626

open OMA.S_oeis_a191626

theorem OMA.solution : type_of% @OMA.S_oeis_a191626.main := by
  intro dickson
  let slopes : Fin 4 → ℤ := ![6, 6, 36, 36]
  let constants : Fin 4 → ℤ := ![-1, 1, -1, 1]
  have positive (i : Fin 4) : 0 < slopes i := by
    fin_cases i <;> decide
  have admissible (p : ℕ) (hp : p.Prime) :
      ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ slopes i * t + constants i := by
    have hpOne : ¬ (p : ℤ) ∣ (1 : ℤ) := by
      exact_mod_cast hp.not_dvd_one
    -- At zero every form has value 1 or -1.
    refine ⟨0, ?_⟩
    intro i
    fin_cases i <;> simp [constants, hpOne]
  have infinite := dickson 4 slopes constants (by decide) positive admissible
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => (n : ℤ))
    Int.ofNat_injective.injOn ?_ infinite
  intro n hn
  change ∀ i, (slopes i * (n : ℤ) + constants i).toNat.Prime at hn
  change IsTerm (n : ℤ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [slopes, constants, sub_eq_add_neg] using hn (0 : Fin 4)
  · simpa [slopes, constants] using hn (1 : Fin 4)
  · simpa [slopes, constants, sub_eq_add_neg] using hn (2 : Fin 4)
  · simpa [slopes, constants] using hn (3 : Fin 4)
