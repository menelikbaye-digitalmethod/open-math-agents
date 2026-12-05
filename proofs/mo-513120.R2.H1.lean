import OMAReductions.R_mo_513120_R2

-- Credit: @Cameron-Lyons
-- An even cofactor less than 30 has at most one distinct odd prime factor.

theorem OMA.solution : OMA.R_mo_513120_R2.H1 := by
  intro n p even_n count hp divides large
  obtain ⟨m, rfl⟩ := divides
  have nonzero : m ≠ 0 := by rintro rfl; simp at count
  have odd_p := hp.odd_of_ne_two (by omega)
  have even_m := (Nat.even_mul.mp even_n).resolve_left (Nat.not_even_iff_odd.mpr odd_p)
  rw [Nat.primeFactors_mul hp.ne_zero nonzero, hp.primeFactors,
    Finset.singleton_union, Finset.erase_insert_of_ne (by omega : p ≠ 2)] at count
  have bound := Finset.card_insert_le p (m.primeFactors.erase 2)
  have hm : 30 ≤ m := by
    by_contra! small
    have table : ∀ x : Fin 30, Even x.val → (x.val.primeFactors.erase 2).card ≤ 1 := by decide +kernel
    have : (m.primeFactors.erase 2).card ≤ 1 := table ⟨m, small⟩ even_m
    omega
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hm
