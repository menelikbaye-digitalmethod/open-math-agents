import FormalConjectures.Wikipedia.Mersenne

/-! Original formalization by @Deldor14. This shortening applies squarefreeness directly
and normalizes the congruence at its point of use.

Shorter proof of `Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`. -/

theorem OMA.solution :
    type_of% @Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne := by
  intro hinf hfin
  obtain ⟨n, hs, hn⟩ := hinf.exists_gt (∏ p ∈ hfin.toFinset, p)
  have incl : (mersenne n).primeFactors ⊆ hfin.toFinset := fun p hp => by
    obtain ⟨hpr, hd, -⟩ := Nat.mem_primeFactors.mp hp
    have := hpr.two_le
    refine hfin.mem_toFinset.mpr ⟨hpr, fun hw => ?_⟩
    have hne : p ≠ 2 := by rintro rfl; revert hw; decide
    have lift := Nat.emultiplicity_pow_sub_pow hpr (hpr.odd_of_ne_two hne) (y := 1) (x := 2 ^ n) hd
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))) (p - 1)
    rw [one_pow, emultiplicity_eq_zero.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) : ¬ p ∣ p - 1), add_zero] at lift
    have raised := (hw.pow_modEq (by decide : 2 ≠ 0)).pow n
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hpr
    unfold mersenne
    rw [← sq, pow_dvd_iff_le_emultiplicity, ← lift, ← pow_dvd_iff_le_emultiplicity]
    simpa only [one_pow, ← pow_mul, Nat.mul_comm] using raised.symm.dvd'
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) incl
  rw [Nat.prod_primeFactors_of_squarefree hs] at hdiv
  have := Nat.le_of_dvd (Finset.prod_pos fun p hp => (hfin.mem_toFinset.mp hp).1.pos) hdiv
  have := Nat.lt_two_pow_self (n := n)
  unfold mersenne at *; omega
