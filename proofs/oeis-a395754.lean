import OMAStatements.S_oeis_a395754
open OMA.S_oeis_a395754 UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a395754.main := by
  intro n _ ho
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨_, hpos, h₀, h₁⟩ := Finset.mem_filter.mp hk
  have exclude (t : ℕ) (ht : t ≠ 0) (h : radical t ∣ squarefreeTerm n) : ¬ 2 ∣ t := by
    intro hd
    have := ((dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible ht).2 hd).trans h
    obtain ⟨j, hj⟩ := ho
    omega
  grind
