import OMAStatements.S_oeis_a066803

-- Same counterexample as the first proof (credit laurenceday): k = 38, where the prime
-- 3 * 2^41 + 1 = 6597069766657 divides both 2^(2^38) + 1 and 3^(2^38) + 1.
-- The two residues are computed in ZMod by reduce_mod_char.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a066803.main) := fun h => by
  have d : ∀ x : ℕ, (x : ZMod 6597069766657) ^ 2 ^ 38 + 1 = 0 → 6597069766657 ∣ x ^ 2 ^ 38 + 1 :=
    fun x hx => (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast hx)
  exact absurd (Nat.eq_one_of_dvd_coprimes (h 38 (by decide)) (d 2 (by reduce_mod_char))
    (d 3 (by reduce_mod_char))) (by decide)
