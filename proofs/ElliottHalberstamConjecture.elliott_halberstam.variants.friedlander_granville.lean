import FormalConjectures.Wikipedia.ElliottHalberstamConjecture
/-!
If the endpoint bound held with exponent 1, take a natural N > exp(8C) and x = 4N. For an odd modulus
q = 2(N+n)+1 ≤ x the class of 2 contains a prime ≤ x, whereas the class of -1 contains none: p ≡ -1 forces
p + 1 = q, so p would be an even prime larger than 2. These two classes give E(x;q) ≥ 1/2, and induction on n
gives n/2 ≤ ∑_{q ≤ 2(N+n)} E(x;q). At n = N this contradicts log x > 8C.

Credit: shortened from the solution by @senamakel. Reused from it: the specialisation to exponent 1, the choice
of N from exp of a multiple of C, x = 4N, the odd moduli between x/2 and x, comparing a class without primes (class 1
there, class -1 here) with the class of 2 as a unit via `ZMod.unitOfCoprime`, placing 2 in it by `mem_filter` and rfl, its
positive cardinality, the parity contradiction for the class without primes, bounding each class by `le_ciSup`
with `Set.finite_range`, the resulting bound E ≥ 1/2, discarding the other moduli by nonnegativity of E
(`iSup_nonneg`), and the final comparison of N/2 with Cx/log x. New here: the class -1, the induction
replacing the image sum, and the single-theorem form.
-/
open Finset Real ElliottHalberstamConjecture

theorem OMA.solution : type_of% @ElliottHalberstamConjecture.elliott_halberstam.variants.friedlander_granville := by
  intro h
  obtain ⟨C, _, b⟩ := h 1 one_pos
  obtain ⟨N, l⟩ := exists_nat_gt (exp (8 * C))
  have o := (one_lt_exp_iff.2 (by linarith)).trans l
  have m := Nat.one_lt_cast.1 o
  have y : 8 * C < log (2 * (N + N) : ℕ) := (lt_log_iff_exp_lt (by positivity)).2 (by simp; linarith)
  have w x q : 0 ≤ E x q := iSup_nonneg fun _ => abs_nonneg _
  have k n (g : n ≤ N) : n / 2 ≤ ∑ q ∈ Icc 1 (2 * (N + n)), E (2 * (N + N)) q := by
    induction' n with n i
    · simp [sum_nonneg, w]
    have e a : _ ≤ E (2 * (N + N)) (2 * (N + n) + 1) := le_ciSup (Set.finite_range _).bddAbove a
    rw [← add_assoc, mul_add_one]
    iterate 2 rw [sum_Icc_succ_top (by omega)]
    push_cast
    linarith [i (by omega), w (2 * (N + N)) (2 * (N + n) + 1 + 1),
      (abs_le.1 (e (-1))).1.trans (sub_le_sub_right (Nat.cast_nonpos.2 (card_eq_zero.2 (filter_false_of_mem fun p r ⟨s, t⟩ => by
        grind [s.eq_two_or_odd, Nat.eq_of_dvd_of_lt_two_mul (by simp) ((ZMod.natCast_eq_zero_iff (p + 1) (2 * (N + n) + 1)).1 (by simp [t])) (by grind)]))) _),
      (abs_le.1 (e (ZMod.unitOfCoprime 2 (by simp)))).2.trans' (sub_le_sub_right (Nat.one_le_cast.2 (card_pos.2 ⟨2, mem_filter.2 ⟨by grind, Nat.prime_two, rfl⟩⟩)) _)]
  have z := (k N le_rfl).trans (b _ (by omega))
  rw [rpow_one, le_div_iff₀ (by linarith)] at z
  push_cast at y z
  nlinarith
