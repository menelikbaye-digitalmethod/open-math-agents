import OMAStatements.S_oeis_a087716

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a087716_R1

open OMA.S_oeis_a087716

private def inTable (n : ℕ) : Prop := n ∈ ({341, 1387, 2047, 4681, 13747} : Set ℕ)

private def inRange (i j q : ℕ) : Prop := q.Prime ∧ Nat.nth Nat.Prime i < q ∧
  q < (Nat.nth Nat.Prime (i + 1)) ^ 2 ∧ 0 < j ∧ j < Nat.nth Nat.Prime (i + 1)

private theorem nth_three : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 7)

private theorem nth_four : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 11)

private theorem nth_five : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 13)

private theorem primorial_seven : primorial 7 = 210 := by decide
private theorem primorial_eleven : primorial 11 = 2310 := by decide

private theorem witness_341 : IsTerm 341 := by
  refine ⟨⟨by decide, Nat.not_prime_of_mul_eq (show 11 * 31 = 341 by decide) (by decide) (by decide), ?_⟩, 3, 2, 79, by decide, ?_, ?_, by decide, ?_, Or.inr ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (show (2 : ZMod 341) ^ 340 = 1 by reduce_mod_char)
  all_goals norm_num [nth_three, nth_four, primorial_seven]

private theorem witness_1387 : IsTerm 1387 := by
  refine ⟨⟨by decide, Nat.not_prime_of_mul_eq (show 19 * 73 = 1387 by decide) (by decide) (by decide), ?_⟩, 3, 7, 83, by decide, ?_, ?_, by decide, ?_, Or.inr ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (show (2 : ZMod 1387) ^ 1386 = 1 by reduce_mod_char)
  all_goals norm_num [nth_three, nth_four, primorial_seven]

private theorem witness_2047 : IsTerm 2047 := by
  refine ⟨⟨by decide, Nat.not_prime_of_mul_eq (show 23 * 89 = 2047 by decide) (by decide) (by decide), ?_⟩, 3, 10, 53, by decide, ?_, ?_, by decide, ?_, Or.inr ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (show (2 : ZMod 2047) ^ 2046 = 1 by reduce_mod_char)
  all_goals norm_num [nth_three, nth_four, primorial_seven]

private theorem witness_4681 : IsTerm 4681 := by
  refine ⟨⟨by decide, Nat.not_prime_of_mul_eq (show 31 * 151 = 4681 by decide) (by decide) (by decide), ?_⟩, 4, 2, 61, by decide, ?_, ?_, by decide, ?_, Or.inl ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (show (2 : ZMod 4681) ^ 4680 = 1 by reduce_mod_char)
  all_goals norm_num [nth_four, nth_five, primorial_eleven]

private theorem witness_13747 : IsTerm 13747 := by
  refine ⟨⟨by decide, Nat.not_prime_of_mul_eq (show 59 * 233 = 13747 by decide) (by decide) (by decide), ?_⟩, 4, 6, 113, by decide, ?_, ?_, by decide, ?_, Or.inr ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (show (2 : ZMod 13747) ^ 13746 = 1 by reduce_mod_char)
  all_goals norm_num [nth_four, nth_five, primorial_eleven]

/-- A finite certificate for the 150 one-based indices checked in the OEIS entry. -/
def H1 : Prop := ∀ n i j q : ℕ, i < 150 → inRange i j q → IsPsp2 n →
  ((n : ℤ) = (j : ℤ) * (primorial (Nat.nth Nat.Prime i) : ℤ) + q ∨
   (n : ℤ) = (j : ℤ) * (primorial (Nat.nth Nat.Prime i) : ℤ) - q) → inTable n

/-- Exclude plus-sign pseudoprimes beyond the finite range. -/
def H2 : Prop := ∀ n i j q : ℕ, 150 ≤ i → inRange i j q →
  (n : ℤ) = (j : ℤ) * (primorial (Nat.nth Nat.Prime i) : ℤ) + q → ¬ IsPsp2 n

/-- Exclude minus-sign pseudoprimes beyond the finite range. -/
def H3 : Prop := ∀ n i j q : ℕ, 150 ≤ i → inRange i j q →
  (n : ℤ) = (j : ℤ) * (primorial (Nat.nth Nat.Prime i) : ℤ) - q → ¬ IsPsp2 n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a087716.main := by
  intro h₁ h₂ h₃
  ext n
  change IsTerm n ↔ inTable n
  constructor
  · rintro ⟨hpsp, i, j, q, hq, hlo, hhi, hj, hjhi, hsign⟩
    have hin : inRange i j q := ⟨hq, hlo, hhi, hj, hjhi⟩
    by_cases hi : i < 150
    · exact h₁ n i j q hi hin hpsp hsign
    · rcases hsign with hp | hm
      · exact (h₂ n i j q (by omega) hin hp hpsp).elim
      · exact (h₃ n i j q (by omega) hin hm hpsp).elim
  · intro hn
    simp only [inTable, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact witness_341
    · exact witness_1387
    · exact witness_2047
    · exact witness_4681
    · exact witness_13747

end OMA.R_oeis_a087716_R1
