import OMAStatements.S_oeis_a393460

-- Reduction oeis-a393460.R1 of A393460: n = p + (reverse of a prime).
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves that 11 has no witness (p in {2,3,5,7}: 9, 8, 6, 4 are not primes) and gives an
-- explicit witness for every other 4 <= n <= 100. H1, H2: a witness exists for every n > 100,
-- split by parity (for even n with p odd, n - p is odd; for p = 2, n - 2 is even).

namespace OMA.R_oeis_a393460_R1

open OMA.S_oeis_a393460

def H1 : Prop := ∀ n : ℕ, 100 < n → Even n → ∃ p, IsWitness n p

def H2 : Prop := ∀ n : ℕ, 100 < n → Odd n → ∃ p, IsWitness n p

lemma no11 : ¬ ∃ p, IsWitness 11 p := by
  rintro ⟨p, hp, hlt, h0, hr⟩
  interval_cases p <;> revert hp h0 hr <;> norm_num [reverseDigits, Nat.ofDigits_cons]

lemma small (n : ℕ) (h4 : 4 ≤ n) (hle : n ≤ 100) (h11 : n ≠ 11) : ∃ p, IsWitness n p := by
  unfold IsWitness
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 ∨ n = 98 ∨ n = 99 ∨ n = 100 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact (h11 rfl).elim
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num [OMA.S_oeis_a393460.reverseDigits, Nat.ofDigits_cons]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393460.main := by
  intro hA hB
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h4, hn⟩
    by_contra h11
    apply hn
    by_cases hle : n ≤ 100
    · exact small n h4 hle h11
    · rcases Nat.even_or_odd n with he | ho
      · exact hA n (by omega) he
      · exact hB n (by omega) ho
  · rintro rfl
    exact ⟨by norm_num, no11⟩

end OMA.R_oeis_a393460_R1
