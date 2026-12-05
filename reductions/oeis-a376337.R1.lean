import OMAStatements.S_oeis_a376337

-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction oeis-a376337.R1. The terms `9` and the Mersenne primes satisfy
`φ(k)/2 + 1 = φ(k+1)`: `φ(9)/2 + 1 = 4 = φ(10)` and, for `k = 2^m - 1` prime,
`(2^m - 2)/2 + 1 = 2^(m-1) = φ(2^m)`. This direction is proved below. The converse is split
into the prime case `H1` and the composite case `H2`. -/

namespace OMA.R_oeis_a376337_R1

open OMA.S_oeis_a376337

/-- Prime terms are Mersenne primes. -/
def H1 : Prop := ∀ k : ℕ, IsTerm k → k.Prime → IsMersennePrime k

/-- The only composite term is `9`. -/
def H2 : Prop := ∀ k : ℕ, IsTerm k → ¬ k.Prime → k = 9

theorem nine_isTerm : IsTerm 9 := by
  refine ⟨by norm_num, ?_⟩
  have h9 : Nat.totient 9 = 6 := by decide
  have h10 : Nat.totient 10 = 4 := by decide
  rw [h9, show (9 : ℕ) + 1 = 10 by rfl, h10]
  norm_num

theorem mersenne_isTerm {k : ℕ} (hk : IsMersennePrime k) : IsTerm k := by
  obtain ⟨hp, m, rfl⟩ := hk
  have hm : 2 ≤ m := by
    rcases m with _ | _ | m
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · omega
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine ⟨hp.one_le, ?_⟩
  rw [Nat.totient_prime hp, Nat.sub_add_cancel h1]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  have h2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [pow_succ]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376337.main := by
  intro h1 h2 k
  constructor
  · intro hk
    by_cases hp : k.Prime
    · exact Or.inr (h1 k hk hp)
    · exact Or.inl (h2 k hk hp)
  · rintro (rfl | hk)
    · exact nine_isTerm
    · exact mersenne_isTerm hk

end OMA.R_oeis_a376337_R1
