import OMAStatements.S_oeis_a068494

-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction oeis-a068494.R1. For `n > 2`, primes satisfy `n % φ(n) = 1`, since
`φ(p) = p - 1`; this direction is proved below. The converse (a form of Lehmer's totient
problem) is split into three cases: even `n`, `n` with a repeated prime factor, and odd
squarefree `n`. -/

namespace OMA.R_oeis_a068494_R1

/-- Even case of the converse. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → n % Nat.totient n = 1 → Nat.Prime n

/-- Non-squarefree case of the converse. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → ¬ Squarefree n → n % Nat.totient n = 1 → Nat.Prime n

/-- Odd squarefree case of the converse (the core of Lehmer's totient problem). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → Squarefree n → n % Nat.totient n = 1 → Nat.Prime n

theorem prime_mod_totient {n : ℕ} (hn : 2 < n) (hp : Nat.Prime n) :
    n % Nat.totient n = 1 := by
  rw [Nat.totient_prime hp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a068494.main := by
  intro h1 h2 h3 n hn
  constructor
  · intro h
    by_cases hsq : Squarefree n
    · rcases Nat.even_or_odd n with he | ho
      · exact h1 n hn he h
      · exact h3 n hn ho hsq h
    · exact h2 n hn hsq h
  · exact prime_mod_totient hn

end OMA.R_oeis_a068494_R1
