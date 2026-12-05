import OMAStatements.S_oeis_a154940

-- Reduction oeis-a154940.R2 of A154940: Number of ways to express n as the sum of an odd prime, a Lucas number and a Catalan number.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a154940_R2

open OMA.S_oeis_a154940

private theorem lucas_add_three_mod_two (s : ℕ) : lucas (s + 3) % 2 = lucas s % 2 := by
  have h₂ : lucas (s + 2) = lucas (s + 1) + lucas s := rfl
  have h₃ : lucas (s + 3) = lucas (s + 2) + lucas (s + 1) := rfl
  omega

private theorem lucas_mod_two (s : ℕ) : lucas s % 2 = if 3 ∣ s then 0 else 1 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hs : s < 3
    · interval_cases s <;> norm_num [lucas]
    · have hsub : s - 3 + 3 = s := by omega
      have hdiv : 3 ∣ s - 3 ↔ 3 ∣ s := by omega
      calc
        lucas s % 2 = lucas (s - 3 + 3) % 2 := by rw [hsub]
        _ = lucas (s - 3) % 2 := lucas_add_three_mod_two (s - 3)
        _ = if 3 ∣ s then 0 else 1 := by
          rw [ih (s - 3) (by omega)]
          simp only [hdiv]

private theorem odd_shift_iff
    (hcatalan : ∀ t : ℕ, catalan t % 2 = 1 ↔ ∃ k : ℕ, t + 1 = 2 ^ k) (s t : ℕ) :
    (lucas s + catalan t) % 2 = 1 ↔ ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) := by
  have hl := lucas_mod_two s
  have hc := hcatalan t
  by_cases hs : 3 ∣ s <;> by_cases ht : ∃ k : ℕ, t + 1 = 2 ^ k <;>
    simp [hs, ht] at hl hc ⊢ <;> omega

private theorem representation_of_prime_residual {n s t : ℕ}
    (hp : (n - (lucas s + catalan t)).Prime)
    (hparity : (lucas s + catalan t) % 2 ≠ n % 2) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  have hp₂ := hp.two_le
  exact ⟨n - (lucas s + catalan t), s, t, hp, Nat.odd_iff.mpr (by omega), by omega⟩

/-- Catalan parity, the p = 2 case of Deutsch and Sagan, Congruences for Catalan
and Motzkin numbers and related sequences, J. Number Theory 117 (2006), 191–215. -/
def H1 : Prop :=
  ∀ t : ℕ, catalan t % 2 = 1 ↔ ∃ k : ℕ, t + 1 = 2 ^ k

/-- For even inputs, a Lucas index divisible by three pairs with a Catalan
index one below a power of two. The other Lucas indices use the other Catalan indices. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n % 2 = 0 → ∃ s t : ℕ,
    ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

/-- For odd inputs, a Lucas index divisible by three uses a Catalan index
outside the power-of-two pattern. The other Lucas indices use the power-of-two pattern. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n % 2 = 1 → ∃ s t : ℕ,
    ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a154940.main := by
  intro hcatalan heven hodd n hn
  rcases Nat.mod_two_eq_zero_or_one n with h₀ | h₁
  · obtain ⟨s, t, hadmissible, hp⟩ := heven n hn h₀
    have hshift := (odd_shift_iff hcatalan s t).mpr hadmissible
    exact representation_of_prime_residual hp (by omega)
  · obtain ⟨s, t, hadmissible, hp⟩ := hodd n hn h₁
    apply representation_of_prime_residual hp
    intro hwrong
    have hw := (odd_shift_iff hcatalan s t).mp (hwrong.trans h₁)
    tauto

end OMA.R_oeis_a154940_R2
