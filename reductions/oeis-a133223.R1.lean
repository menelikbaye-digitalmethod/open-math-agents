import OMAStatements.S_oeis_a133223

/-! Reduction of A133223 (Chai Wah Wu conjecture: for s > 10 with 3 not dividing s, there is a prime with decimal digits in {2, 3} and digit sum s) to the finite range 10 < s ≤ 150 and the open tail s > 150 with last digit fixed to 3. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a133223_R1

/-- The finite range 10 < s ≤ 150. -/
def H1 : Prop := ∀ s : ℕ, 10 < s → s ≤ 150 → ¬ 3 ∣ s →
    ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3) ∧ (Nat.digits 10 p).sum = s

/-- The open tail s > 150, reduced to primes ending in digit 3 (p = 10 * q + 3). -/
def H2 : Prop := ∀ s : ℕ, 150 < s → ¬ 3 ∣ s →
    ∃ q : ℕ, (10 * q + 3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = s - 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133223.main := by
  intro h1 h2 s hs h3
  rcases Nat.lt_or_ge 150 s with h | h
  · rcases h2 s h h3 with ⟨q, hprime, hdigs, hsum⟩
    refine ⟨10 * q + 3, hprime, ?_, ?_⟩
    · rw [Nat.digits_def' (by omega : 2 ≤ 10) (by omega)]
      have hmod : (10 * q + 3) % 10 = 3 := by omega
      have hdiv : (10 * q + 3) / 10 = q := by omega
      rw [hmod, hdiv]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inr rfl
      · exact hdigs d hd'
    · rw [Nat.digits_def' (by omega : 2 ≤ 10) (by omega)]
      have hmod : (10 * q + 3) % 10 = 3 := by omega
      have hdiv : (10 * q + 3) / 10 = q := by omega
      rw [hmod, hdiv, List.sum_cons, hsum]
      omega
  · exact h1 s hs h h3

end OMA.R_oeis_a133223_R1
