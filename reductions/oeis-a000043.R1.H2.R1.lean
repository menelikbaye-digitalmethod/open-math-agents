import OMAReductions.R_oeis_a000043_R1

namespace OMA.R_oeis_a000043_R1_H2_R1


/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 < k → (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2] → ((2 ^ k - 1).Prime ∨ ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] → ((2 ^ p - 1).Prime ∨ ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1))

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000043_R1_H2_R1
