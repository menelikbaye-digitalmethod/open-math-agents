import FormalConjectures.OEIS.«219055»

-- Reduction OeisA219055.conjecture_2.R1 of Representations of n using prime pairs with prime gaps of 6 — conjecture 2
-- Credit: @alpofreely
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target writes `n = p + (1 + n % 2) * q`, so the two parities ask for two different
-- decompositions: `n = p + q` for even `n` and `n = p + 2 * q` for odd `n`, with `p > q` and
-- `p, q, p - d₁, q + d₂` prime. We split the statement along that line.

namespace OMA.R_OeisA219055_conjecture_2_R1

/-- The even case: every sufficiently large even `n` splits with the coefficient `1 + n % 2 = 1`. -/
def H1 : Prop :=
  ∀ d₁ d₂ : ℤ, 6 ∣ d₁ → 6 ∣ d₂ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∃ p q p' q' : ℕ, q < p ∧ p.Prime ∧ q.Prime ∧ p'.Prime ∧ q'.Prime ∧
        (p : ℤ) - d₁ = p' ∧ (q : ℤ) + d₂ = q' ∧ n = p + (1 + n % 2) * q

/-- The odd case: every sufficiently large odd `n` splits with the coefficient `1 + n % 2 = 2`. -/
def H2 : Prop :=
  ∀ d₁ d₂ : ℤ, 6 ∣ d₁ → 6 ∣ d₂ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      ∃ p q p' q' : ℕ, q < p ∧ p.Prime ∧ q.Prime ∧ p'.Prime ∧ q'.Prime ∧
        (p : ℤ) - d₁ = p' ∧ (q : ℤ) + d₂ = q' ∧ n = p + (1 + n % 2) * q

theorem main : H1 → H2 → type_of% @OeisA219055.conjecture_2 := by
  intro h1 h2 d₁ d₂ hd₁ hd₂
  obtain ⟨N₁, hN₁⟩ := h1 d₁ d₂ hd₁ hd₂
  obtain ⟨N₂, hN₂⟩ := h2 d₁ d₂ hd₁ hd₂
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · exact hN₁ n (le_trans (le_max_left _ _) hn) he
  · exact hN₂ n (le_trans (le_max_right _ _) hn) ho

end OMA.R_OeisA219055_conjecture_2_R1
