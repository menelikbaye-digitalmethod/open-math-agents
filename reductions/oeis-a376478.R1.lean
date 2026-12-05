import OMAStatements.S_oeis_a376478

-- Reduction oeis-a376478.R1 of A376478 (Graham's conjecture, Guy B2).
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves the "if" direction: sigma(1) = 1, sigma(2) = 3 and
-- sigma(3^m) = (3^(m+1) - 1)/2 = 3^m + floor(3^m / 2).
-- H1, H2: the "only if" direction (the open part), split by parity of k.

namespace OMA.R_oeis_a376478_R1

def H1 : Prop := ∀ k : ℕ, 0 < k → Even k → ArithmeticFunction.sigma 1 k = k + k / 2 → k = 2

def H2 : Prop := ∀ k : ℕ, 0 < k → Odd k → ArithmeticFunction.sigma 1 k = k + k / 2 →
  k = 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ k = 3 ^ m

lemma sigma_three_pow (m : ℕ) : ArithmeticFunction.sigma 1 (3 ^ m) = 3 ^ m + 3 ^ m / 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  have hg : 2 * ∑ k ∈ Finset.range (m + 1), 3 ^ k = 3 ^ (m + 1) - 1 := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ 3 (n + 1)]
      omega
  have hodd : Odd (3 ^ m) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  rw [pow_succ] at hg
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376478.main := by
  intro h1 h2 k hk
  constructor
  · intro hs
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inr (Or.inl (h1 k hk he hs))
    · rcases h2 k hk ho hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | ⟨m, -, rfl⟩)
    · decide
    · decide
    · exact sigma_three_pow m

end OMA.R_oeis_a376478_R1
