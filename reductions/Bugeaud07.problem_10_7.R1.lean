import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_7

-- Credit: @PetrouilFan

open Filter

/-!
# Half-length confinement implies the epsilon-over-alpha confinement

H1 asks for the same arbitrarily large non-Pisot alpha but confines the fractional
parts to an interval of length epsilon over twice alpha, strictly stronger than the
requested epsilon over alpha. H2 applies H1 at half the tolerance with M raised to
at least one, so alpha is positive, and then enlarges the interval by arithmetic.
-/

namespace OMA.R_Bugeaud07_problem_10_7_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ α : ℝ, M < α ∧ ¬ IsPisot α ∧
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → Int.fract (α ^ n) ∈ Set.Icc c (c + ε / (2 * α))

def H2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ α : ℝ, M < α ∧ ¬ IsPisot α ∧
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → Int.fract (α ^ n) ∈ Set.Icc c (c + ε / (2 * α))) →
  ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ α : ℝ, M < α ∧ ¬ IsPisot α ∧
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → Int.fract (α ^ n) ∈ Set.Icc c (c + ε / α)

lemma transfer_is_proved : H2 := by
  intro h ε hε M
  obtain ⟨α, hαM, hαnp, c, hc⟩ := h (ε / 2) (by linarith) (max M 1)
  refine ⟨α, ?_, hαnp, c, ?_⟩
  · exact lt_of_le_of_lt (le_max_left M 1) hαM
  · intro n hn
    have hlo := (hc n hn).1
    have hhi := (hc n hn).2
    refine ⟨hlo, ?_⟩
    have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right M 1) (le_of_lt hαM))
    have hdiv : (ε / 2) / (2 * α) ≤ ε / α := by
      rw [show (ε / 2) / (2 * α) = (ε / α) / 4 by ring]
      have hnonneg : 0 ≤ ε / α := div_nonneg (le_of_lt hε) (le_of_lt hαpos)
      linarith
    linarith

theorem main : H1 → H2 → type_of% @Bugeaud07.problem_10_7 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Bugeaud07_problem_10_7_R1
