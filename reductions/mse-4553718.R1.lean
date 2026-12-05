import OMAStatements.S_mse_4553718

namespace OMA.R_mse_4553718_R1

open OMA.S_mse_4553718

/-- The multiplicative order of `2` modulo `2n - 1` is a positive return time. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → orderOf (2 : ZMod (2 * n - 1)) ∈ {k : ℕ | 0 < k ∧ colorsReturn n k}

/-- Every positive return time is bounded below by that multiplicative order. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ k ∈ {k : ℕ | 0 < k ∧ colorsReturn n k}, orderOf (2 : ZMod (2 * n - 1)) ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_mse_4553718.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_mse_4553718_R1
