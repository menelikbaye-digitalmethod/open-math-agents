import OMAStatements.S_mo_100816
import Mathlib

/-! An eventual exponential lower bound with every integer base gives `ω(k ^ n)`:
`k ^ n = o((k + 1) ^ n)` and `(k + 1) ^ n = O(|A n|)`. `H2` asks for the lower bound
`k ^ n ≤ |A n|` eventually, for every `k`; `H1` is the bridge to the little-o form. -/

-- Credit: @dogaozden

namespace OMA.R_mo_100816_R1
open OMA.S_mo_100816 Filter Asymptotics

/-- Bridge: eventual exponential lower bounds for every base give `k ^ n = o(|A n|)`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → (k : ℝ) ^ n ≤ ((A n).ncard : ℝ)) →
    ∀ k : ℕ, (fun n : ℕ => (k : ℝ) ^ n) =o[atTop] (fun n : ℕ => ((A n).ncard : ℝ))

/-- For every `k`, eventually `|A n| ≥ k ^ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → (k : ℝ) ^ n ≤ ((A n).ncard : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_100816.main := fun h1 h2 => h1 h2

end OMA.R_mo_100816_R1
