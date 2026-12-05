import OMAStatements.S_erdos_589
import Mathlib

/-! The `o(n)` part follows from the `O(n ^ (5/6 + ε))` part: take `ε = 1/12` and use
`n ^ (11/12) = o(n)`. `H2` is the lower bound together with the power upper bound; `H1` is the
bridge from the power upper bound to `g(n) = o(n)`. -/

-- Credit: @dogaozden

namespace OMA.R_erdos_589_R1
open OMA.S_erdos_589 Filter Asymptotics

/-- Bridge: a power-saving upper bound `g(n) = O(n ^ (5/6 + ε))` for all `ε > 0` gives `g(n) = o(n)`. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => (g n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 6 + ε))) →
    (fun n : ℕ => (g n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))

/-- The lower bound `c √n log n ≤ g(n)` and the upper bound `g(n) = O(n ^ (5/6 + ε))`. -/
def H2 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.sqrt n * Real.log n ≤ (g n : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => (g n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 6 + ε)))

theorem main : H1 → H2 → type_of% @OMA.S_erdos_589.main :=
  fun h1 h2 => ⟨h2.1, h1 h2.2, h2.2⟩

end OMA.R_erdos_589_R1
