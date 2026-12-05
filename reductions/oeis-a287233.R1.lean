import OMAStatements.S_oeis_a287233

/-!
# OEIS A287233: an integer core with `Nat.log 3`

The statement asks for a real `k > 0` with `#{x : s(x) = 2m} = O((log 2m)^k)`. `H2` is the integer
core: natural `k ≥ 1` and `C` with `#{x : s(x) = 2m} ≤ C (log₃ 2m)^k` eventually, where
`log₃ = Nat.log 3`. `H1` is the bridge: `3^(log₃ 2m) ≤ 2m` and `log 3 > 1` give
`log₃ 2m ≤ log 2m`, which yields the `O`-bound with constant `C`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a287233_R1

open OMA.S_oeis_a287233

/-- Integer core: natural `k ≥ 1` and `C` with `#{x : s(x) = 2m} ≤ C (Nat.log 3 (2m))^k` eventually. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ C : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
    Set.ncard {x : ℕ | s x = 2 * m} ≤ C * Nat.log 3 (2 * m) ^ k

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∃ k : ℕ, 0 < k ∧ ∃ C : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
    Set.ncard {x : ℕ | s x = 2 * m} ≤ C * Nat.log 3 (2 * m) ^ k) →
  ∃ k : ℝ, 0 < k ∧
    (fun m : ℕ => (Set.ncard {x : ℕ | s x = 2 * m} : ℝ)) =O[Filter.atTop]
      fun m : ℕ => Real.log (2 * (m : ℝ)) ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287233.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a287233_R1
