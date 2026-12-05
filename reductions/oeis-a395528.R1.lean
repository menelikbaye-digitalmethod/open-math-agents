import OMAStatements.S_oeis_a395528

/-!
# OEIS A395528: an integer core for the summation range

The statement sums `T(n, k)` over `1 ≤ k ≤ ⌈√n⌉`, a real square root. `H2` is the same identity with
the integer range `1 ≤ k ≤ isqrt(n - 1) + 1`. `H1` is the bridge: for `n ≥ 1` and
`s = isqrt(n - 1)`, `s^2 ≤ n - 1 < n` gives `s < √n` and `n - 1 < (s + 1)^2` gives `√n ≤ s + 1`,
so `⌈√n⌉ = s + 1` and the two sums agree.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a395528_R1

open OMA.S_oeis_a395528

/-- Integer core: the identity with the summation range `1 ≤ k ≤ Nat.sqrt (n - 1) + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 (Nat.sqrt (n - 1) + 1), T n k = Nat.card (UnlabeledTree n)

/-- Bridge: `⌈√n⌉ = Nat.sqrt (n - 1) + 1` for `n ≥ 1`, so the integer core gives the statement. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.Icc 1 (Nat.sqrt (n - 1) + 1), T n k = Nat.card (UnlabeledTree n)) →
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 ⌈Real.sqrt n⌉₊, T n k = Nat.card (UnlabeledTree n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395528.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a395528_R1
