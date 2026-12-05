import OMAStatements.S_oeis_a023193

namespace OMA.R_oeis_a023193_R1

open OMA.S_oeis_a023193

/-- The proposed window width admits infinitely many starting points for every positive `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n) ∈
    {k : ℕ | {x : ℕ | k ≤ Nat.primeCounting (x + n) - Nat.primeCounting x}.Infinite}

/-- Every infinitely repeatable window width is bounded by the proposed width. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k ∈
    {k : ℕ | {x : ℕ | k ≤ Nat.primeCounting (x + n) - Nat.primeCounting x}.Infinite},
    k ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023193.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a023193_R1
