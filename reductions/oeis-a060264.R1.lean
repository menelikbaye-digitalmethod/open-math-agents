import OMAStatements.S_oeis_a060264

namespace OMA.R_oeis_a060264_R1

open OMA.S_oeis_a060264

/-- The proposed prime has injective squares on the required interval for every `n > 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → (a n) ∈ {p : ℕ | p.Prime ∧ Set.InjOn (fun i : ℕ => i ^ 2 % p) (Set.Icc 1 n)}

/-- Every prime with injective squares on the required interval is bounded below by `a n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∀ p ∈ {p : ℕ | p.Prime ∧ Set.InjOn (fun i : ℕ => i ^ 2 % p) (Set.Icc 1 n)}, a n ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060264.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a060264_R1
