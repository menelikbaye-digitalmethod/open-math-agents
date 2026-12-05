import OMAStatements.S_oeis_a073409

namespace OMA.R_oeis_a073409_R1

open OMA.S_oeis_a073409

/-- The proposed prime satisfies the Bernoulli congruence property for every positive `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (a n) ∈ {r : ℕ | r.Prime ∧ r ≤ 2*n+1 ∧
    ((r:ℤ)*(bernoulli (2*n)).num ≡ -((bernoulli (2*n)).den:ℤ) [ZMOD (r:ℤ)^2])}

/-- Every prime satisfying the Bernoulli congruence property is at most `a n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r ∈ {r : ℕ | r.Prime ∧ r ≤ 2*n+1 ∧
    ((r:ℤ)*(bernoulli (2*n)).num ≡ -((bernoulli (2*n)).den:ℤ) [ZMOD (r:ℤ)^2])}, r ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073409.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a073409_R1
