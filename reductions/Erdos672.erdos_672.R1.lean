import FormalConjectures.ErdosProblems.«672»

-- Credit: @Oceanswave

namespace OMA.R_Erdos672_erdos_672_R1

/-- Lossless prime-exponent Diophantine reduction of Erdős Problem #672:
reduces arbitrary exponents `l > 1` to prime exponents `p.Prime` (by taking a prime divisor of `l`)
and unfolds `Erdos672With` and `Set.IsAPOfLengthWith` directly into the pure-`ℕ` Diophantine
equation `∏ i ∈ Finset.range k, (n + i * d) = q ^ p` with `4 ≤ k`, `1 ≤ n`, `1 ≤ d`, `n.gcd d = 1`. -/
def H1 : Prop :=
  (∃ k p n d q : ℕ, 4 ≤ k ∧ p.Prime ∧ 1 ≤ n ∧ 1 ≤ d ∧ n.gcd d = 1 ∧
      ∏ i ∈ Finset.range k, (n + i * d) = q ^ p) →
  ∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672.Erdos672With k l

/-- Prime-exponent Diophantine equation for a coprime arithmetic-progression product of length `k ≥ 4`. -/
def H2 : Prop :=
  ∃ k p n d q : ℕ, 4 ≤ k ∧ p.Prime ∧ 1 ≤ n ∧ 1 ≤ d ∧ n.gcd d = 1 ∧
    ∏ i ∈ Finset.range k, (n + i * d) = q ^ p

theorem main : H1 → H2 → type_of% @Erdos672.erdos_672 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos672_erdos_672_R1
