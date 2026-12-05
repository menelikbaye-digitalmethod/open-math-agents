import FormalConjectures.ErdosProblems.«358»

-- Credit: @Oceanswave

namespace OMA.R_Erdos358_erdos_358_variants_prime_set_R1

/-- Lossless prefix-sum difference multiplicity reduction of Erdős Problem #358 (prime-set variant):
bijects consecutive odd-prime interval sums `n = ∑_{i=u}^v p_i` (`1 ≤ u ≤ v`) with single-index
starting positions `a = u - 1` satisfying `P(a) + n = P(b)` for prefix sums
`P(m) = ∑_{i=1}^m p_i`, and eliminates `Filter.limsup`, `ℕ∞`, `Nat.card`, and the tail quantifier `∀ N`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : Finset ℕ, s.card = k ∧
        ∀ a ∈ s, ∃ b : ℕ, (∑ i ∈ Finset.Icc 1 a, Nat.nth Nat.Prime i) + n =
          ∑ i ∈ Finset.Icc 1 b, Nat.nth Nat.Prime i) →
  Filter.atTop.limsup (fun n ↦ (Erdos358.f (Nat.nth Nat.Prime) n : ℕ∞)) = ⊤

/-- Arbitrarily high multiplicity of differences among prefix sums of odd primes. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ a ∈ s, ∃ b : ℕ, (∑ i ∈ Finset.Icc 1 a, Nat.nth Nat.Prime i) + n =
        ∑ i ∈ Finset.Icc 1 b, Nat.nth Nat.Prime i

theorem main : H1 → H2 → type_of% @Erdos358.erdos_358.variants.prime_set :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos358_erdos_358_variants_prime_set_R1
