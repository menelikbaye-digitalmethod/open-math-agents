import FormalConjectures.ErdosProblems.«1209»

/-! A sieve-scale reduction of Erdős Problem 1209(iii)(d), complementary to the mod-4 and
odd-prime obstruction reduction R1.  H1 is the small-prime sieve core: one fixed shift `n` has
infinitely many levels `k` at which no prime `p ≤ k` has square dividing `n + 2^(2^k)`.  H2 is
the large-prime tail core, escalating that small-prime control to all prime squares.  H3 is the
final squarefree-characterization and infinite-set transfer. -/

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2

/-- Small-prime sieve core: some fixed shift `n` has an infinite set of levels at which every
small prime `p ≤ k` fails to divide `n + 2^(2^k)` with multiplicity at least two. -/
def H1 : Prop :=
  ∃ n : ℕ, ∃ K : Set ℕ, K.Infinite ∧ ∀ k ∈ K,
    ∀ p : ℕ, p.Prime → p ≤ k → ¬ (p ^ 2 ∣ n + 2 ^ (2 ^ k))

/-- Large-prime tail core: small-prime sieve control can be escalated to exclusion of every
prime-square divisor at infinitely many levels for the same fixed shift. -/
def H2 : Prop :=
  (∃ n : ℕ, ∃ K : Set ℕ, K.Infinite ∧ ∀ k ∈ K,
    ∀ p : ℕ, p.Prime → p ≤ k → ¬ (p ^ 2 ∣ n + 2 ^ (2 ^ k))) →
  ∃ n : ℕ, ∃ K : Set ℕ, K.Infinite ∧ ∀ k ∈ K,
    ∀ p : ℕ, p.Prime → ¬ (p ^ 2 ∣ n + 2 ^ (2 ^ k))

/-- Squarefree transfer: absence of all prime-square divisors at infinitely many levels gives
the required infinite squarefree index set. -/
def H3 : Prop :=
  (∃ n : ℕ, ∃ K : Set ℕ, K.Infinite ∧ ∀ k ∈ K,
    ∀ p : ℕ, p.Prime → ¬ (p ^ 2 ∣ n + 2 ^ (2 ^ k))) →
  ∃ n : ℕ, {k : ℕ | Squarefree (n + 2 ^ (2 ^ k))}.Infinite

theorem main : H1 → H2 → H3 → type_of% @Erdos1209.erdos_1209.parts.iii.d := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2
