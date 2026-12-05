import FormalConjectures.ErdosProblems.«349»

/-! Reduction R2 of Erdős Problem 349's floor-parity variant, complementary to the modular
remainder reduction R1.  H1 supplies a seed even term, H2 is the strict successor/amplification
core, and H3 is the pure order-theoretic iteration principle producing infinitely many indices. -/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2

/-- Seed core: at least one index has an even floor term. -/
def H1 : Prop :=
  ∃ n : ℕ, n ∈ {n | Even ⌊(3/2 : ℝ) ^ n⌋}

/-- Amplification core: every even-term index has a strictly larger even-term index. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ {n | Even ⌊(3/2 : ℝ) ^ n⌋} →
    ∃ n' : ℕ, n' ∈ {n | Even ⌊(3/2 : ℝ) ^ n⌋} ∧ n < n'

/-- Pure iteration principle: a seeded strictly extensible chain of even-term indices is infinite. -/
def H3 : Prop :=
  (∃ n : ℕ, n ∈ {n | Even ⌊(3/2 : ℝ) ^ n⌋}) →
  (∀ n : ℕ, n ∈ {n | Even ⌊(3/2 : ℝ) ^ n⌋} →
    ∃ n' : ℕ, n' ∈ {n | Even ⌊(3/2 : ℝ) ^ n⌋} ∧ n < n') →
  {n | Even ⌊(3/2 : ℝ) ^ n⌋}.Infinite

theorem main : H1 → H2 → H3 → type_of% @Erdos349.erdos_349.variants.floor_3_halves_even := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2
