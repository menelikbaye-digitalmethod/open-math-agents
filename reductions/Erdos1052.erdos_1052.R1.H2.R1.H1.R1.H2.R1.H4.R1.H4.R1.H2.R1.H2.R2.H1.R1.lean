import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1

Credit: @aroth01.

The step is: for unitary perfect numbers `n = 2 ^ a * z ^ e * (simple odd primes)` with `32 ∣ e`, `a = 2 mod 4` and
`z` one of the eight primes 23, 37, 41, 53, 61, 71, 79, 83, `a` is bounded. This reduction separates the primes:
* `H1`: `z` is one of 37, 61, 71, 79, 83 (of the conditions on `a` only `a = 2 mod 4` is kept);
* `H2`: `z = 23`, `H3`: `z = 41`, `H4`: `z = 53` (all the conditions of the step are kept).

Why this split. The exact search of the proofs of steps `...H4.R1.H2.R1.H1` and `...H2.R1.H1.R1.H2`, in the form
that needs no bound on `e` (the leaves `2 ^ k * z ^ j - 1` are bounded fiber by fiber), closes for the five primes of
`H1` after 135 to 1346 steps each. For 23, 41 and 53 it has not closed; these need another idea.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

-- H1: z is one of 37, 61, 71, 79, 83.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({37, 61, 71, 79, 83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

-- H2: z = 23.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    n.factorization 23 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

-- H3: z = 41.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

-- H4: z = 53.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h z hz hzmem hS he h20 h28 h4a => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
  have h5 : z = 23 ∨ z = 41 ∨ z = 53 ∨ z ∈ ({37, 61, 71, 79, 83} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rcases h5 with rfl | rfl | rfl | h5
  · exact (h2 n h hS he h20 h28 h4a).trans (le_max_of_le_left (le_max_right _ _))
  · exact (h3 n h hS he h20 h28 h4a).trans (le_max_of_le_right (le_max_left _ _))
  · exact (h4 n h hS he h20 h28 h4a).trans (le_max_of_le_right (le_max_right _ _))
  · exact (h1 n h z hz h5 hS he h4a).trans (le_max_of_le_left (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
