import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1

-- Credit: @jleguina

/-!
# Eight lonely runners: case split of the prime sieve

Reduction of step
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H1`
(the sieve of Rosenfeld, arXiv:2509.14111, with the setup of Trakulthongchai, arXiv:2511.22427,
for the primes 37, 59, 67, 71, 113): each hypothesis is the same lonely-time statement for
sorted residue tuples `a` (with `a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) on a range of the prime `p`
and of `a 1`; the ranges cover the step, so `main` is a case split.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 37 ∧ 1 ≤ a 1 ∧ a 1 ≤ 18 ∨ p = 59 ∧ 1 ≤ a 1 ∧ a 1 ≤ 29 ∨ p = 67 ∧ 1 ≤ a 1 ∧ a 1 ≤ 2) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 67 ∧ 3 ≤ a 1 ∧ a 1 ≤ 33 ∨ p = 71 ∧ 1 ≤ a 1 ∧ a 1 ≤ 35 ∨ p = 113 ∧ 1 ≤ a 1 ∧ a 1 ≤ 3) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H3 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 113 ∧ 4 ≤ a 1 ∧ a 1 ≤ 14) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 p a hreg h0 hmono h6 y hy he1 he2 h8
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · exact h1 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact h1 _ a (Or.inr (Or.inr (⟨rfl, by omega, by omega⟩))) h0 hmono h6 y hy he1 he2 h8
    exact h2 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h2 _ a (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · exact h2 _ a (Or.inr (Or.inr (⟨rfl, by omega, by omega⟩))) h0 hmono h6 y hy he1 he2 h8
    exact h3 _ a (⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1
