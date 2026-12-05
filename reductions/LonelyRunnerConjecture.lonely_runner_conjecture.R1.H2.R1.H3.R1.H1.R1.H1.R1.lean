import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1

-- Credit: @jleguina

/-!
# Eight lonely runners: case split of the prime sieve

Reduction of step
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H1.R1.H1`
(the sieve of Rosenfeld, arXiv:2509.14111, with the setup of Trakulthongchai, arXiv:2511.22427,
for the primes 79, 89, 97, 103): each hypothesis is the same lonely-time statement for
sorted residue tuples `a` (with `a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) on a range of the prime `p`
and of `a 1`; the ranges cover the step, so `main` is a case split.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 79 ∧ 1 ≤ a 1 ∧ a 1 ≤ 39 ∨ p = 89 ∧ 1 ≤ a 1 ∧ a 1 ≤ 12) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 89 ∧ 13 ≤ a 1 ∧ a 1 ≤ 44 ∨ p = 97 ∧ 1 ≤ a 1 ∧ a 1 ≤ 16) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H3 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 97 ∧ 17 ≤ a 1 ∧ a 1 ≤ 48 ∨ p = 103 ∧ 1 ≤ a 1 ∧ a 1 ≤ 20) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 p a hreg h0 hmono h6 y hy he1 he2 h8
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · exact h1 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact h1 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
    exact h2 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 17 with hc | hc
    · exact h2 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
    exact h3 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h3 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1
