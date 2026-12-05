import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1

-- Credit: @jleguina

/-!
# Eight lonely runners: case split of the prime sieve

Reduction of step
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H2`
(the sieve of Rosenfeld, arXiv:2509.14111, with the setup of Trakulthongchai, arXiv:2511.22427,
for the primes 47, 61, 73, 101, 107, 131, 157): each hypothesis is the same lonely-time statement for
sorted residue tuples `a` (with `a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) on a range of the prime `p`
and of `a 1`; the ranges cover the step, so `main` is a case split.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 47 ∧ 1 ≤ a 1 ∧ a 1 ≤ 23 ∨ p = 61 ∧ 1 ≤ a 1 ∧ a 1 ≤ 30 ∨ p = 73 ∧ 1 ≤ a 1 ∧ a 1 ≤ 36 ∨ p = 101 ∧ 1 ≤ a 1 ∧ a 1 ≤ 50 ∨ p = 107 ∧ 1 ≤ a 1 ∧ a 1 ≤ 39) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 107 ∧ 40 ≤ a 1 ∧ a 1 ≤ 53 ∨ p = 131 ∧ 1 ≤ a 1 ∧ a 1 ≤ 65 ∨ p = 157 ∧ 1 ≤ a 1 ∧ a 1 ≤ 1) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H3 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 157 ∧ 2 ≤ a 1 ∧ a 1 ≤ 12) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H4 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 157 ∧ 13 ≤ a 1 ∧ a 1 ≤ 78) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 p hp a h0 hmono h6 y hy he1 he2 h8
  have hlo : 1 ≤ a 1 := by have := hmono (show (0 : Fin 7) ≤ 1 by decide); omega
  have hhi : a 1 ≤ p / 2 := le_trans (hmono (show (1 : Fin 7) ≤ 6 by decide)) h6
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 40 with hc | hc
    · exact h1 _ a (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, by omega, by omega⟩))))) h0 hmono h6 y hy he1 he2 h8
    exact h2 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h2 _ a (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact h2 _ a (Or.inr (Or.inr (⟨rfl, by omega, by omega⟩))) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact h3 _ a (⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
    exact h4 _ a (⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1
