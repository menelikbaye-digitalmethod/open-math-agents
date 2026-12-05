import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R4

open SimpleGraph

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1

def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ i j k, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (¬ ∃ w, H.Adj (x i) w ∧ H.Adj w (x (i + 1))) ∧
        (¬ ∃ w, H.Adj (x j) w ∧ H.Adj w (x (j + 1))) ∧
        (¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1)))) →
    (∀ v a b c d, H.Adj v a → H.Adj v b → H.Adj a b → H.Adj v c → H.Adj v d → H.Adj c d →
      c = a ∨ c = b) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ i j k, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (¬ ∃ w, H.Adj (x i) w ∧ H.Adj w (x (i + 1))) ∧
        (¬ ∃ w, H.Adj (x j) w ∧ H.Adj w (x (j + 1))) ∧
        (¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1)))) →
    (∃ v a b c d, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b ∧ H.Adj v c ∧ H.Adj v d ∧ H.Adj c d ∧
      c ≠ a ∧ c ≠ b) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4.H2 := by
  intro h1 h2 W H _ _ hne hdeg hc4 hv hcyc
  by_cases hS : ∀ v a b c d, H.Adj v a → H.Adj v b → H.Adj a b → H.Adj v c → H.Adj v d →
      H.Adj c d → c = a ∨ c = b
  · exact h1 W H hne hdeg hc4 hv hcyc hS
  · push_neg at hS
    obtain ⟨v, a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hS
    exact h2 W H hne hdeg hc4 hv hcyc ⟨v, a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1
