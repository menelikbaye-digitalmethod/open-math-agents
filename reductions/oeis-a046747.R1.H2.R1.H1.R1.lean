import OMAReductions.R_oeis_a046747_R1_H2_R1

-- Reduction oeis-a046747.R1.H2.R1.H1.R1 of step oeis-a046747.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Counting-Inequality Reduction for Dependent Boolean Rectangular Matrices (`oeis-a046747`)

Eliminates `ε > 0`, `∀ᶠ`, and real multiplication from the 2nd-level step
`OMA.R_oeis_a046747_R1_H2_R1.H1`, reducing `((dependent.card * 2^(n+1) : ℕ) : ℝ) ≤ ε * (2 * (n+2).choose 2 * 2^((n+1)*n) : ℕ)`
to the exact natural-number inequality `k * (dependent.card * 2 ^ (n + 1)) ≤ 2 * (n + 2).choose 2 * 2 ^ ((n + 1) * n)`
for every integer `k ≥ 1`.
-/

namespace OMA.R_oeis_a046747_R1_H2_R1_H1_R1

open Finset Filter
open scoped Classical

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let dependent := univ.filter fun B : Fin n → Row =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => embed (B i))
    k * (dependent.card * 2^(n+1)) ≤ 2 * (n+2).choose 2 * 2^((n+1)*n)) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let dependent := univ.filter fun B : Fin n → Row =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => embed (B i))
    ((dependent.card * 2^(n+1) : ℕ) : ℝ) ≤ ε * (2 * (n+2).choose 2 * 2^((n+1)*n) : ℕ))

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let dependent := univ.filter fun B : Fin n → Row =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => embed (B i))
    k * (dependent.card * 2^(n+1)) ≤ 2 * (n+2).choose 2 * 2^((n+1)*n)

theorem main : H1 → H2 → OMA.R_oeis_a046747_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a046747_R1_H2_R1_H1_R1
