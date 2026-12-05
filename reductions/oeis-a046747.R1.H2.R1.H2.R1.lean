import OMAReductions.R_oeis_a046747_R1_H2_R1

-- Reduction oeis-a046747.R1.H2.R1.H2.R1 of step oeis-a046747.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator & `Nat.choose`-Free Reduction of Boolean Span Hits (`oeis-a046747`)

Reduces `OMA.R_oeis_a046747_R1_H2_R1.H2` (`∑_{B ∈ independent} (hits B).card ≤ ε * 2 * C(n+2, 2) * 2^((n+1)*n)`)
completely out of outer `ε > 0`, `∀ᶠ`, and `Nat.choose` using the exact identity
`2 * (n + 2).choose 2 = (n + 2) * (n + 1)`: it suffices that for every integer `m ≥ 1`,
eventually `m * ∑ B ∈ independent, (hits B).card ≤ (n + 2) * (n + 1) * 2 ^ ((n + 1) * n)`.
-/

namespace OMA.R_oeis_a046747_R1_H2_R1_H2_R1

open Finset Filter OMA.S_oeis_a046747
open scoped Classical

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let independent := univ.filter fun B : Fin n → Row =>
      LinearIndependent ℝ (fun i => embed (B i))
    let hits (B : Fin n → Row) := univ.filter fun y : Row =>
      y ≠ (fun _ => false) ∧ (∀ i, y ≠ B i) ∧
      embed y ∈ Submodule.span ℝ (Set.range (fun i => embed (B i))) ∧
      (∀ j, (∀ i, B i j = false) → y j = true) ∧
      ∀ j k, j ≠ k → (∀ i, B i j = B i k) → y j ≠ y k
    m * (∑ B ∈ independent, (hits B).card) ≤ (n + 2) * (n + 1) * 2 ^ ((n + 1) * n)) →
  (
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let Row := Fin (n+1) → Bool
      let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
      let independent := univ.filter fun B : Fin n → Row =>
        LinearIndependent ℝ (fun i => embed (B i))
      let hits (B : Fin n → Row) := univ.filter fun y : Row =>
        y ≠ (fun _ => false) ∧ (∀ i, y ≠ B i) ∧
        embed y ∈ Submodule.span ℝ (Set.range (fun i => embed (B i))) ∧
        (∀ j, (∀ i, B i j = false) → y j = true) ∧
        ∀ j k, j ≠ k → (∀ i, B i j = B i k) → y j ≠ y k
      ((∑ B ∈ independent, (hits B).card : ℕ) : ℝ) ≤ ε * (2 * (n+2).choose 2 * 2^((n+1)*n) : ℕ)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    let Row := Fin (n+1) → Bool
    let embed (r : Row) : Fin (n+1) → ℝ := fun j => if r j then 1 else 0
    let independent := univ.filter fun B : Fin n → Row =>
      LinearIndependent ℝ (fun i => embed (B i))
    let hits (B : Fin n → Row) := univ.filter fun y : Row =>
      y ≠ (fun _ => false) ∧ (∀ i, y ≠ B i) ∧
      embed y ∈ Submodule.span ℝ (Set.range (fun i => embed (B i))) ∧
      (∀ j, (∀ i, B i j = false) → y j = true) ∧
      ∀ j k, j ≠ k → (∀ i, B i j = B i k) → y j ≠ y k
    m * (∑ B ∈ independent, (hits B).card) ≤ (n + 2) * (n + 1) * 2 ^ ((n + 1) * n)

theorem main : H1 → H2 → OMA.R_oeis_a046747_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a046747_R1_H2_R1_H2_R1
