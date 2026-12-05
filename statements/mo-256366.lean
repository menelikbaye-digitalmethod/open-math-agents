import Mathlib

/-!
# What is the least dimension for the minor bound?

Source: Turbo, MathOverflow 256366, https://mathoverflow.net/q/256366 (CC BY-SA 3.0).
The entries of A and the unchanged coordinates of b are fixed before the integer input is
supplied. We distinguish minors of all orders from the full-size minors used in Cramer's
rule, answering both conventions. In both constructions the matrix is unimodular.
-/
namespace OMA.S_mo_256366
open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def Inputs (p β : ℝ) (a : ℤ) := β*p < (a : ℝ) ∧ (a : ℝ) < p

def Full (n : ℕ) (p β : ℝ) : Prop :=
  ∃ (A : Mat n) (i : Fin n) (b : Fin n → ℤ), A.det ≠ 0 ∧
    ∀ a, Inputs p β a → |A.det| ≤ ⌊Real.sqrt p⌋ ∧
      ∀ j, |(A.updateCol j (Function.update b i a)).det| ≤ ⌊Real.sqrt p⌋

/-- Columns of the augmented matrix are indexed by the original columns and one new column. -/
def aug {n : ℕ} (A : Mat n) (v : Fin n → ℤ) : Matrix (Fin n) (Option (Fin n)) ℤ :=
  fun i j => j.elim (v i) (A i)

def AllOrders (n : ℕ) (p β : ℝ) : Prop :=
  ∃ (A : Mat n) (i : Fin n) (b : Fin n → ℤ), A.det ≠ 0 ∧
    ∀ a, Inputs p β a → ∀ k : ℕ, 0 < k → ∀ (r : Fin k ↪ Fin n) (c : Fin k ↪ Option (Fin n)),
      |((aug A (Function.update b i a)).submatrix r c).det| ≤ ⌊Real.sqrt p⌋

/-- An exhaustive trichotomy for maximal minors and dichotomy for all minors, including
empty input intervals. `Fin n` for the designated input row already excludes n=0. -/
theorem main : ∀ p β : ℝ, 0 < p → 0 < β → β < 1 →
  let B := ⌊Real.sqrt p⌋
  let l := ⌊β*p⌋+1
  let h := ⌈p⌉-1
  let small := h < l ∨ h ≤ B
  ((∃ n, AllOrders n p β) ↔ small) ∧ (small → AllOrders 1 p β) ∧
  (Full 1 p β ↔ small) ∧
  (¬small → ((∃ n, Full n p β) ↔ h-l ≤ 2*B)) ∧
  (¬small → h-l ≤ 2*B → Full 2 p β) := by
  sorry

end OMA.S_mo_256366
