import OMAStatements.S_oeis_a280745
import Mathlib

open OMA.S_oeis_a280745

namespace OMA.R_oeis_a280745_R1

/-- Local multiplicity lemma. A prime that ends a block must divide its left neighbour:
the length-2 run condition for p = a k, together with coprimality of a k and a (k+1),
forces p to divide a (k-1); distinctness then forbids a (k-1) = p, so a (k-1) = j * a k
with j >= 2. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), IsLexEarliest a → ∀ (k : ℕ), 2 ≤ k → (a k).Prime →
    Nat.Coprime (a k) (a (k + 1)) → ∃ j : ℕ, 2 ≤ j ∧ a (k - 1) = j * a k

/-- Global greedy bound. The lexicographically earliest sequence never puts a large
multiple of the naked prime p immediately before p: the term preceding a block-final
prime is at most 2 * p. This is the genuine EKG-type (lex-earliest) ingredient. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), IsLexEarliest a → ∀ (k : ℕ), 2 ≤ k → (a k).Prime →
    Nat.Coprime (a k) (a (k + 1)) → a (k - 1) ≤ 2 * a k

/-- Combining the local multiplicity j >= 2 with the global bound a (k-1) <= 2 * a k
forces j = 2, i.e. a (k-1) = 2 * a k. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280745.main := by
  intro h1 h2 a ha k hk hp hc
  obtain ⟨j, hj2, hjeq⟩ := h1 a ha k hk hp hc
  have hle : a (k - 1) ≤ 2 * a k := h2 a ha k hk hp hc
  have hpos : 0 < a k := hp.pos
  have hmul : j * a k ≤ 2 * a k := by
    rw [← hjeq]
    exact hle
  have hjle : j ≤ 2 := Nat.le_of_mul_le_mul_right hmul hpos
  have hj : j = 2 := le_antisymm hjle hj2
  rw [hjeq, hj]

end OMA.R_oeis_a280745_R1
