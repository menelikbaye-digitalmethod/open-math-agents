import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Defs

/-!
# OEIS A329456: four prime pair sums in every five-term window

Source: https://oeis.org/A329456 (M. F. Hasler, based on an idea of Eric Angelini)
Credit: @OriRune

The OEIS entry discusses both infinite existence and surjectivity of its
zero-based sequence. Lexicographic minimality compares valid infinite
sequences, so it does not require that a greedy step always works.
-/

namespace OMA.S_oeis_a329456

/-- Count index pairs, so distinct pairs giving the same prime are counted separately. -/
def primeSumCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun ij =>
    ij.1 < ij.2 ∧ Nat.Prime (a (n + ij.1.val) + a (n + ij.2.val))).card

def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ n, primeSumCount a n = 4

/-- The first differing term of `a` is smaller than the corresponding term of `b`. -/
def LexLess (a b : ℕ → ℕ) : Prop :=
  ∃ i, a i < b i ∧ ∀ j < i, a j = b j

theorem main :
    ∃ a : ℕ → ℕ, Valid a ∧
      (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) ∧ Function.Surjective a := by
  sorry

end OMA.S_oeis_a329456
