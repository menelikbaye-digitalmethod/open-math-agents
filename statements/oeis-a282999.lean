import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Nth

/-!
# OEIS A282999: every first-run overlap count occurs

Sources: https://oeis.org/A282999 and https://oeis.org/A282841 (Rémy Sigrist)
Credit: @OriRune

A282841 and its prime indices are one-based in the source and zero-based
here. The infinitude conjecture says that for each nonnegative `k` there is
a position covered by exactly `k` first runs. The least such position gives
the entry of A282999, after adding one for the source's position indexing.
-/

namespace OMA.S_oeis_a282999

/-- For the `n`th prime, the first run starts at `s` and has exactly `a n` terms. -/
def FirstRun (a : ℕ → ℕ) (n s : ℕ) : Prop :=
  let p := Nat.nth Nat.Prime n
  (∀ j < s, ¬ p ∣ a j) ∧
    (∀ j < a n, p ∣ a (s + j)) ∧
    ¬ p ∣ a (s + a n)

def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ n, 0 < a n) ∧ (∀ n, ∃ s, FirstRun a n s)

def LexLess (a b : ℕ → ℕ) : Prop :=
  ∃ i, a i < b i ∧ ∀ j < i, a j = b j

/-- The position `j` belongs to the first run of multiples of the `n`th prime. -/
def InFirstRun (a : ℕ → ℕ) (j n : ℕ) : Prop :=
  ∃ s, FirstRun a n s ∧ s ≤ j ∧ j < s + a n

theorem main :
    ∃ a : ℕ → ℕ, Valid a ∧
      (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) ∧
      ∀ k : ℕ, ∃ (j : ℕ) (runs : Finset ℕ),
        runs.card = k ∧ ∀ n, n ∈ runs ↔ InFirstRun a j n := by
  sorry

end OMA.S_oeis_a282999
