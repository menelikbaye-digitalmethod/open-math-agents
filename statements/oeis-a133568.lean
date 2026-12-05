import Mathlib

/-!
# OEIS A133568: inclusion between successive extremal rows

Sources: https://oeis.org/A133568 and https://oeis.org/A131655
Credit: Rick L. Shepherd and Mikelis Emils Mikelsons

The row of length `n` is the lexicographically least list of positive integers
that maximizes the number of distinct rational values expressible with binary
addition, subtraction, multiplication and division. Each input position can be
used at most once per expression. The comment after the length-five row
conjectures that each subsequent row contains the previous row's entries.
-/

namespace OMA.S_oeis_a133568

/-- An expression over `values` evaluates to the indicated rational and consumes `used`. -/
inductive Evaluates {n : ℕ} (values : Fin n → ℕ) : Finset (Fin n) → ℚ → Prop
  | input (i : Fin n) : Evaluates values {i} (values i : ℚ)
  | add {s t : Finset (Fin n)} {x y : ℚ} : Disjoint s t →
      Evaluates values s x → Evaluates values t y → Evaluates values (s ∪ t) (x + y)
  | sub {s t : Finset (Fin n)} {x y : ℚ} : Disjoint s t →
      Evaluates values s x → Evaluates values t y → Evaluates values (s ∪ t) (x - y)
  | mul {s t : Finset (Fin n)} {x y : ℚ} : Disjoint s t →
      Evaluates values s x → Evaluates values t y → Evaluates values (s ∪ t) (x * y)
  | div {s t : Finset (Fin n)} {x y : ℚ} : Disjoint s t → y ≠ 0 →
      Evaluates values s x → Evaluates values t y → Evaluates values (s ∪ t) (x / y)

/-- The number of rational results, allowing an expression to use a subset of the inputs. -/
noncomputable def resultCount {n : ℕ} (values : Fin n → ℕ) : ℕ :=
  Set.ncard {q : ℚ | ∃ used, Evaluates values used q}

/-- Ordinary nonstrict lexicographic comparison, from the first position onward. -/
def LexLe {n : ℕ} (left right : Fin n → ℕ) : Prop :=
  left = right ∨ ∃ i : Fin n, left i < right i ∧ ∀ j : Fin n, j < i → left j = right j

/-- A positive row attaining the maximal count and earliest among all such rows. -/
def IsRow {n : ℕ} (row : Fin n → ℕ) : Prop :=
  (∀ i, 0 < row i) ∧ ∀ other : Fin n → ℕ, (∀ i, 0 < other i) →
    resultCount other ≤ resultCount row ∧
    (resultCount other = resultCount row → LexLe row other)

/-- From the fifth row onward, every row embeds by entries in its successor. -/
theorem main : ∃ row : (n : ℕ) → Fin n → ℕ,
    (∀ n : ℕ, 0 < n → IsRow (row n)) ∧
    ∀ n : ℕ, 5 ≤ n → ∃ embed : Fin n ↪ Fin (n + 1),
      ∀ i, row (n + 1) (embed i) = row n i := by
  sorry

end OMA.S_oeis_a133568
