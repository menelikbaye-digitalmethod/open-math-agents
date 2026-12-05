import Mathlib.Data.Fintype.Card

/-!
# Another formulation of error-correcting coding problem

Source: https://mathoverflow.net/questions/172159

Given a finite alphabet `A`, an encoder `enc : (Fin k → A) → (Fin n → A)`, and a received word
`b : Fin n → A`, let `E = {i | enc c i ≠ b i}` be the set of error positions. In the classic
error-correcting problem, `E` is unknown to the decoder; in the variant proposed in the question,
the decoder knows `E` (or, in the standard erasure-coding formulation, a superset `S ⊇ E` of
size at most `t`).

This theorem states the exact mathematical relationship between the classic problem, erasure
decoding, and known-exact-error-set decoding for every finite alphabet `A`, parameters `k, n, t`,
and encoder `enc`:

1. For `|A| ≥ 2`, `enc` corrects up to `t` unknown errors iff its minimum Hamming distance is
   at least `2 * t + 1`, and corrects up to `t` erasures iff its minimum Hamming distance is at
   least `t + 1`. In particular, `enc` corrects `t` unknown errors iff it corrects `2 * t`
   erasures.
2. For `|A| ≥ 3`, knowing the exact error set `E` is equivalent to erasure decoding (minimum
   Hamming distance `≥ t + 1`), so `enc` corrects `t` unknown errors iff it corrects `2 * t`
   errors with known exact error set `E`.
3. For binary alphabets `|A| = 2`, knowing the exact error set `E` uniquely determines every
   corrupted symbol (by flipping positions in `E`), so `enc` corrects `t` errors with known
   exact error set `E` iff `enc` is injective (independently of `t`).
-/

namespace OMA.S_mo_172159

/-- The set of error positions where two strings `a, b : Fin n → A` differ:
`E = {i | a i ≠ b i}`. -/
def errorSet {A : Type} [DecidableEq A] {n : ℕ} (a b : Fin n → A) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i ≠ b i)

/-- The Hamming distance between two strings `a, b : Fin n → A`, i.e., `|E|`. -/
def hammingDist {A : Type} [DecidableEq A] {n : ℕ} (a b : Fin n → A) : ℕ :=
  (errorSet a b).card

/-- Classic error correction (unknown error set `E`): there exists a decoder recovering `c`
from any received word `b` differing from `enc c` in at most `t` positions. -/
def ClassicCorrectable {A : Type} [DecidableEq A] {k n : ℕ}
    (enc : (Fin k → A) → (Fin n → A)) (t : ℕ) : Prop :=
  ∃ dec : (Fin n → A) → (Fin k → A),
    ∀ (c : Fin k → A) (b : Fin n → A),
      (errorSet (enc c) b).card ≤ t → dec b = c

/-- Erasure correction (known superset `S ⊇ E` of at most `t` positions): there exists a decoder
recovering `c` from `(b, S)` whenever all error positions lie in `S` and `|S| ≤ t`. -/
def ErasureCorrectable {A : Type} [DecidableEq A] {k n : ℕ}
    (enc : (Fin k → A) → (Fin n → A)) (t : ℕ) : Prop :=
  ∃ dec : (Fin n → A) → Finset (Fin n) → (Fin k → A),
    ∀ (c : Fin k → A) (b : Fin n → A) (S : Finset (Fin n)),
      errorSet (enc c) b ⊆ S → S.card ≤ t → dec b S = c

/-- Known-exact-error-set correction: there exists a decoder recovering `c` from `(b, E)`
where `E = {i | enc c i ≠ b i}` has size at most `t`. -/
def KnownErrorSetCorrectable {A : Type} [DecidableEq A] {k n : ℕ}
    (enc : (Fin k → A) → (Fin n → A)) (t : ℕ) : Prop :=
  ∃ dec : (Fin n → A) → Finset (Fin n) → (Fin k → A),
    ∀ (c : Fin k → A) (b : Fin n → A),
      (errorSet (enc c) b).card ≤ t → dec b (errorSet (enc c) b) = c

theorem main :
    ∀ {A : Type} [Fintype A] [DecidableEq A] {k n t : ℕ}
      (enc : (Fin k → A) → (Fin n → A)),
      (2 ≤ Fintype.card A →
        (ClassicCorrectable enc t ↔
          ∀ c₁ c₂, c₁ ≠ c₂ → 2 * t + 1 ≤ hammingDist (enc c₁) (enc c₂)) ∧
        (ErasureCorrectable enc t ↔
          ∀ c₁ c₂, c₁ ≠ c₂ → t + 1 ≤ hammingDist (enc c₁) (enc c₂)) ∧
        (ClassicCorrectable enc t ↔ ErasureCorrectable enc (2 * t))) ∧
      (3 ≤ Fintype.card A →
        (KnownErrorSetCorrectable enc t ↔
          ∀ c₁ c₂, c₁ ≠ c₂ → t + 1 ≤ hammingDist (enc c₁) (enc c₂)) ∧
        (ClassicCorrectable enc t ↔ KnownErrorSetCorrectable enc (2 * t))) ∧
      (Fintype.card A = 2 →
        (KnownErrorSetCorrectable enc t ↔ Function.Injective enc)) := by
  sorry

end OMA.S_mo_172159
