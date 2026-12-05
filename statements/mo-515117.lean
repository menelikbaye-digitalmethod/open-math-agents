import Mathlib

/-!
# Every prime quadruplet after 2, 3, 5, 7 is a sum of the ones before it

Source: https://mathoverflow.net/questions/515117 (question by pankaj ladhe, CC BY-SA 4.0)

The problem in words. Let `S = {11, 13, 17, 19, 101, 103, 107, 109, 191, …}` be the set of all
members of prime quadruplets `(p, p+2, p+6, p+8)` with `p ≥ 11` (OEIS A007530). For
`n ≡ 22, 24, 28, 0 (mod 30)` put `s = 0, 2, 6, 8` respectively, and call `n` admissible if
`n - s ≡ 4, 5, 6, 0, 1 (mod 7)`. The asker's data (all admissible `n ≤ 400000`) show that every
admissible `n > 1560` is a sum of at most 6 distinct elements of `S`, and every admissible
`n > 53370` is a sum of at most 4. The third question asks whether these thresholds persist.

What is stated. `main` states that the two thresholds persist for all `n`:
(1) every admissible `n > 1560` is a sum of at most 6 distinct elements of `S`, and
(2) every admissible `n > 53370` is a sum of at most 4 distinct elements of `S`.
The asker's first question (whether every sufficiently large admissible `n` is a sum of two
elements of `S`, as the Hardy–Littlewood conjecture predicts) is not part of `main`.
Unconditionally this is out of reach: as the asker notes, any bounded number of summands would
imply infinitely many prime quadruplets.

Formalization notes.
* `Q m` says that `m` is a member of a prime quadruplet `(p, p+2, p+6, p+8)` with `p ≥ 11`.
  `main` quantifies over an arbitrary `Q` with exactly that property, which avoids a separate
  definition.
* "A sum of at most `k` distinct elements of `S`" is a finite set `T ⊆ S` with `T.card ≤ k` and
  `∑ t ∈ T, t = n`. Sets make the summands distinct, as in the question.
* Admissibility follows the question's definition case by case. All `n` concerned are larger than
  `8`, so the natural-number subtractions `n - 2`, `n - 6`, `n - 8` are exact.
* The thresholds `1560` and `53370` are strict, as in the question ("every admissible `n > 1560`").

Numerical check. I sieved all members of prime quadruplets up to `10⁶` (660 elements) and
checked every admissible `n ≤ 10⁶`, exactly: each admissible `n` in `(53370, 10⁶]` is a sum of at
most 4 distinct elements of `S`, and each admissible `n` in `(1560, 53370]` of at most 6. The search
reproduces the asker's data: `53370` is not a sum of at most 4, `1560` is not a sum of at most 6,
`382` is not a sum of at most 6, and 370 admissible `n` in `(1560, 53370]` need exactly 6 terms.
-/

namespace OMA.S_mo_515117

theorem main : ∀ Q : ℕ → Prop,
    (∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧
      (m = p ∨ m = p + 2 ∨ m = p + 6 ∨ m = p + 8)) →
    ∀ A : ℕ → Prop,
    (∀ n, A n ↔
      (n % 30 = 22 ∧ n % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n - 2) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n - 6) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n - 8) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ))) →
    (∀ n, 1560 < n → A n →
      ∃ T : Finset ℕ, T.card ≤ 6 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n) ∧
    (∀ n, 53370 < n → A n →
      ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n) := by
  sorry

end OMA.S_mo_515117
