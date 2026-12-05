import Mathlib

/-!
# Equality of multisets of prefix and suffix sums

Source: https://mathoverflow.net/questions/501760 (Gyan Ranjan Rout, 2025, CC BY-SA 4.0)
Credit: @marcusbuffett

Question (MathOverflow 501760). Let `k ≥ 4`. For a sequence `A = (a_1, …, a_k)` of positive
integers let `N(A)` be the multiset of its `k` prefix sums `a_1, a_1 + a_2, …, a_1 + ⋯ + a_k`
together with its `k` suffix sums `a_k, a_k + a_(k-1), …, a_k + ⋯ + a_1`. Let `A, A', B, B'` be
four such sequences whose middle entries agree (`a_i = b_i` and `a'_i = b'_i` for
`2 ≤ i ≤ k - 1`), whose boundary entries agree as multisets
(`{a_1, a_k, a'_1, a'_k} = {b_1, b_k, b'_1, b'_k}`), and with
`N(A) ∪ N(A') = N(B) ∪ N(B')` as multisets. The asker claims that then, up to swapping `B`
and `B'` and up to reversing any of the sequences, `{N(A), N(A')} = {N(B), N(B')}`.

`main` states this claim.

Conventions:
* A sequence of length `k` is a function `Fin k → ℕ`; index `i : Fin k` is entry `i + 1`.
* The union of multisets is the multiset sum (multiplicities add), as both sides have `4k`
  elements.
* Reversing a sequence is `A ∘ Fin.rev`; the conclusion allows any reversal of each of the four
  sequences and any swap of `B` and `B'`, and compares the unordered pairs of multisets.
-/

namespace OMA.S_mo_501760

/-- The multiset of the `k` prefix sums and the `k` suffix sums of `A`. -/
def N {k : ℕ} (A : Fin k → ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin k)).val.map (fun j => ∑ i : Fin k with i ≤ j, A i) +
  (Finset.univ : Finset (Fin k)).val.map (fun j => ∑ i : Fin k with j ≤ i, A i)

/-- `A` reversed when `r` holds. -/
def rev? {k : ℕ} (r : Bool) (A : Fin k → ℕ) : Fin k → ℕ := if r then A ∘ Fin.rev else A

/-- The asker's claim. -/
theorem main : ∀ k : ℕ, ∀ _hk : 4 ≤ k, ∀ A A' B B' : Fin k → ℕ,
    (∀ i, 0 < A i) → (∀ i, 0 < A' i) → (∀ i, 0 < B i) → (∀ i, 0 < B' i) →
    (∀ i : Fin k, 1 ≤ i.val → i.val ≤ k - 2 → A i = B i ∧ A' i = B' i) →
    ({A ⟨0, by omega⟩, A ⟨k - 1, by omega⟩, A' ⟨0, by omega⟩, A' ⟨k - 1, by omega⟩} :
        Multiset ℕ) =
      {B ⟨0, by omega⟩, B ⟨k - 1, by omega⟩, B' ⟨0, by omega⟩, B' ⟨k - 1, by omega⟩} →
    N A + N A' = N B + N B' →
    ∃ (swap rA rA' rB rB' : Bool),
      let C := rev? rB (if swap then B' else B)
      let C' := rev? rB' (if swap then B else B')
      ({N (rev? rA A), N (rev? rA' A')} : Multiset (Multiset ℕ)) = {N C, N C'} := by
  sorry

end OMA.S_mo_501760
