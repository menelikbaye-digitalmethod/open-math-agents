import Mathlib

/-!
# Balanced cyclic Gray codes on 8 bits

Source: https://mathoverflow.net/questions/361217

Question (MathOverflow 361217, "Balanced Gray codes for powers of 2"). All binary 4-bit cyclic balanced
Gray code sequences can be formed from simple reversals, bit-permutations and circular shifts of the one
Wikipedia example (toggle bits `0 1 0 2 0 3 2 1 2 3 0 3 1 2 1 3`). *Is this also true for 8 bits?*

`main` states the 8-bit analogue: any two balanced cyclic 8-bit Gray codes are related by a circular
shift, a bit permutation and possibly a reversal.

Translation choices:
* A cyclic Gray code on 8 bits is given, as in the question, by its toggle sequence
  `t : Fin 256 → Fin 8`: step `i` flips bit `t i`. Starting from any word, the word reached after the
  first `k` steps differs from the start exactly in the bits `b` flipped an odd number of times among
  steps `0, …, k - 1`; `word t k` records this set of bits. The sequence is a cyclic Gray code when the
  `256` words `word t k`, `k < 256`, are pairwise distinct (so every 8-bit word is visited once) and
  every bit is flipped an even number of times in total (so the last step returns to the start).
  (The choice of starting word, i.e. complementing bits, does not change the toggle sequence.)
* Balanced: every bit is flipped the same number of times, `256 / 8 = 32`; since `32` is even, this
  also gives the return to the start, so `IsBalancedCyclicGray` states only injectivity and balance.
* Two toggle sequences are equivalent when one is obtained from the other by a bit permutation `σ`
  composed with a circular shift `i ↦ s + i` or a reversed circular shift `i ↦ s - i` (indices mod 256).
-/

namespace OMA.S_mo_361217

/-- The bits in which the word reached after the first `k` steps of the toggle sequence `t` differs
from the starting word: those flipped an odd number of times among steps `0, …, k - 1`. -/
def word (t : Fin 256 → Fin 8) (k : ℕ) (b : Fin 8) : Bool :=
  decide (Odd (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b)).card)

/-- `t` is the toggle sequence of a balanced cyclic Gray code on 8 bits. -/
def IsBalancedCyclicGray (t : Fin 256 → Fin 8) : Prop :=
  Function.Injective (fun k : Fin 256 => word t k.val) ∧
    ∀ b : Fin 8, (Finset.univ.filter (fun i : Fin 256 => t i = b)).card = 32

/-- `t'` arises from `t` by a bit permutation together with a circular shift, possibly reversed. -/
def Equivalent (t t' : Fin 256 → Fin 8) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 8)) (s : Fin 256),
    (∀ i, t' i = σ (t (s + i))) ∨ (∀ i, t' i = σ (t (s - i)))

/-- Every balanced cyclic 8-bit Gray code can be obtained from any other one by reversal,
bit permutation and circular shift. -/
theorem main : ∀ t t' : Fin 256 → Fin 8, IsBalancedCyclicGray t → IsBalancedCyclicGray t' →
    Equivalent t t' := by
  sorry

end OMA.S_mo_361217
