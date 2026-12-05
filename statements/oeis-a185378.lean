import Mathlib

/-!
# OEIS A185378: binary necklaces of 2n beads, identical when turned over, with no palindromic cut

Source: https://oeis.org/A185378 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @marcusbuffett.
No human mathematician has reviewed this translation; please review it as strictly as any other.

Entry, offset 1: Number of binary necklaces of 2n beads that are identical when turned over yet
cannot be cut to produce a palindrome.
Data: 1, 3, 6, 15, 28, 62, 120, 255, 496, 1020, 2016, 4094, 8128, 16376.
Comment section: Conjecture: a(n) = 2^n - 2^((n - 2^t)/(2^(t+1))), where t = number of factors
of 2 in n.

Formalization notes:
* A binary word of N = 2n beads is a map `w : ZMod N → Bool`; bead `i + 1` follows bead `i`
  around the circle. `rot k w` is the word rotated by `k` places, and the necklace of `w` is the
  finite set of all its rotations (`necklace w`). Two words give the same necklace exactly when
  one is a rotation of the other, so the necklaces with a property are counted as the distinct
  values of `necklace` over the words with that property (`a n`). Both properties below are
  invariant under rotation.
* Turning the necklace over reads it in the opposite direction (`turnOver w`, bead `i` goes to
  bead `-i`); the necklace is identical when turned over when the reversed word is one of its
  rotations (`identicalWhenTurnedOver`).
* Cutting the necklace between bead `s - 1` and bead `s` gives the linear word
  w(s), w(s+1), ..., w(s+N-1); it is a palindrome when w(s+j) = w(s+N-1-j) for all j, i.e.
  w(s+j) = w(s-1-j) in ZMod N (`cutsToPalindrome`: some cut gives a palindrome).
* These definitions reproduce a(1), ..., a(5) = 1, 3, 6, 15, 28 by direct evaluation, and the
  listed terms through a(9) by brute force over all words.
* `n ≥ 1` (the offset) is the hypothesis `[NeZero n]`. The number of factors of 2 in n is
  `padicValNat 2 n`, and the exponent is the exact natural-number quotient of the source formula.
-/

namespace OMA.S_oeis_a185378

/-- Rotation of a word of beads by `k` places. -/
def rot {N : ℕ} (k : ZMod N) (w : ZMod N → Bool) : ZMod N → Bool := fun i => w (i + k)

/-- The necklace of `w`: the set of all rotations of `w`. -/
def necklace {N : ℕ} [NeZero N] (w : ZMod N → Bool) : Finset (ZMod N → Bool) :=
  Finset.univ.image (fun k => rot k w)

/-- The word read in the opposite direction (the necklace turned over). -/
def turnOver {N : ℕ} (w : ZMod N → Bool) : ZMod N → Bool := fun i => w (-i)

/-- The necklace is identical when turned over. -/
def identicalWhenTurnedOver {N : ℕ} [NeZero N] (w : ZMod N → Bool) : Prop :=
  turnOver w ∈ necklace w

/-- Some cut of the necklace produces a palindrome. -/
def cutsToPalindrome {N : ℕ} (w : ZMod N → Bool) : Prop :=
  ∃ s : ZMod N, ∀ j : ZMod N, w (s + j) = w (s - 1 - j)

instance {N : ℕ} [NeZero N] (w : ZMod N → Bool) : Decidable (identicalWhenTurnedOver w) := by
  unfold identicalWhenTurnedOver; infer_instance

instance {N : ℕ} [NeZero N] (w : ZMod N → Bool) : Decidable (cutsToPalindrome w) := by
  unfold cutsToPalindrome; infer_instance

/-- The number of binary necklaces of `2n` beads that are identical when turned over yet cannot
be cut to produce a palindrome. -/
def a (n : ℕ) [NeZero n] : ℕ :=
  ((Finset.univ.filter (fun w : ZMod (2 * n) → Bool =>
      identicalWhenTurnedOver w ∧ ¬ cutsToPalindrome w)).image necklace).card

/-- The conjectured closed form, for every `n ≥ 1`. -/
theorem main : ∀ (n : ℕ) [NeZero n],
    a n = 2 ^ n - 2 ^ ((n - 2 ^ padicValNat 2 n) / 2 ^ (padicValNat 2 n + 1)) := by
  sorry

end OMA.S_oeis_a185378
