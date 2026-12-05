import Mathlib

/-!
# Permutations with an odd number of good alternating sets (small `n`)

The question: a set `X ⊆ {1..n}` is alternating if successive elements have opposite parity;
for `π ∈ S_n`, `X` is good for `π` if both `X` and `π(X)` are alternating. The asker wants to
show that for a uniformly random `π` the number of good sets is odd with probability about 1/2.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* This formalizes only exact finite counts for small `n`, not the asymptotic question: the
  number of permutations of `Fin n` (0-indexed; parity of differences is unchanged by the shift)
  with an odd number of good sets, for `n = 1, ..., 5` (values `0, 0, 2, 16, 76`, out of
  `n!` permutations).
* A finset is alternating when each element and its successor in `X` have different parity
  (the empty set and singletons are alternating), exactly as defined in the question.
* Control: for `n = 3` and the identity permutation the good sets are the alternating subsets
  of `{0,1,2}` (7 of them: empty, three singletons, `{0,1}`, `{1,2}`, `{0,1,2}`).

Source: https://mathoverflow.net/questions/375868
-/

namespace OMA.S_mo_375868

/-- A finset of `Fin n` is alternating: whenever `y` is the next element of `X` after `x`
(no element of `X` strictly between), `x` and `y` have opposite parity. -/
def IsAlt {n : ℕ} (X : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → (∀ z ∈ X, ¬ (x < z ∧ z < y)) → x.val % 2 ≠ y.val % 2

instance {n : ℕ} (X : Finset (Fin n)) : Decidable (IsAlt X) := by
  unfold IsAlt; infer_instance

/-- Number of good sets for the permutation `π`. -/
def good {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun X : Finset (Fin n) => IsAlt X ∧ IsAlt (X.image π))).card

/-- Number of permutations of `Fin n` having an odd number of good sets. -/
def oddCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => good π % 2 = 1)).card

example : good (1 : Equiv.Perm (Fin 3)) = 7 := by decide +kernel

theorem main : [oddCount 1, oddCount 2, oddCount 3, oddCount 4, oddCount 5] =
    [0, 0, 2, 16, 76] := by sorry

end OMA.S_mo_375868
