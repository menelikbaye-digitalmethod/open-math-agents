import Mathlib

/-!
# OEIS A318487: Exceptions to sums of two lucky-indexed lucky numbers

Source: https://oeis.org/A318487

The lucky sieve starts with the odd positive integers and deletes every
d-th survivor at each stage using the next surviving stride d. The
zero-based k-th surviving index after deletion is k + k/(d-1) in the
previous list. Lucky-indexed lucky numbers use one-based numerical
indices. The entry conjectures that the largest possible even exception
is 199254 and that there are exactly 1714 positive even exceptions.
-/

namespace OMA.S_oeis_a318487

def survivors : ℕ → ℕ → ℕ
  | 0, k => 2 * k + 1
  | stage + 1, k =>
    let d := survivors stage (stage + 1)
    survivors stage (k + k / (d - 1))

def lucky (k : ℕ) : ℕ := survivors k k

def IsLuckyIndexed (m : ℕ) : Prop :=
  ∃ k : ℕ, m = lucky (lucky k - 1)

def exceptions : Set ℕ :=
  {n | 0 < n ∧ Even n ∧ ¬ ∃ x y : ℕ,
    IsLuckyIndexed x ∧ IsLuckyIndexed y ∧ x + y = n}

theorem main :
    (∀ n ∈ exceptions, n ≤ 199254) ∧ exceptions.ncard = 1714 := by
  sorry

end OMA.S_oeis_a318487
