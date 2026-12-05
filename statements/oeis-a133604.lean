import Mathlib

/-!
# OEIS A133604: Mian-Chowla elements that are sums of two Mian-Chowla elements

Source: https://oeis.org/A133604
Credit: Sudharsan Rajendiran

A133604 lists the elements of A005282 that are also the sum of a pair of not necessarily distinct
elements of A005282. Here A005282 is the Mian-Chowla sequence: `a(1) = 1`; for `n > 1`, `a(n)` is
the smallest number `> a(n-1)` such that the pairwise sums of (not necessarily distinct) elements
are all distinct. The entry conjectures that 2, 4 and 8 are the only terms `n` of A133604 such
that `n = 2 A005282(k)` for some `k`; this is what we state.

Conventions: `terms k = [a(k+1), ..., a(1)]` (newest first); `SumsDistinct L` says that
`x + y = z + w` with `x <= y`, `z <= w` all in `L` forces `x = z` and `y = w`; `next l` is the least
`m` greater than the head of `l` with `SumsDistinct (m :: l)` (an `sInf`; such `m` exists, e.g.
`m` larger than twice every sum). `InMC n` means `n = a(k)` for some `k >= 1`.
-/

namespace OMA.S_oeis_a133604

/-- All pairwise sums of not necessarily distinct elements of `L` are distinct. -/
def SumsDistinct (L : List ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ∀ w ∈ L, x ≤ y → z ≤ w → x + y = z + w → x = z ∧ y = w

/-- The next Mian-Chowla term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ := sInf {m | l.headD 0 < m ∧ SumsDistinct (m :: l)}

/-- `terms k = [a(k+1), ..., a(1)]` for the Mian-Chowla sequence A005282. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- `n` is a term of the Mian-Chowla sequence A005282. -/
def InMC (n : ℕ) : Prop := ∃ k : ℕ, n ∈ terms k

/-- `n` is a term of A133604. -/
def InSeq (n : ℕ) : Prop := InMC n ∧ ∃ x y : ℕ, InMC x ∧ InMC y ∧ x + y = n

theorem main : ∀ n : ℕ, InSeq n → (∃ m : ℕ, InMC m ∧ n = 2 * m) →
    n ∈ ({2, 4, 8} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a133604
