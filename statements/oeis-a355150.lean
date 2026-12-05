import Mathlib

/-!
# OEIS A355150: Hamming weight of A354169

Source: https://oeis.org/A355150
Credit: Thomas Scheuerle, N. J. A. Sloane, Michael De Vlieger, Remy Sigrist, Walter Trump

A354169 (the Binary Two-Up Sequence) begins `A(0) = 0`, and for `n ≥ 1`, `A(n)` is the least
nonnegative integer not yet appearing whose binary expansion is bitwise disjoint from `A(i)` for
all `⌈n / 2⌉ ≤ i < n`. A355150 is `a(n) = (Nat.digits 2 (A354169 n)).sum`, the Hamming weight
(A000120) of `A354169(n)`.

Thomas Scheuerle conjectured (2022), and De Vlieger, Scheuerle, Sigrist, Sloane, and Trump
(2022, arXiv:2209.04108) proved, that every term `A354169(n)` (`n ≥ 1`) is a power of `2` or the
sum of two powers of `2` (`a(n) ∈ {1, 2}`), and that `a` coincides with Scheuerle's fast doubling
extension algorithm starting from `[0, 1, 1, 1, 1, 2]`.
-/

namespace OMA.S_oeis_a355150

/-- Least nonnegative integer not in `prev` and bitwise disjoint from `prev[i]` for
`⌈prev.length / 2⌉ ≤ i < prev.length`. -/
noncomputable def twoUpNext (prev : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ prev ∧ ∀ i, (prev.length + 1) / 2 ≤ i → i < prev.length → m &&& prev.getD i 0 = 0}

/-- Prefix `[A354169(0), ..., A354169(n)]`. -/
noncomputable def twoUpPrefix : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => twoUpPrefix n ++ [twoUpNext (twoUpPrefix n)]

/-- OEIS A354169 (`offset 0`): the Binary Two-Up Sequence. -/
noncomputable def A354169 (n : ℕ) : ℕ :=
  (twoUpPrefix n).getD n 0

/-- OEIS A355150 (`offset 0`): binary Hamming weight of `A354169(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Nat.digits 2 (A354169 n)).sum

/-- One step of Scheuerle's fast generator for A355150, extending a nonempty prefix of length
`n + 1` by `[1, 2]` or `[1, 1, 1, 2]`. -/
def fseqStep (l : List ℕ) : List ℕ :=
  let n := l.length - 1
  if l.getD n 0 = 2 ∧
      ((l.getD ((n - 3) / 2) 0 = 1 ∧ l.getD ((n - 1) / 2) 0 = 2) ∨
        (l.getD ((n - 3) / 2) 0 = 2 ∧ l.getD ((n - 1) / 2) 0 = 1 ∧ l.getD (n - 2) 0 = 1))
  then l ++ [1, 2]
  else l ++ [1, 1, 1, 2]

/-- Iterates of Scheuerle's generator starting from `[0, 1, 1, 1, 1, 2]`. -/
def fseqList : ℕ → List ℕ
  | 0 => [0, 1, 1, 1, 1, 2]
  | k + 1 => fseqStep (fseqList k)

/-- Scheuerle's fast generator sequence (`offset 0`). -/
def fseq (n : ℕ) : ℕ :=
  (fseqList n).getD n 0

/-- Theorem (De Vlieger et al., 2022): `a(n)` agrees with Scheuerle's fast generator `fseq(n)` for
all `n`, and `a(n) ∈ {1, 2}` for all `n ≥ 1`. -/
theorem main :
    (∀ n : ℕ, a n = fseq n) ∧ ∀ n : ℕ, 1 ≤ n → a n = 1 ∨ a n = 2 := by
  sorry

end OMA.S_oeis_a355150
