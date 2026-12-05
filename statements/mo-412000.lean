import Mathlib

/-!
# Largest n covered by m integers using sums and differences of at most two of them
For a positive integer m, let n(m) be the largest n for which there is an
m-element subset {a_1, ..., a_m} of {1, ..., n} such that every b with
1 <= b <= n can be written b = l1 * a_i + l2 * a_j with i <= j and
l1, l2 in {-1, 0, 1}. The question asks for bounds on n(m).
This statement formalizes only the exact values in the smallest cases:
n(1) = 2 and n(2) = 6 (as IsGreatest statements). It does not address
the asymptotic bounds asked about. Since the representation is symmetric in the
two chosen elements, the condition i <= j is expressed as the existence of
two elements x, y of the set (possibly equal).

Source: https://mathoverflow.net/questions/412000

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_412000

/-- `A` covers `1..n`: each `b` in the range is `l1 * x + l2 * y` for `x, y` in `A`
(possibly equal) and `l1, l2 ∈ {-1, 0, 1}`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ b ∈ Finset.Icc 1 n, ∃ x ∈ A, ∃ y ∈ A, ∃ l1 ∈ ({-1, 0, 1} : Finset ℤ),
    ∃ l2 ∈ ({-1, 0, 1} : Finset ℤ), (b : ℤ) = l1 * x + l2 * y

/-- There is an `m`-element subset of `{1, ..., n}` covering `1..n`. -/
def Good (m n : ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = m ∧ Covers A n

theorem main : IsGreatest {n | Good 1 n} 2 ∧ IsGreatest {n | Good 2 n} 6 := by sorry

end OMA.S_mo_412000
