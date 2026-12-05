import Mathlib

/-!
# The 30 levels N left open for quintic points on X_0(N) (Remark rem:remain-cases, arXiv 2503.08975)

Source: https://arxiv.org/abs/2503.08975 (Maarten Derickx, Wontae Hwang, Daeyeol Jeon, Petar Orlić,
Modular curves X_0(N) of density degree 5, Theorem quinticcor and Remark rem:remain-cases following it)

> Theorem. The modular curve X_0(N) has infinitely many points of degree 5 for
> N in {1−45, 47−58, 61, 63, 64, 65, 67, 68, 72, 73, 75, 80, 81, 91, 109, 121, 125}.
> The modular curve X_0(N) has only finitely many points of degree 5 for N ≥ 192 and
> N in {46, 59, 60, 62, 66, 69, 70, 71, 76, 78, 84, 87, 90, 93, 94, 95, 97, 102, 104, 105,
> 106, 108, 110, 112−117, 119, 120, 122, 124, 126, 127, 129, 130, 132−140,
> 144, 146−154, 156, 157, 158, 160−166, 168−190}.
> Remark. With the above theorem, there are 30 levels N for which we do not know yet if there are
> infinitely many quintic points. These levels are
> {74, 77, 79, 82, 83, 85, 86, 88, 89, 92, 96, 98, 99, 100, 101, 103, 107,
> 111, 118, 123, 128, 131, 141, 142, 143, 145, 155, 159, 167, 191}.

What is stated: only the set bookkeeping asserted in the Remark, not the arithmetic geometry of the
Theorem. With `infinite` the first list of the Theorem and `finite` its second list (the levels below 192),
the statement says: the two lists are disjoint (the Theorem is consistent), the levels N ≥ 1 covered by
neither list nor by the clause N ≥ 192 are exactly the levels listed in the Remark, and there are exactly
30 of them. Nothing about modular curves is stated or proved here.

Conventions: levels are natural numbers N ≥ 1; a range a−b of the paper is `Finset.Icc a b` (both ends
included); the levels not covered by N ≥ 192 are `Finset.Icc 1 191`.
-/

namespace OMA.S_arxiv_2503_08975

/-- First list of Theorem quinticcor: levels with infinitely many quintic points. -/
def infinite : Finset ℕ :=
  Finset.Icc 1 45 ∪ Finset.Icc 47 58 ∪ {61, 63, 64, 65, 67, 68, 72, 73, 75, 80, 81, 91, 109, 121, 125}

/-- Second list of Theorem quinticcor: levels below 192 with only finitely many quintic points. -/
def finite : Finset ℕ :=
  {46, 59, 60, 62, 66, 69, 70, 71, 76, 78, 84, 87, 90, 93, 94, 95, 97, 102, 104, 105, 106, 108, 110}
    ∪ Finset.Icc 112 117 ∪ {119, 120, 122, 124, 126, 127, 129, 130} ∪ Finset.Icc 132 140
    ∪ {144} ∪ Finset.Icc 146 154 ∪ {156, 157, 158} ∪ Finset.Icc 160 166 ∪ Finset.Icc 168 190

/-- The list of Remark rem:remain-cases. -/
def remaining : Finset ℕ :=
  {74, 77, 79, 82, 83, 85, 86, 88, 89, 92, 96, 98, 99, 100, 101, 103, 107,
    111, 118, 123, 128, 131, 141, 142, 143, 145, 155, 159, 167, 191}

theorem main :
    Disjoint infinite finite ∧
    Finset.Icc 1 191 \ (infinite ∪ finite) = remaining ∧
    remaining.card = 30 := by
  sorry

end OMA.S_arxiv_2503_08975
