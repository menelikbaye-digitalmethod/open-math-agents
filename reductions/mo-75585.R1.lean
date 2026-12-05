import OMAStatements.S_mo_75585
import Mathlib

/-!
# Reduction of MathOverflow 75585 (a Kruskal-Katona type question for union-closed families)

Let `F` be a family of `C(n,k)` sets of size `k`, and `U` the union of its members. If `U` has
at most `n` elements, then `F` consists of `C(n,k)` of the at most `C(|U|,k)` many `k`-subsets of
`U`, which forces `|U| = n` and `F` to be all `k`-subsets of `U`; the generated family is then
every subset of `U` with at least `k` elements, of size `∑_{j=k}^n C(n,j)`. So both parts hold,
with equality. `H1` is this case; it is proved.

`H2` is the remaining case: the members of `F` together use more than `n` points. This is where
the question lives (the inequality, and that equality never happens there); it is open.
-/

namespace OMA.R_mo_75585_R1

/-- The case where the members of `F` together use at most `n` points. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) → (F.sup id).card ≤ n →
    (∑ j ∈ Finset.Icc k n, n.choose j ≤ (OMA.S_mo_75585.gen F).card) ∧
    ((OMA.S_mo_75585.gen F).card = ∑ j ∈ Finset.Icc k n, n.choose j ↔
      ∃ T : Finset ℕ, T.card = n ∧ F = Finset.powersetCard k T)

/-- The open case: the members of `F` together use more than `n` points. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) → n < (F.sup id).card →
    (∑ j ∈ Finset.Icc k n, n.choose j ≤ (OMA.S_mo_75585.gen F).card) ∧
    ((OMA.S_mo_75585.gen F).card = ∑ j ∈ Finset.Icc k n, n.choose j ↔
      ∃ T : Finset ℕ, T.card = n ∧ F = Finset.powersetCard k T)

theorem main : H1 → H2 → type_of% @OMA.S_mo_75585.main := by
  intro h1 h2 n k hk hkn F hF hA
  by_cases h : (F.sup id).card ≤ n
  · exact h1 n k hk hkn F hF hA h
  · exact h2 n k hk hkn F hF hA (by omega)

end OMA.R_mo_75585_R1
