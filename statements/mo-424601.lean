import Mathlib

namespace OMA.S_mo_424601

open Polynomial

private abbrev Cells (n : ℕ) :=
  {p : Fin 2 × Fin (2 * n + 1) //
    (p.1.val = 0 ∧ 0 < p.2.val) ∨ (p.1.val = 1 ∧ p.2.val < n)}

private def isStandard {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : Prop :=
  ∀ a b : Cells n,
    ((a.val.1 = b.val.1 ∧ a.val.2 < b.val.2) ∨
      (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)) → T a < T b

private def majorIndex {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : ℕ :=
  ∑ i : Fin (3 * n),
    if 0 < i.val ∧
      (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
        (T.symm i).val.1 then i.val else 0

open Classical in
private noncomputable def tableauPolynomial (n : ℕ) : Polynomial ℂ :=
  ∑ T ∈ Finset.univ.filter isStandard, X ^ majorIndex (n := n) T

private noncomputable def qInteger (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range n, X ^ j

private noncomputable def qChoose : ℕ → ℕ → Polynomial ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qChoose n (k + 1) + X ^ (n - k) * qChoose n k

/-- MathOverflow 424601 (https://mathoverflow.net/questions/424601/).
The major-index polynomial of standard tableaux of shape (2n+1,n)/(1)
agrees with the two-tree noncrossing forest polynomial at every nth
or (n+2)th root of unity. The forest polynomial is defined by its
polynomial quotient so evaluations at roots of its denominator are
included. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ forest : Polynomial ℂ,
        qInteger (2 * n + 2) * forest = qInteger (n + 2) * qChoose (3 * n + 1) n ∧
        ∀ z : ℂ, (z ^ n = 1 ∨ z ^ (n + 2) = 1) →
          (tableauPolynomial n).eval z = forest.eval z := by
  sorry

end OMA.S_mo_424601
