import Mathlib

/-!
# 0-1 matrix combinatorial problem

Source: https://mathoverflow.net/questions/287695
Credit: @Aryan-Poonacha

The question: let M be an n by n 0-1 matrix with rows r_i. Given a constant p in (0, 1/2], each row
has at least p n ones. Given a constant c in (0, 1), R_max is the maximum number of rows r such
that r r_i^T >= c n holds for less than n^(1/3) row indices i.
The ask stated here, quoted: `Do we have $R_{max}=\Theta(n^{1/3})$ for any constant $c>0$ and
$p \in (0,1/2]$ when $n$ approaches infinity?`
Answer given by this submission: no. `main` is the claim as asked (for every c in (0, 1) and every
p in (0, 1/2]); the submitted proof is a disproof of `main`.
Asks left out: the opening open-ended ask (what is R_max), the ask whether some construction gives
R_max = omega((1/p - 1)(n^(1/3) - 1)) for some c, and the question linked in the update.

There was no posted answer. The comments were read on 2026-11-29 UTC.
No comment gives the answer or the argument formalized here. The answer and proof in this
submission are its own.

Reading choices, all standard:
* `for any constant c > 0 and p` is read as for all c in (0, 1), the range the question gives for
  c, and all p in (0, 1/2]. The question itself writes `for some` where it means existence.
* The row index i runs over all rows of M, the row r itself included, as written.
* Rows are counted by row index, so equal rows count separately. The construction in the question
  itself counts its groups of equal rows this way.
* R_max is taken over all n by n 0-1 matrices whose rows each have at least p n ones. The count
  for one matrix is at most n, so the supremum below is a maximum.
-/

namespace OMA.S_mo_287695

/-- The number of rows `r = M j` of `M` such that `r r_i^T ≥ c n` holds for less than `n^(1/3)` row
indices `i`. -/
noncomputable def rowCount (n : ℕ) (c : ℝ) (M : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n =>
    ((Finset.univ.filter fun i : Fin n =>
      c * (n : ℝ) ≤ ((dotProduct (M j) (M i) : ℕ) : ℝ)).card : ℝ) <
      (n : ℝ) ^ ((1 : ℝ) / 3)).card

/-- `R_max`: the largest `rowCount` over the `n` by `n` 0-1 matrices whose rows each have at least
`p n` ones. -/
noncomputable def Rmax (p c : ℝ) (n : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℕ, (∀ i j, M i j = 0 ∨ M i j = 1) ∧
    (∀ i, p * (n : ℝ) ≤ ((∑ j, M i j : ℕ) : ℝ)) ∧ N = rowCount n c M}

theorem main : ∀ c : ℝ, 0 < c → c < 1 → ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (Rmax p c n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

end OMA.S_mo_287695
