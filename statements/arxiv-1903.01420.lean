import Mathlib

/-!
# Fibers of the type A Chevalley exponentiation maps lie on a simplex

Source: https://arxiv.org/abs/1903.01420 (James F. Davis, Patricia Hersh, Ezra Miller,
*Fibers of maps to totally nonnegative spaces*, Lemma 3.7, type A case)

> Consider any $w\in W\setminus \{ e\}$, any $(i_1,\dots ,i_d)$ satisfying
> $\delta (i_1,\dots ,i_d)=w$, and any $p\in U(w)$. Let $\Delta^{d-1}_K$ denote the subset of
> $\mathbb{R}_{\ge 0}^d$ having coordinates summing to $K$, namely a particular closed
> $(d-1)$-simplex within $\mathbb{R}^d$. Then
> $f_{(i_1,\dots ,i_d)}^{-1}(p)\cap \mathbb{R}_{\ge 0}^d = f_{(i_1,\dots ,i_d)}^{-1}(p)\cap \Delta_K^{d-1}$
> for some real number $K>0$.

In type A (Section 1 of the paper) $G = GL_n(\mathbb{R})$, $x_j(t) = I_n + tE_{j,j+1}$ for
$1 \le j \le n-1$, and $f_{(i_1,\dots,i_d)}(t_1,\dots,t_d) = x_{i_1}(t_1)\cdots x_{i_d}(t_d)$;
$U(w) = f_R(\mathbb{R}^e_{>0})$ for a reduced word $R$ of $w$, and $w \ne w'$ implies that $U(w)$
and $U(w')$ are disjoint.

What is stated: the type A case of the lemma (the general Lie group case is not stated here),
in a slightly stronger form: the hypotheses `w ≠ e`, `δ(i_1,…,i_d) = w`, `p ∈ U(w)` are replaced
by the single hypothesis `p ≠ 1`. This is weaker, since `U(e) = {I}` (the empty word) is disjoint
from `U(w)` for `w ≠ e`; so the statement below implies the type A case of the lemma for every
word, Demazure product and point of `U(w)`.

Conventions: the matrix size is `n + 1` (so the paper's `GL_n` is `GL_{n+1}` here), indices are
`Fin (n + 1)` starting at `0`, and the paper's `x_{j+1}` is `x n j` for `j : Fin n`, i.e.
`1 + E_{j, j+1}` scaled by `t`, with `E` given by `Matrix.single`. A word of length `d` is
`Q : Fin d → Fin n`, a point of `ℝ^d` is `t : Fin d → ℝ`, and `f n d Q t` is the ordered product
`x (Q 0) (t 0) * x (Q 1) (t 1) * ⋯`. `ℝ^d_{≥0}` is `∀ k, 0 ≤ t k` and `Δ_K^{d-1}` is
`(∀ k, 0 ≤ t k) ∧ ∑ k, t k = K`; the fiber is `f n d Q t = p`.
-/

namespace OMA.S_arxiv_1903_01420

/-- The type A one-parameter subgroup `x_j(t) = I + t E_{j,j+1}` in `(n+1) × (n+1)` matrices. -/
noncomputable def x (n : ℕ) (j : Fin n) (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 + Matrix.single j.castSucc j.succ t

/-- The map `f_Q(t_1, …, t_d) = x_{i_1}(t_1) ⋯ x_{i_d}(t_d)` for the word `Q = (i_1, …, i_d)`. -/
noncomputable def f (n d : ℕ) (Q : Fin d → Fin n) (t : Fin d → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (List.ofFn fun k => x n (Q k) (t k)).prod

theorem main : ∀ (n d : ℕ) (Q : Fin d → Fin n) (p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    p ≠ 1 → ∃ K : ℝ, 0 < K ∧
      {t : Fin d → ℝ | (∀ k, 0 ≤ t k) ∧ f n d Q t = p} =
        {t : Fin d → ℝ | ((∀ k, 0 ≤ t k) ∧ ∑ k, t k = K) ∧ f n d Q t = p} := by
  sorry

end OMA.S_arxiv_1903_01420
