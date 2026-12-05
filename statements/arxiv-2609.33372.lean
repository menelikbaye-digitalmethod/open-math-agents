import Mathlib

/-!
# Swapping the two poles leaves the means unchanged

Source: https://arxiv.org/abs/2609.33372 (Jakub Mareček, Enrico Biffis, Abigail Langbridge and
Robert Shorten, Identifying the Predictable Drift of a Semimartingale from Marginal Laws,
Remark 2.2, Canonical coordinates do not identify the allocation of poles)

> With $d=1$, known input and $z_0=m_0=0$, write $z_{k+1}=rz_k+u_k$ and
> $m_{k+1}=sm_k+cz_k$ for the population mean, so $\beta=s-1$ and $a=-r$.
> Eliminating $z$ gives $m_{k+2}=(r+s)m_{k+1}-rs\,m_k+cu_k$, symmetric in $r$ and
> $s$: interchanging them leaves every mean observation unchanged, for every input.
> So $(a,\beta,c)=(-0.2,-0.6,c)$ and $(-0.4,-0.8,c)$ are indistinguishable from the
> means [...]

What is stated: the three computational claims of the remark, for real parameters and an
arbitrary real input sequence `u`: (1) the second-order recurrence for `m` obtained by eliminating
`z`; (2) interchanging `r` and `s` gives the same mean sequence `m` for every input;
(3) the parameters `(a, β, c) = (−0.2, −0.6, c)` and `(−0.4, −0.8, c)`, i.e. `r = −a`,
`s = 1 + β`, give the same mean sequence for every `c` and every input. The further assertions of
the remark (membership in the acquiescent region, the role of the estimator) are not stated.

Conventions: sequences are maps `ℕ → ℝ` indexed from `k = 0`; `z 0 = m 0 = 0` as in the quote.
In (3) the recursions are written with `r = −a` and `s = 1 + β` substituted.
-/

namespace OMA.S_arxiv_2609_33372

theorem main :
    (∀ (r s c : ℝ) (u z m : ℕ → ℝ), z 0 = 0 → m 0 = 0 →
      (∀ k, z (k + 1) = r * z k + u k) → (∀ k, m (k + 1) = s * m k + c * z k) →
      ∀ k, m (k + 2) = (r + s) * m (k + 1) - r * s * m k + c * u k) ∧
    (∀ (r s c : ℝ) (u z m z' m' : ℕ → ℝ), z 0 = 0 → m 0 = 0 → z' 0 = 0 → m' 0 = 0 →
      (∀ k, z (k + 1) = r * z k + u k) → (∀ k, m (k + 1) = s * m k + c * z k) →
      (∀ k, z' (k + 1) = s * z' k + u k) → (∀ k, m' (k + 1) = r * m' k + c * z' k) →
      ∀ k, m' k = m k) ∧
    (∀ (c : ℝ) (u z m z' m' : ℕ → ℝ), z 0 = 0 → m 0 = 0 → z' 0 = 0 → m' 0 = 0 →
      (∀ k, z (k + 1) = -(-0.2 : ℝ) * z k + u k) →
      (∀ k, m (k + 1) = (1 + (-0.6 : ℝ)) * m k + c * z k) →
      (∀ k, z' (k + 1) = -(-0.4 : ℝ) * z' k + u k) →
      (∀ k, m' (k + 1) = (1 + (-0.8 : ℝ)) * m' k + c * z' k) →
      ∀ k, m' k = m k) := by
  sorry

end OMA.S_arxiv_2609_33372
