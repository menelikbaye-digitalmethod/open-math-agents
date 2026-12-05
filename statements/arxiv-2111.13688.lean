import Mathlib

/-!
# On the time for a runner to get lonely

Source: https://arxiv.org/abs/2111.13688
Credit: @faddat

The paper (Rifford) formulates the Strong Lonely Runner Conjecture: for every integer d >= 1
there is an integer N >= 1 such that the following equivalent properties hold.

* (Covering form) [1, oo)^d is contained in K^d(delta_d) / K_[0,N-1](delta_d).
* (Obstruction form) For any w_1, ..., w_{d+1} > 0 there exists t >= 0 such that
  t <= N / min{w_1, ..., w_{d+1}} and t (w_1, ..., w_{d+1}) lies in K^{d+1}(delta_d).
* (Runner form) the corresponding statement for d + 2 runners.

Here delta_d = 1/(d+2), K(delta) is the union over k in N of the intervals
k + [delta, 1 - delta], and K^m(delta) is its m-th Cartesian power. The paper proves the
equivalence of the three forms and proves the conjecture for d = 1, 2, 3, 4 (that is, for
n = d + 2 = 3, 4, 5, 6 runners).

The statement below is the obstruction form.

* A nonnegative real x lies in K(delta) iff its fractional part lies in [delta, 1 - delta];
  since t >= 0 and w_i > 0 the numbers t w_i are nonnegative, so the membership
  t (w_1, ..., w_{d+1}) in K^{d+1}(delta_d) is the condition
  1/(d+2) <= fract(t w_i) <= 1 - 1/(d+2) for all i.
* As all w_i are positive, t <= N / min_i w_i holds iff t * w_i <= N for some i (namely for
  an index where the minimum is attained); this is how the time bound is written, which
  avoids a minimum over a finite family.

Sanity check: for d = 2, 3 and N = 1 (the paper proves N_1 = N_2 = N_3 = 1) a grid search
over t found a valid time for each of 300 random speed vectors; for d = 1 the grid search
succeeded except for speed pairs such as (2, 1), where the only valid times are isolated
boundary points (t = 1/3 gives fractional parts 2/3 and 1/3), which were checked by hand.
-/

namespace OMA.S_arxiv_2111_13688

/-- Strong Lonely Runner Conjecture (obstruction form): a static runner among d + 2 runners
becomes lonely within a bounded number N = N(d) of rounds of the slowest moving runner. -/
theorem main :
    ∀ (d : ℕ) (hd : 1 ≤ d),
   
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2) := by
  sorry

end OMA.S_arxiv_2111_13688
