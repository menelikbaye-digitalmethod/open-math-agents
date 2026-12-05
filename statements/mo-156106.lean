import Mathlib

/-!
# Asymptotics of partitions in at most n parts, bounded by r

Source: https://mathoverflow.net/questions/156106
Credit: @Aryan-Poonacha

The question defines, for positive integers n, r, w,

  $$ p_w(n,r)=\#\{ (i_1,...,i_r) | \, 0\leq i_1 \leq \dots \leq i_r\leq n, \,
  i_1+\dots+i_r=w\} $$

and takes $r=2s$ for a positive integer $s$. The ask, quoted:

  What I would like to know, then, would be the limit
  $$ \lim_{n\to +\infty} \frac{\sum_{w=0}^{2ns}p_w(n,2s)}{p_{ns}(n,2s)} $$
  i.e. the ratio between the total numbers of partitions and the biggest number of partitions.

Answer stated here: the limit is plus infinity, for every fixed positive integer s.

Left out: the further wish for the asymptotic behaviour of the numerator and of the denominator
separately, and the asker's unproved remark that p_{ns}(n,2s) is the largest of the numbers
p_w(n,2s). The limit is stated for the quotient exactly as displayed, so it does not depend on
that remark.

Conventions.
* `p w n r` is the number of r-tuples of integers 0 <= i_1 <= ... <= i_r <= n with sum w, as in
  the question; a tuple is a function on `Fin r`.
* The quotient is a quotient of real numbers, and tending to plus infinity is `Filter.atTop`.

The question had no accepted answer, no posted answer and no comment when read (2026-11-29 UTC).
The answer and the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_156106

/-- The number of tuples `0 ≤ i_1 ≤ ... ≤ i_r ≤ n` with sum `w`. -/
def p (w n r : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin r => Finset.range (n + 1)).filter
    (fun f => (∀ i j : Fin r, i ≤ j → f i ≤ f j) ∧ ∑ i, f i = w)).card

theorem main : ∀ s : ℕ, 0 < s →
    Filter.Tendsto
      (fun n : ℕ => (∑ w ∈ Finset.range (2 * n * s + 1), (p w n (2 * s) : ℝ)) /
        (p (n * s) n (2 * s) : ℝ))
      Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_156106
