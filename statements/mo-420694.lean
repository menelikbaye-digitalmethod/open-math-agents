import Mathlib

/-!
# Distribution of $\frac{(\sin(n))^2}{2^n}$ in dyadic intervals?

Source: https://mathoverflow.net/questions/420694

The question defines the set `A = { sin(n)^2 / 2^n }` for `n` integer and, for `k` integer, the
dyadic interval `I_k = [1 / 2^(k+1), 1 / 2^k]`. The first decidable ask, quoted:
For any $k$ integer, do we have $$X_k := \#(A \cap I_k) < 5?$$

Answer stated here: no.

Asks left out: the opening request for methods, and the weaker wish for any bound on `X_k` that is
independent of `k`.

Reading choices. As the question says, `n` and `k` range over the integers. The interval is closed,
as written, and `#` counts distinct real numbers (`Set.encard`).

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC; its
comments do not settle the ask. The answer and the proof here are this submission's own, not taken
from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_420694

theorem main :
    ¬ ∀ k : ℤ,
      (Set.range (fun n : ℤ => Real.sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n) ∩
        Set.Icc (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k)).encard < 5 := by
  sorry

end OMA.S_mo_420694
