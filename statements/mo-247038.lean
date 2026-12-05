import Mathlib

/-!
# Can we define the Mandelbrot set in terms of the generating function of the Catalan numbers?

Source: https://mathoverflow.net/questions/247038
The first decidable ask is whether the absolute values of the partial sums
of P at c are bounded if and only if the orbit P_n(c) stays bounded as n
tends to infinity.
The broader ask whether P can otherwise be used to define the Mandelbrot
set is left out.
There was no posted answer. The comments were read on 2026-11-29.
No comment gives the answer or the argument. The counterexample and proof
are this submission's own.
Credit: @Aryan-Poonacha
Here boundedness of P means boundedness of its partial sums, and P_n is
iteration of z mapped to z squared plus c, starting at zero.
-/
namespace OMA.S_mo_247038

theorem main : ∀ c : ℂ,
    (BddAbove (Set.range fun N : ℕ => ‖∑ n ∈ Finset.range N, (catalan n : ℂ) * c ^ n‖) ↔
      BddAbove (Set.range fun n : ℕ => ‖(fun z : ℂ => z ^ 2 + c)^[n] 0‖)) := by
  sorry

end OMA.S_mo_247038
