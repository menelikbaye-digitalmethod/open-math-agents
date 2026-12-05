import Mathlib

/-!
# The Frobenius Mandelbrot set in the ring of integers modulo p² has p² − p + 1 points

Source: https://arxiv.org/abs/2305.17848, Lemma 1 in Section 2.5 (Oliver Knill,
"Mandelbulb, Mandelbrot, Mandelring and Hopfbrot")

For a finite ring R with unit, the paper calls Mandelbrot set (with initial point 0 and escape
point 1) of the family T_c(z) = z^d + c the set of parameters c in R for which the orbit of 0
under T_c does not contain 1. Lemma 1 treats the case d = p, a prime, in the ring Z_{p²}: the
Mandelbrot set of T_c(x) = x^p + c with initial point 0 and escape point 1 has exactly
p² − p + 1 elements.

Modelling notes. The ring Z_{p²} is taken to be the ring `ZMod (p ^ 2)` of integers modulo p²;
this is the reading under which the paper's proof (which reduces the orbit modulo p) makes sense
and under which the stated count is correct. (The surrounding text of the paper also speaks of
a field with p² elements; in that field the map x ↦ x^p is the Frobenius automorphism and the
count would be different, so that reading is not the one formalized.) The orbit of 0 is
{T_c^n(0) : n ≥ 0}, including the initial point itself, as in the paper's definition of an orbit.
The lemma is stated for every prime p, with no further hypothesis. The paper's open question
about connectedness of such Mandelbrot sets is not what is stated here.
-/

namespace OMA.S_arxiv_2305_17848

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    Nat.card {c : ZMod (p ^ 2) // ∀ n : ℕ, (fun x : ZMod (p ^ 2) => x ^ p + c)^[n] 0 ≠ 1} =
      p ^ 2 - p + 1 := by
  sorry

end OMA.S_arxiv_2305_17848
