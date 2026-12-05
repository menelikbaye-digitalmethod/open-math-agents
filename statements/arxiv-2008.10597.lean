import Mathlib

/-!
# The type A₃ Plücker quadric for Baxter Q-functions

Simon Ekhammar, Hongfei Shu and Dmytro Volin, *Extended systems of Baxter
Q-functions and fused flags I: simply-laced case*, equation (2.24a), in its
sl₄ form, with the Wronskians of equations (1.5) and (1.21).
https://arxiv.org/abs/2008.10597

The spectral parameter is expressed as an integer index on a shift orbit, as
in the paper. The six two-index Q-functions are the two-by-two minors of
the two shifted Q-vectors. The vanishing epsilon contraction of these minors
is written in its three-term Plücker form.
-/

namespace OMA.S_arxiv_2008_10597

def twoIndexQ (Q : Fin 4 → ℤ → ℂ) (a b : Fin 4) (n : ℤ) : ℂ :=
  Q a (n + 1) * Q b (n - 1) - Q b (n + 1) * Q a (n - 1)

theorem main : ∀ (Q : Fin 4 → ℤ → ℂ) (n : ℤ),
    twoIndexQ Q 0 1 n * twoIndexQ Q 2 3 n -
      twoIndexQ Q 0 2 n * twoIndexQ Q 1 3 n +
      twoIndexQ Q 0 3 n * twoIndexQ Q 1 2 n = 0 := by
  sorry

end OMA.S_arxiv_2008_10597
