import Mathlib

/-!
# Nonemptiness of the two Betti moduli spaces in Section 6.3

Jean Douçot and Andreas Hohl, *A topological algorithm for the Fourier transform
of Stokes data at infinity*, Lemma 6.3.
https://arxiv.org/abs/2402.05108

For the slopes 5/3 and 5/2, the spaces are given by the explicit Stokes matrix
product equations in Section 6.3. Each equation has a solution precisely when
the corresponding formal monodromy parameter is one. The ranks and slopes here
follow the explicit equations, since the slope labels in Lemma 6.3 are swapped.
-/

namespace OMA.S_arxiv_2402_05108

def rankThreeProduct (τ : ℂ) (s : Fin 10 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, τ; 1, 0, 0; 0, 1, 0] *
    !![1, 0, s 9; 0, 1, 0; 0, 0, 1] *
    !![1, s 8, 0; 0, 1, 0; 0, 0, 1] *
    !![1, 0, 0; 0, 1, 0; 0, s 7, 1] *
    !![1, 0, 0; 0, 1, 0; s 6, 0, 1] *
    !![1, 0, 0; s 5, 1, 0; 0, 0, 1] *
    !![1, 0, 0; 0, 1, s 4; 0, 0, 1] *
    !![1, 0, s 3; 0, 1, 0; 0, 0, 1] *
    !![1, s 2, 0; 0, 1, 0; 0, 0, 1] *
    !![1, 0, 0; 0, 1, 0; 0, s 1, 1] *
    !![1, 0, 0; 0, 1, 0; s 0, 0, 1]

def rankTwoProduct (τ : ℂ) (t : Fin 5 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, τ; -1, 0] * !![1, 0; t 4, 1] * !![1, t 3; 0, 1] *
    !![1, 0; t 2, 1] * !![1, t 1; 0, 1] * !![1, 0; t 0, 1]

theorem main : ∀ τ τhat : ℂ, τ ≠ 0 → τhat ≠ 0 →
    ((∃ s, rankThreeProduct τ s = 1) ↔ τ = 1) ∧
    ((∃ t, rankTwoProduct τhat t = 1) ↔ τhat = 1) := by
  sorry

end OMA.S_arxiv_2402_05108
