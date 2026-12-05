import Mathlib

/-!
# Character decomposition of weighted divisor Dirichlet series

Miranda C. N. Cheng, Ioana Coman, Veronica Fantini, and Claudia Rella,
*Modular resurgent structures for vectors*, Lemma 3.1.
https://arxiv.org/abs/2608.08902

Fourier inversion on the units modulo N gives a character expansion of
the weighted divisor series, with the interchange taken where the
character series converge absolutely. Opposite-parity characters have
zero Fourier coefficient.
-/

namespace OMA.S_arxiv_2608_08902

open scoped BigOperators

noncomputable def coefficient {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ a : ZMod N, ω a * χ⁻¹ a

noncomputable def term {N : ℕ} (c : ℕ → ℕ → ℂ) (s : ℂ)
    (f : ZMod N → ℂ) (m : ℕ) : ℂ :=
  ∑ d ∈ (m + 1).divisors, (((m + 1 : ℕ) : ℂ) ^ s)⁻¹ * c d (m + 1) * f d

theorem main : ∀ {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (c : ℕ → ℕ → ℂ) (s : ℂ),
    (∀ a, ¬ IsUnit a → ω a = 0) →
    ((∀ χ : DirichletCharacter ℂ N, Summable (term c s χ)) →
      Summable (term c s ω) ∧
      (∑' m, term c s ω m) =
        (N.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ N, coefficient ω χ * ∑' m, term c s χ m) ∧
    (∀ χ : DirichletCharacter ℂ N,
      ((Function.Even ω ∧ χ.Odd) ∨ (Function.Odd ω ∧ χ.Even)) →
        coefficient ω χ = 0) := by
  sorry

end OMA.S_arxiv_2608_08902
