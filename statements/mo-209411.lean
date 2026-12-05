import Mathlib

/-!
The compression identity in Rota’s alternating conditional expectations.
Source: https://mathoverflow.net/questions/209411
Credit: @RGerhardt-Pressmind

The question asks what “dilation” means. This is its explicit probability-matrix model for every finite reversible stationary chain and every time. The two endpoints have joint law πᵢ(Pⁿ)ᵢⱼ. Read the inner sum as conditioning on X_n, then the outer sum as conditioning on X_0. By the Markov property conditioning an initial observable on the entire future from n gives the same answer as conditioning it on X_n. In the general stationary Markov realization these are the two conditional-expectation operators.
-/
namespace OMA.S_mo_209411

open Finset Matrix
noncomputable def backwards {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (w f : Fin N → ℝ) (j : Fin N) :=
  (∑ k, w k*a k j*f k)/w j

theorem main : ∀ (N : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) (w f : Fin N → ℝ),
  (∀ i, 0<w i) → (∑ i, w i)=1 → (∀ i j, 0≤P i j) → (∀ i, (∑ j, P i j)=1) →
  (∀ i j, w i * P i j = w j * P j i) → ∀ n : ℕ, ∀ i : Fin N,
    (∑ j, (P^n) i j*backwards (P^n) w f j) = ((P^(2*n)).mulVec f) i := by
  sorry

end OMA.S_mo_209411
