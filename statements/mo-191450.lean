import Mathlib

/-!
# Dimension of certain polynomial spaces

Source: https://mathoverflow.net/questions/191450
Credit: @zarnab222-dev

For n pairs (omega_i, eta_i) of complex numbers with the omega_i pairwise distinct the source defines
Z_n^d(eta, omega) = { p in C[x] : deg(p) <= d, p'(omega_i) = eta_i p(omega_i) for all i } and states:
note if d >= 2n - 1, dim_C Z_n^d(eta, omega) = d + 1 - n (it then asks about smaller d).
This states that claim for all n, d with d >= 2n - 1, all eta and all injective omega.
Conventions: indices run over Fin n; deg(p) <= d is written p.natDegree <= d, which is equivalent
(the zero polynomial is included in both readings); p' is the formal derivative; the dimension is
Module.finrank over the complex numbers; for n = 0 the bound d >= 2n - 1 reads d >= 0.
-/

namespace OMA.S_mo_191450

/-- The space Z_n^d(eta, omega) as a complex subspace of the polynomial ring. -/
def Z (n d : ℕ) (ω η : Fin n → ℂ) : Submodule ℂ (Polynomial ℂ) where
  carrier := {p | p.natDegree ≤ d ∧
    ∀ i, (Polynomial.derivative p).eval (ω i) = η i * p.eval (ω i)}
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨(Polynomial.natDegree_add_le p q).trans (max_le hp hq), fun i => ?_⟩
    rw [Polynomial.derivative_add, Polynomial.eval_add, Polynomial.eval_add, hp' i, hq' i]
    ring
  zero_mem' := ⟨by simp, fun i => by simp⟩
  smul_mem' := by
    rintro c p ⟨hp, hp'⟩
    refine ⟨(Polynomial.natDegree_smul_le c p).trans hp, fun i => ?_⟩
    rw [Polynomial.derivative_smul, Polynomial.eval_smul, Polynomial.eval_smul, hp' i,
      smul_eq_mul, smul_eq_mul]
    ring

theorem main : ∀ (n d : ℕ) (ω η : Fin n → ℂ), Function.Injective ω → 2 * n - 1 ≤ d →
    Module.finrank ℂ (Z n d ω η) = d + 1 - n := by
  sorry

end OMA.S_mo_191450
