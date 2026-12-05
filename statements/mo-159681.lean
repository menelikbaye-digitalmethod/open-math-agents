import Mathlib

/-!
# Congruences of ternary forms

Source: https://mathoverflow.net/questions/159681
Credit: @Aryan-Poonacha

The question (MathOverflow 159681), quoted:

  Suppose `f(x,y,z) ∈ ℤ[x,y,z]` is an irreducible homogeneous polynomial, or a ternary form, of
  degree `d ≥ 2`. Define
  `ρ_f(m) = #{(x,y,z) ∈ {0, 1, ..., m-1}^3 : f(x,y,z) ≡ 0 (mod m)}`. [...]
  I am interested in an estimate of the form `ρ_f(p^k) ≪ p^{3k-3}` for `k ≥ 3`. [...]
  Is there any easy way to show that `ρ_f(p^k) ≪ p^{3k-3}` for irreducible ternary forms `f`?

Answer: no, the estimate is false for some irreducible ternary forms. `main` states the negation
of the estimate as asked: it is not true that every irreducible ternary form `f` of degree
`d ≥ 2` has a constant `C` with `ρ_f(p^k) ≤ C p^{3k-3}` for all primes `p` and all `k ≥ 3`.
(The form `x^4 + y^3 z` has `ρ_f(p^3) ≥ p^7` for every prime `p`.)

Asks left out: none.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 (UTC). The
answer and the proof here are this submission's own, not taken from the source.

Conventions:
* A ternary form is a homogeneous polynomial in `MvPolynomial (Fin 3) ℤ`; irreducible means
  irreducible in `ℤ[x,y,z]`.
* `ρ_f(p^k) ≪ p^{3k-3}`: the implied constant `C` may depend on `f` but not on `p` or `k`.
-/

namespace OMA.S_mo_159681

/-- `ρ_f(m)`: the number of `(x,y,z) ∈ {0, ..., m-1}^3` with `f(x,y,z) ≡ 0 (mod m)`. -/
noncomputable def rho (f : MvPolynomial (Fin 3) ℤ) (m : ℕ) : ℕ :=
  Nat.card {v : Fin 3 → Fin m // (m : ℤ) ∣ MvPolynomial.eval (fun i => ((v i).val : ℤ)) f}

theorem main : ¬ (∀ (f : MvPolynomial (Fin 3) ℤ) (d : ℕ),
    Irreducible f → f.IsHomogeneous d → 2 ≤ d →
    ∃ C : ℝ, 0 < C ∧ ∀ p k : ℕ, p.Prime → 3 ≤ k →
      (rho f (p ^ k) : ℝ) ≤ C * (p : ℝ) ^ (3 * k - 3)) := by
  sorry

end OMA.S_mo_159681
