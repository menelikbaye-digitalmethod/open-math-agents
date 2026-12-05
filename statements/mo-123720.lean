import Mathlib

/-!
# p-adic Lie theory

Source: https://mathoverflow.net/questions/123720
Credit: @Aryan-Poonacha

After recalling surjectivity of the complex matrix exponential the author asks
whether it is true for p-adic cases. The later request for references and comments
is left out. There was no accepted answer on 2026-11-29 UTC. The negative answer
and proof here are this submission's own.

We use the field $\mathbb C_p$ mentioned in the question. A matrix is an exponential
value when the exponential power series converges to it.
-/

namespace OMA.S_mo_123720

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ¬ (∀ n : ℕ, 0 < n → ∀ A : (Matrix (Fin n) (Fin n) ℂ_[p])ˣ,
      ∃ X : Matrix (Fin n) (Fin n) ℂ_[p],
        HasSum (fun k : ℕ => (k.factorial : ℂ_[p])⁻¹ • X ^ k)
          (A : Matrix (Fin n) (Fin n) ℂ_[p])) := by
  sorry

end OMA.S_mo_123720
