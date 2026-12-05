import Mathlib

/-!
# Growth in a vector space over a finite field

Source: https://mathoverflow.net/questions/275874
Credit: @jarrettbranch

The asker wonders about the *Statement: For every `ε > 0` there exists `b ∈ ℤ⁺` such that if `A` is
a subset of `V`, an `n`-dimensional vector space over a finite field `𝔽_q`, of size at least
`|V|^ε`, then there exist linear transformations `T_1, …, T_b ∈ GL(V)` such that
`T_1(A) + ⋯ + T_b(A) = V`* (known for `n = 1`), and asks whether it is true.

Conventions:
* `V = 𝔽_q^n` is `Fin n → F` for a finite field `F` on any type; `GL(V)` is the group of linear
  automorphisms `V ≃ₗ[F] V`. The sumset `T_1(A) + ⋯ + T_b(A) = V` means every `v` is
  `Σ_i T_i(a_i)` with all `a_i ∈ A`.
* `main` states the affirmative answer, with `b` depending only on `ε`.
-/

namespace OMA.S_mo_275874

/-- The statement of mo-275874, in the affirmative. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [Fintype F] (n : ℕ)
    (A : Finset (Fin n → F)), (Fintype.card (Fin n → F) : ℝ) ^ ε ≤ A.card →
    ∃ T : Fin b → ((Fin n → F) ≃ₗ[F] (Fin n → F)), ∀ v : Fin n → F,
      ∃ a : Fin b → (Fin n → F), (∀ i, a i ∈ A) ∧ ∑ i, T i (a i) = v := by
  sorry

end OMA.S_mo_275874
