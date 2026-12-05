import Mathlib

/-!
# Congruent subgroups of PGL₂ vs SL₂

Source: https://mathoverflow.net/questions/500098
Credit: @yhay81

The question computes the principal congruence subgroup `Γ(N)` of `PGL₂` (defined through the
adjoint representation) and claims that it is exactly the image of the `Γ(N)` of `GL₂` under
`GL₂ → PGL₂`. A comment (and the answer) shows that it is larger: for `N = pq` with distinct
primes, a matrix `A ∈ GL₂(ℤ)` with `A ≡ I mod p` and `A ≡ -I mod q` acts trivially mod `N` in
the adjoint representation but is not `±` an element of the `Γ(N)` of `GL₂`.

That refutation is stated here for `N = 15`. The adjoint action of `A ∈ GL₂(ℤ)` is
`X ↦ A X A⁻¹` on `2 × 2` integer matrices, and `A` lies in the `Γ(15)` of `PGL₂` when this
action is the identity modulo `15`. The image of `A` in `PGL₂(ℤ) = GL₂(ℤ)/{±I}` lies in the
image of the `Γ(15)` of `GL₂` exactly when `A` or `-A` is congruent to `I` modulo `15`. The
claim is that some `A ∈ GL₂(ℤ)` acts trivially modulo `15` but no `B ∈ GL₂(ℤ)` with
`B ≡ I mod 15` equals `A` or `-A`.

Not stated here: the general `N = pq`, and the consequence about images of congruence
subgroups of `SL₂(ℚ)` in `PGL₂(ℚ)` (Milne's exercise).
-/

namespace OMA.S_mo_500098

theorem main :
    ∃ A : GL (Fin 2) ℤ,
      (∀ X : Matrix (Fin 2) (Fin 2) ℤ,
        ((A : Matrix (Fin 2) (Fin 2) ℤ) * X * ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).map
            (Int.cast : ℤ → ZMod 15) = X.map (Int.cast : ℤ → ZMod 15)) ∧
      ∀ B : GL (Fin 2) ℤ, (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod 15) = 1 →
        B ≠ A ∧ B ≠ -A := by
  sorry

end OMA.S_mo_500098
