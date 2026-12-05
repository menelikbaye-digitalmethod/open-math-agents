import Mathlib

/-!
# MathOverflow 504791: On iterated adic completions. Does $(M^{\wedge I})^{\wedge J}\cong M^{\wedge I+J}$ hold for finite ideals $I$, $J$ over a non-Noetherian base ring?

Source: https://mathoverflow.net/questions/504791
Credit: @YevhenDiachenko0

The post asks to prove or disprove two claims about commutative rings `R` and arbitrary `R`-modules
`M` (`AdicCompletion I M` is the classical completion `lim M / I^n M`):

* (C) for `a₁, ..., aₙ ∈ R`, with `M₀ = M` and `Mᵢ` the `(aᵢ)`-adic completion of `Mᵢ₋₁`, one has
  `Mₙ ≅ M^∧(a₁, ..., aₙ)`;
* (P) for finitely generated ideals `I`, `J`, one has `(M^∧I)^∧J ≅ M^∧(I+J)`.

`main` is the disjunction `(C) ∨ (P)`, so a proof of either settles the post positively and a
disproof refutes both.  Conventions: the elements `a₁, ..., aₙ` are a list, modules are bundled as
`ModuleCat` to iterate the completion, the ideal `(a₁, ..., aₙ)` is the span of the list's
elements, and all isomorphisms are `R`-linear equivalences (in (P) the post asks for an isomorphism
of modules over the `J`-adic completion of `R`, which is in particular `R`-linear, so the
`R`-linear version stated here is implied by the post's (P)).  All types live in `Type`.
-/

namespace OMA.S_mo_504791

/-- Iterated adic completion along the elements of a list `[a₁, ..., aₙ]`:
`M₀ = M`, `Mᵢ = (Mᵢ₋₁)^∧ aᵢ`; the result is `Mₙ`. -/
noncomputable def iter {R : Type} [CommRing R] : List R → ModuleCat.{0} R → ModuleCat.{0} R
  | [], M => M
  | a :: l, M => iter l (ModuleCat.of R (AdicCompletion (Ideal.span {a}) M))

/-- Claim (C): iterated adic completion is the completion along the ideal `(a₁, ..., aₙ)`. -/
def ClaimC : Prop :=
  ∀ (R : Type) [CommRing R] (l : List R) (M : ModuleCat.{0} R),
    Nonempty (iter l M ≃ₗ[R] AdicCompletion (Ideal.span {a | a ∈ l}) M)

/-- Claim (P): `(M^∧I)^∧J ≅ M^∧(I+J)` for finitely generated ideals `I`, `J`. -/
def ClaimP : Prop :=
  ∀ (R : Type) [CommRing R] (I J : Ideal R), I.FG → J.FG →
    ∀ (M : Type) [AddCommGroup M] [Module R M],
      Nonempty (AdicCompletion J (AdicCompletion I M) ≃ₗ[R] AdicCompletion (I ⊔ J) M)

theorem main : ClaimC ∨ ClaimP := by
  sorry

end OMA.S_mo_504791
