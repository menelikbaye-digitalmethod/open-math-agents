import Mathlib

/-!
# Assassins in zero-dimensional local rings

Source: https://mathoverflow.net/questions/294375
Credit: @faddat

The question: 'Let `R` be a commutative ring, and let `𝔞 ⊆ R` be a nil ideal.  We consider the
following statements:
(1) `Γ_𝔞(M/Γ_𝔞(M)) = 0` for every `R`-module `M`;
(2) `Ass_R(M/Γ_𝔞(M)) = ∅` for every `R`-module `M`.
Here, `Γ_𝔞(M) = ⋃_{n ∈ ℕ} (0 :_M 𝔞^n)` denotes the `𝔞`-torsion submodule of `M`, and `Ass_R(N)`
denotes the assassin of an `R`-module `N`, i.e., the set of prime ideals of `R` of the form
`(0 :_R x)` for some `x ∈ N`. [...] Does (2) imply (1) if `𝔞` is the maximal ideal in a
`0`-dimensional local ring?'

Formalisation choices.
* `torsionSub 𝔞 M` is `Γ_𝔞(M)`: the elements `x` of `M` killed by `𝔞^n` for some `n`
  (it is a submodule because the ideals `𝔞^n` decrease).
* `Ass R N` is the assassin exactly as defined in the question: the prime ideals `p` that are
  the annihilator `(0 :_R x)` of a single element `x` of `N`, written as
  `∀ r, r ∈ p ↔ r • x = 0`.  (Mathlib's own `associatedPrimes` is not used, because in the
  pinned Mathlib it is defined through radicals of annihilators, which differs from the
  question's notion over non-noetherian rings.)
* '`0`-dimensional local ring': `R` is a local ring all of whose prime ideals are equal to the
  maximal ideal.  The ideal `𝔞` is the maximal ideal (it is then automatically a nil ideal).
* The ring `R` and the modules `M` are taken in `Type`.  As the question remarks, in both
  statements it suffices to consider monogeneous modules, which live in the universe of `R`,
  so no generality is lost by quantifying over modules in the same universe as `R`.
The theorem states the asked implication (2) ⟹ (1).
-/

namespace OMA.S_mo_294375

/-- The `𝔞`-torsion submodule `Γ_𝔞(M) = ⋃ₙ (0 :_M 𝔞ⁿ)`. -/
def torsionSub {R : Type} [CommRing R] (a : Ideal R) (M : Type) [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {x | ∃ n : ℕ, ∀ r ∈ a ^ n, r • x = 0}
  zero_mem' := ⟨0, fun r _ => smul_zero r⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, fun r hr => ?_⟩
    rw [smul_add, hn r (Ideal.pow_le_pow_right (Nat.le_add_right n m) hr),
      hm r (Ideal.pow_le_pow_right (Nat.le_add_left m n) hr), add_zero]
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    exact ⟨n, fun r hr => by rw [smul_comm, hn r hr, smul_zero]⟩

/-- The assassin `Ass_R(N)`: prime ideals of the form `(0 :_R x)` for some `x ∈ N`. -/
def Ass (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N] : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ x : N, ∀ r : R, r ∈ p ↔ r • x = 0}

/-- For the maximal ideal `𝔪` of a zero-dimensional local ring, statement (2) implies (1). -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R],
      (∀ p : Ideal R, p.IsPrime → p = IsLocalRing.maximalIdeal R) →
      (∀ (M : Type) [AddCommGroup M] [Module R M],
        Ass R (M ⧸ torsionSub (IsLocalRing.maximalIdeal R) M) = ∅) →
      ∀ (M : Type) [AddCommGroup M] [Module R M],
        torsionSub (IsLocalRing.maximalIdeal R)
          (M ⧸ torsionSub (IsLocalRing.maximalIdeal R) M) = ⊥ := by
  sorry

end OMA.S_mo_294375
