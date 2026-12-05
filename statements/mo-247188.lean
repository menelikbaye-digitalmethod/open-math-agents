import Mathlib

/-!
# Associated primes and torsion functors

Source: https://mathoverflow.net/questions/247188
Credit: @xor2k

The post: 'Let R be a commutative ring, let a ⊆ R be an ideal, and let M be an R-module.
We denote by Γ_a(M) the a-torsion submodule of M, by Var(a) the set of primes containing a,
and by Ass_R(M) the set of associated primes of M. We have the following relations [...]:
(1) Ass_R(M) ∩ Var(a) = Ass_R(Γ_a(M)).
(2) Ass_R(M) \ Var(a) ⊆ Ass_R(M/Γ_a(M)).
The inclusion in (2) is an equality if M is noetherian, but not in general. [...]
Note that the supporting ideal in this example is not of finite type. Since torsion functors
whose supporting ideals are of finite type are often better behaved than arbitrary ones, we
may ask the following question:
Is the inclusion in (2) an equality if a is of finite type?'

`main` is the positive claim as asked: for every commutative ring `R`, every finitely
generated ideal `a` and every `R`-module `M`,
`Ass_R(M) \ Var(a) = Ass_R(M/Γ_a(M))`.

Reading choices.
* `Γ_a(M)` is the set of elements of `M` killed by some power of `a` (the usual
  `a`-torsion submodule), `torsion a M` below.
* `Ass_R(M)` is the set of prime ideals of the form `ann(x)` for some `x` in `M`, the
  standard definition and the one under which the relations and the example of the post
  hold; it is defined here as `Ass R M`. (Mathlib's `associatedPrimes` uses the radical of
  the annihilator, a different notion outside the noetherian case, so it is not used.)
* `Var(a)` is the set of prime ideals containing `a`; since members of `Ass` are prime,
  removing `Var(a)` is removing the ideals that contain `a`.
* 'of finite type' means finitely generated (`Ideal.FG`).
* Rings and modules are taken in `Type` (universe zero).
* The EDIT of the post adds further questions about weakly associated primes; they are
  not part of the question stated here.

No answer was posted in the available dump of the page (it ends April 2024; nothing was
accepted, and later answers were not available), so nothing on the page settles the claim.
-/

namespace OMA.S_mo_247188

/-- The `a`-torsion submodule `Γ_a(M)`: the elements killed by some power of `a`. -/
def torsion {R : Type} [CommRing R] (a : Ideal R) (M : Type) [AddCommGroup M] [Module R M] :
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

/-- The associated primes of `M`: the prime ideals that are the annihilator of an element. -/
def Ass (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ x : M, ∀ r : R, r ∈ p ↔ r • x = 0}

/-- The claim asked about: equality in (2) for finitely generated `a`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (a : Ideal R) (M : Type) [AddCommGroup M] [Module R M],
      a.FG → Ass R M \ {p | a ≤ p} = Ass R (M ⧸ torsion a M) := by
  sorry

end OMA.S_mo_247188
