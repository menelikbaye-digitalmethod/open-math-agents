import Mathlib

/-!
# Locally finite subgroups of amalgamated free products

Source: https://mathoverflow.net/questions/503898 (asked 29 Nov 2025)

## The problem (as the source states it)

Consider an amalgamated free product $G = A \ast_C B$ and a locally finite subgroup $M \le G$.
Can I still claim that $M$ is included in some conjugate of $A$ or $B$?

## Formalization notes

* The amalgamated free product $A \ast_C B$ is formalized via `Monoid.PushoutI` indexed by
  `Bool` (`false` for `A`, `true` for `B`) with injective homomorphisms `fA : C →* A` and
  `fB : C →* B`.
* A subgroup `M` is locally finite if every finite subset `S : Finset M` generates a finite
  subgroup `Subgroup.closure (S : Set M)`.
* Conjugates of the images of `A` and `B` in `Monoid.PushoutI φ` are written using
  `Subgroup.map (MulAut.conj g).toMonoidHom (Monoid.PushoutI.of b).range`.
-/

namespace OMA.S_mo_503898

/-- Question: for every amalgamated free product `A *_C B` and every locally finite subgroup `M`,
must `M` be contained in some conjugate of `A` or `B`? -/
theorem main :
    ∀ (A B C : Type) [Group A] [Group B] [Group C]
      (fA : C →* A) (fB : C →* B),
      Function.Injective fA →
      Function.Injective fB →
      letI : ∀ b : Bool, Group (Bool.rec A B b) := fun b => match b with
        | false => inferInstanceAs (Group A)
        | true => inferInstanceAs (Group B)
      let φ : ∀ b : Bool, C →* Bool.rec A B b := fun b => match b with
        | false => fA
        | true => fB
      ∀ (M : Subgroup (Monoid.PushoutI φ)),
        (∀ S : Finset M, Finite (Subgroup.closure (S : Set M))) →
        ∃ g : Monoid.PushoutI φ,
          M ≤ Subgroup.map (MulAut.conj g).toMonoidHom (Monoid.PushoutI.of false).range ∨
          M ≤ Subgroup.map (MulAut.conj g).toMonoidHom (Monoid.PushoutI.of true).range := by
  sorry

end OMA.S_mo_503898
