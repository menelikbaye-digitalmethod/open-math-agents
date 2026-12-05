import Mathlib

/-!
# Extension property for unipotent linear groups over rings

Source: https://mathoverflow.net/questions/237252

Question (quoted): "Let $G$ contain a normal unipotent subgroup $N$, where $R$ is a unital
commutative ring of characteristic zero, $n\geq 4$, and it is assumed that $G/N$ is unipotent.
Is it true that $G$ is also unipotent? What if $N$ is isomorphic to a subgroup of $U(n,R)$; the
group of upper uni-triangular matrices?"

The asker's clarifications (comments): "for argument's sake let us suppose that $G$ is unipotent
if it is isomorphic to some (proper) subgroup of upper uni-triangular matrices", and, since
`G/N` is not naturally a matrix group, "This really should be a question on abstract groups
with representations in GL$(n,R)$."

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* Following the asker's comments, unipotence is a property of abstract groups: `Γ` is unipotent
  over `R` (`IsUnip R Γ`) if it is isomorphic to a subgroup of `U(m, R)` for some `m`, i.e. there
  is an injective homomorphism `Γ →* GL (Fin m) R` all of whose values are upper unitriangular.
  The size `m` is free (not tied to `n`) and the word "proper" is dropped; both only weaken the
  hypotheses on `N` and `G/N`.
* The same ring `R` is used for `G`, `N` and `G/N`.
* `G` is an arbitrary subgroup of `GL (Fin n) R` (no algebraicity), `N` an arbitrary normal
  subgroup of `G`, and `G ⧸ N` the abstract quotient group.
* `R` is a commutative ring with `CharZero R` (characteristic zero); `n ≥ 4`.
* `main` states the asker's claim: unipotence of `N` and of `G/N` implies unipotence of `G`.
  The variant "`N` isomorphic to a subgroup of `U(n,R)`" is a special case of the hypothesis
  on `N` as modelled here and is not stated separately.
-/

namespace OMA.S_mo_237252

/-- `A` is upper unitriangular: ones on the diagonal and zeros below it. -/
def IsUpperUnitriangular {R : Type} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    Prop :=
  ∀ i j : Fin m, j ≤ i → A i j = if i = j then 1 else 0

/-- The abstract group `Γ` is unipotent over `R`: it is isomorphic to a subgroup of the group
`U(m, R)` of upper unitriangular matrices for some `m`, i.e. it has a faithful representation
in `GL (Fin m) R` by upper unitriangular matrices. -/
def IsUnip (R : Type) [CommRing R] (Γ : Type) [Group Γ] : Prop :=
  ∃ (m : ℕ) (f : Γ →* GL (Fin m) R), Function.Injective f ∧
    ∀ γ : Γ, IsUpperUnitriangular (f γ : Matrix (Fin m) (Fin m) R)

/-- The asker's claim: for a commutative ring `R` of characteristic zero, `n ≥ 4`, a subgroup
`G ≤ GL (Fin n) R` and a normal subgroup `N` of `G`, if `N` and `G/N` are unipotent then so
is `G`. -/
theorem main : ∀ (R : Type) [CommRing R] [CharZero R] (n : ℕ), 4 ≤ n →
    ∀ (G : Subgroup (GL (Fin n) R)) (N : Subgroup G) [N.Normal],
      IsUnip R N → IsUnip R (G ⧸ N) → IsUnip R G := by
  sorry

end OMA.S_mo_237252
