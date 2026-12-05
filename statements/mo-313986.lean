import Mathlib

/-!
# Bounding the derived length of a solvable group given the degrees of the irreducible monomial characters

Source: https://mathoverflow.net/questions/313986
Credit: @xor2k

The question (MathOverflow 313986) reads:
  Say you are only given the set of degrees of the monomial irreducible characters of a solvable
  group. Then how much is known about its derived length? Let's denote this set by m.c.d(G). It
  is not too difficult to show that if |m.c.d(G)|=1 then G must be abelian. Is it known that if
  |m.c.d(G)|=2 then G is metabelian for example? Or perhaps something similar?

What is stated: the one precise claim of the post, as the positive claim
  'if G is a finite solvable group and |m.c.d(G)| = 2 then G is metabelian'.
The open-ended parts ('how much is known', 'or perhaps something similar') and the premise about
|m.c.d(G)| = 1 are not stated.

Reading choices:
* Groups are finite (the post is about character degrees of finite solvable groups, tag
  finite-groups) and are taken in `Type` (every finite group has a copy there). Characters are
  complex characters.
* A linear character of a subgroup H is a homomorphism from H to the nonzero complex numbers.
* The character induced from H to G by a linear character psi is given by the usual formula
  (Ind psi)(g) = (1/|H|) * sum over x in G of psi0(x^-1 g x), where psi0 is psi on H and 0
  outside H: `indChar`.
* An irreducible character of G is the character (trace function) of an irreducible
  representation of G on a finite dimensional complex vector space: `IsIrrChar`, with Mathlib's
  `Representation.IsIrreducible` and `Representation.character`.
* A character is monomial if it is induced from a linear character of some subgroup (the whole
  group and the trivial subgroup are allowed): `IsMonomial`. So m.c.d(G) is the set of the degrees
  chi(1) of the characters chi of G that are both irreducible and monomial: `mcd`, a set of
  complex numbers (the degrees are natural numbers, counted as complex numbers).
* |m.c.d(G)| = 2 is `(mcd G).ncard = 2`.
* Metabelian means derived length at most 2: the second derived subgroup is trivial,
  `derivedSeries G 2 = ⊥`.

Disclosure: the claim is false, and an answer on the page already says so: the answer 314010
(not accepted; its author is not recorded in the copy of the page available to us) gives the
counterexample SL(2,3) of order 24, with character degrees 1, 2, 3, no monomial character of
degree 2, m.c.d = {1, 3} and derived length 3, found by a computer check. The copy of the page
available to us is a dump ending April 2024; the answer was not accepted there, and later
answers were not available.
-/

namespace OMA.S_mo_313986

open scoped Classical in
/-- The class function induced from a subgroup `H` of a finite group `G` by a linear character
`ψ` of `H`: `g ↦ (1/|H|) * ∑ x, ψ0 (x⁻¹ g x)`, where `ψ0` is `ψ` on `H` and `0` outside `H`. -/
noncomputable def indChar {G : Type} [Group G] (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ *
    ∑ᶠ x : G, if h : x⁻¹ * g * x ∈ H then ((ψ ⟨x⁻¹ * g * x, h⟩ : ℂˣ) : ℂ) else 0

/-- `χ` is an irreducible complex character of `G`: the character of an irreducible
representation of `G` on a finite dimensional complex vector space. -/
def IsIrrChar {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ ρ.character = χ

/-- `χ` is monomial: induced from a linear character of some subgroup. -/
def IsMonomial {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (H : Subgroup G) (ψ : H →* ℂˣ), χ = indChar H ψ

/-- The set m.c.d(G) of the degrees `χ 1` of the monomial irreducible characters of `G`. -/
def mcd (G : Type) [Group G] : Set ℂ :=
  {z | ∃ χ : G → ℂ, IsIrrChar χ ∧ IsMonomial χ ∧ χ 1 = z}

/-- The claim asked about: a finite solvable group with exactly two degrees of monomial
irreducible characters is metabelian. -/
theorem main : ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → (mcd G).ncard = 2 →
    derivedSeries G 2 = ⊥ := by
  sorry

end OMA.S_mo_313986
