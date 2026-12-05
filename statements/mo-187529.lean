import Mathlib

/-!
# Rational conjugation of elements of a finite group

Source: https://mathoverflow.net/questions/187529
Credit: @CydeWeys

MathOverflow #187529 asks:
Let `G` be a finite group. Two elements `x` and `y` of `G` are rationally conjugate (`x ~_r y`)
if and only if `⟨x⟩` and `⟨y⟩` are conjugate subgroups of `G`. Let `A` be the set of all
character values of `G`, and let `H` be the Galois group of `ℚ(A) / ℚ`. Are the orbits of `H` on
conjugacy classes of `G` the same as the equivalence classes of `~_r`?

The answer is affirmative for every finite group `G`.

Formalization choices:
* `RationallyConjugate x y` states that `⟨x⟩ = Subgroup.zpowers x` and `⟨y⟩ = Subgroup.zpowers y`
  are conjugate in `G` via `MulAut.conj g`.
* `charValues G` is the set of all `LinearMap.trace ℂ V (ρ g)` over finite-dimensional complex
  representations `ρ : Representation ℂ G V` (`V : Type`) and `g : G`.
* `charField G := IntermediateField.adjoin ℚ (charValues G)` is `ℚ(A) ⊆ ℂ`, with Galois group
  `charField G ≃ₐ[ℚ] charField G`.
* `theorem main` states both that the Galois action on `ConjClasses G` determined by
  `σ (χ(x)) = χ(y)` for all characters `χ` is well-defined (unique conjugacy class `c`), and
  that two elements lie in the same `H`-orbit if and only if they are rationally conjugate.
-/

namespace OMA.S_mo_187529

noncomputable section

/-- Two elements `x, y : G` are rationally conjugate if `⟨x⟩` and `⟨y⟩` are conjugate subgroups. -/
def RationallyConjugate {G : Type} [Group G] (x y : G) : Prop :=
  ∃ g : G, (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers y

/-- The set of all character values of finite-dimensional complex representations of `G`. -/
def charValues (G : Type) [Group G] [Fintype G] : Set ℂ :=
  {z | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V) (g : G), LinearMap.trace ℂ V (ρ g) = z}

/-- The character field `ℚ(A)` inside `ℂ`. -/
def charField (G : Type) [Group G] [Fintype G] : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (charValues G)

/-- Character value of `ρ` at `g`, viewed as an element of `charField G`. -/
def charVal {G : Type} [Group G] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) : charField G :=
  ⟨LinearMap.trace ℂ V (ρ g),
    IntermediateField.subset_adjoin ℚ (charValues G)
      ⟨V, inferInstance, inferInstance, inferInstance, ρ, g, rfl⟩⟩

/-- For every finite group `G`, `Gal(ℚ(A)/ℚ)` acts uniquely on `ConjClasses G` via character
values, and its orbits coincide with rational conjugacy classes. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G],
      (∀ (σ : charField G ≃ₐ[ℚ] charField G) (x : G),
        ∃! c : ConjClasses G, ∀ y, ConjClasses.mk y = c →
          ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
            (ρ : Representation ℂ G V),
            (σ (charVal ρ x) : ℂ) = LinearMap.trace ℂ V (ρ y)) ∧
      (∀ x y : G,
        (∃ σ : charField G ≃ₐ[ℚ] charField G,
          ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
            (ρ : Representation ℂ G V),
            (σ (charVal ρ x) : ℂ) = LinearMap.trace ℂ V (ρ y)) ↔
        RationallyConjugate x y) := by
  sorry

end

end OMA.S_mo_187529
