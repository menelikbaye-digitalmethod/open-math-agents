import Mathlib

/-!
# MathOverflow 161031: Do the automorphism groups of F_2 and G act transitively on the surjections from F_2 to G?

Source: https://mathoverflow.net/questions/161031
Credit: @YevhenDiachenko0

Let `F_2` be the free group on `x, y` and `G` a finite nonabelian group. `G` is called "nice" if
there is a surjection `ρ : F_2 → G` such that every surjection `F_2 → G` equals `α ∘ ρ ∘ φ` with
`α ∈ Aut(G)` and `φ ∈ Aut⁺(F_2)`, and "almost nice" if the same holds with `φ ∈ Aut(F_2)`.
The question: is every 2-generated (finite nonabelian) group nice or almost nice?

Conventions: `F_2 = FreeGroup (Fin 2)`; "2-generated" means that some surjection `F_2 → G` exists;
`Aut⁺(F_2)` is the index-2 subgroup of automorphisms acting on the abelianization `ℤ²` with
determinant `1` (the preimage of `SL_2(ℤ)` under `Aut(F_2) → Out(F_2) ≅ GL_2(ℤ)`), expressed by
`abDet φ = 1` with exponent sums. Since nice implies almost nice, `main` (each such group is nice
or almost nice) is the positive answer to both readings of the question.
-/

namespace OMA.S_mo_161031

/-- Exponent sum of the generator `i` in an element of the free group `F_2` on two generators. -/
def expSum (i : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))

/-- The determinant of the matrix by which an automorphism of `F_2` acts on the
abelianization `ℤ²` (rows: exponent sums of the images of the two generators). -/
def abDet (φ : MulAut (FreeGroup (Fin 2))) : ℤ :=
  Multiplicative.toAdd (expSum 0 (φ (FreeGroup.of 0))) *
      Multiplicative.toAdd (expSum 1 (φ (FreeGroup.of 1))) -
    Multiplicative.toAdd (expSum 1 (φ (FreeGroup.of 0))) *
      Multiplicative.toAdd (expSum 0 (φ (FreeGroup.of 1)))

/-- `G` is almost nice: some surjection `ρ : F_2 → G` reaches every surjection `F_2 → G` as
`α ∘ ρ ∘ φ` with `α ∈ Aut(G)` and `φ ∈ Aut(F_2)`. -/
def AlmostNice (G : Type) [Group G] : Prop :=
  ∃ ρ : FreeGroup (Fin 2) →* G, Function.Surjective ρ ∧
    ∀ σ : FreeGroup (Fin 2) →* G, Function.Surjective σ →
      ∃ (α : MulAut G) (φ : MulAut (FreeGroup (Fin 2))), ∀ w, σ w = α (ρ (φ w))

/-- `G` is nice: as `AlmostNice`, but with `φ ∈ Aut⁺(F_2)`, i.e. `φ` acts on the
abelianization with determinant `1`. -/
def Nice (G : Type) [Group G] : Prop :=
  ∃ ρ : FreeGroup (Fin 2) →* G, Function.Surjective ρ ∧
    ∀ σ : FreeGroup (Fin 2) →* G, Function.Surjective σ →
      ∃ (α : MulAut G) (φ : MulAut (FreeGroup (Fin 2))),
        abDet φ = 1 ∧ ∀ w, σ w = α (ρ (φ w))

theorem main : ∀ (G : Type) [Group G] [Finite G], (¬ ∀ g h : G, g * h = h * g) →
    (∃ ρ : FreeGroup (Fin 2) →* G, Function.Surjective ρ) → Nice G ∨ AlmostNice G := by
  sorry

end OMA.S_mo_161031
