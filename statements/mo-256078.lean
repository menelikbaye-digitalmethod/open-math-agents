import Mathlib

/-!
# A finite group with regular outer automorphism actions on generating pairs

The target is the existence question posed on MathOverflow by stupid_question_bot.
Each fiber over a surjection to the Klein four group must have cardinality
n squared. An outer automorphism subgroup isomorphic to the product of two cyclic groups of order n must act
freely and transitively on each fiber.

Surjective homomorphisms from the free group on two generators encode generating
pairs. Quotienting by simultaneous conjugation gives the source's orbit set.
The final condition uses the lifts of the standard generators of SL(2, Z) under
the rank-two Nielsen identification of the outer automorphism group with GL(2, Z).
The equivalence closure of their moves and simultaneous conjugation gives
precisely the orbits on conjugacy classes under the orientation-preserving action.

Source: https://mathoverflow.net/questions/256078/looking-for-a-finite-group-satisfying-certain-properties
Credit: @Ho2ru
-/

namespace OMA.S_mo_256078

abbrev F₂ := FreeGroup (Fin 2)
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

def SurjHom (G : Type) [Group G] :=
  { f : F₂ →* G // Function.Surjective f }

def conjugate {G : Type} [Group G] (a b : SurjHom G) : Prop :=
  ∃ g : G, ∀ x : F₂, b.val x = g * a.val x * g⁻¹

def conjugationSetoid (G : Type) [Group G] : Setoid (SurjHom G) where
  r := conjugate
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨1, fun x => by simp⟩
    · rintro a b ⟨g, hg⟩
      refine ⟨g⁻¹, fun x => ?_⟩
      rw [hg x]
      group
    · rintro a b c ⟨g, hg⟩ ⟨h, hh⟩
      refine ⟨h * g, fun x => ?_⟩
      rw [hh x, hg x]
      group

def GenClasses (G : Type) [Group G] := Quotient (conjugationSetoid G)

def postcompose {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (a : SurjHom G) : SurjHom H :=
  ⟨f.comp a.val, hf.comp a.property⟩

def induced {G : Type} [Group G] (f : G →* Klein)
    (hf : Function.Surjective f) : GenClasses G → SurjHom Klein :=
  Quotient.lift (postcompose f hf) (by
    rintro a b ⟨g, hg⟩
    apply Subtype.ext
    exact MonoidHom.ext fun x => by
      change f (a.val x) = f (b.val x)
      rw [hg x, map_mul, map_mul, map_inv]
      simp [mul_right_comm])

def autOnClasses {G : Type} [Group G] (φ : MulAut G) : GenClasses G → GenClasses G :=
  Quotient.map (postcompose φ.toMonoidHom φ.surjective) (by
    rintro a b ⟨g, hg⟩
    refine ⟨φ g, fun x => ?_⟩
    change φ (b.val x) = φ g * φ (a.val x) * (φ g)⁻¹
    simp [hg x])

def inner (G : Type) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

instance inner_normal (G : Type) [Group G] : (inner G).Normal := by
  constructor
  intro φ hφ ψ
  obtain ⟨g, rfl⟩ := hφ
  refine ⟨ψ g, ?_⟩
  ext x
  simp [mul_assoc, MulAut.mul_apply]

abbrev Outer (G : Type) [Group G] := MulAut G ⧸ inner G

def regularOnFibers {G : Type} [Group G] (f : G →* Klein)
    (hf : Function.Surjective f) (P : Subgroup (Outer G)) : Prop :=
  (∀ φ : MulAut G, QuotientGroup.mk φ ∈ P → ∀ c : GenClasses G,
    induced f hf (autOnClasses φ c) = induced f hf c) ∧
  (∀ c d : GenClasses G, induced f hf c = induced f hf d →
    ∃! p : P, ∃ φ : MulAut G,
      (QuotientGroup.mk φ : Outer G) = p.val ∧ autOnClasses φ c = d)

def generatorStep {G : Type} [Group G] (a b : SurjHom G) : Prop :=
  let x := FreeGroup.of (0 : Fin 2)
  let y := FreeGroup.of (1 : Fin 2)
  conjugate a b ∨
    (b.val x = (a.val y)⁻¹ ∧ b.val y = a.val x) ∨
    (b.val x = a.val x ∧ b.val y = a.val x * a.val y)

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (n : ℕ),
      0 < n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 8 ∧
      ∃ (f : G →* Klein) (hf : Function.Surjective f),
        Function.Surjective (induced f hf) ∧
        (∀ q : SurjHom Klein, Nat.card {c : GenClasses G // induced f hf c = q} = n ^ 2) ∧
        (∃ P : Subgroup (Outer G), Nonempty (P ≃* Multiplicative (ZMod n × ZMod n)) ∧
          regularOnFibers f hf P) ∧
        (∀ a b : SurjHom G, Relation.EqvGen generatorStep a b) := by
  sorry

end OMA.S_mo_256078
