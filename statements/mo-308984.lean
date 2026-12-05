import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finite.Prod

/-!
# Given any group G, how can we construct another group H such that G is isomorphic to the commutator subgroup H' of H?

Source: https://mathoverflow.net/questions/308984

For an arbitrary group \(G\), choose an abelian quotient group \(A\), a family of
automorphisms of \(G\) indexed by \(A\), and a normalized factor set with values in \(G\).
The factor system gives an explicit group law on \(G \times A\). The test on the data
requires the first coordinates of the commutators, expressed directly in the data,
to generate \(G\). The resulting groups are exactly those with derived subgroup
isomorphic to \(G\). Two constructions give isomorphic groups exactly when their
data are related by isomorphisms on the kernel and quotient and a change of section.
The finite groups are obtained by taking both \(G\) and \(A\) finite.
-/

namespace OMA.S_mo_308984

universe u v w

/-- The automorphisms and factors arising from a normalized section of an extension. -/
structure FactorSystem (G : Type u) (A : Type v) [Group G] [CommGroup A] where
  act : A → MulAut G
  factor : A → A → G
  act_one : act 1 = 1
  factor_one_left : ∀ a, factor 1 a = 1
  factor_one_right : ∀ a, factor a 1 = 1
  twist : ∀ a b x, act a (act b x) * factor a b = factor a b * act (a * b) x
  cocycle : ∀ a b c, factor a b * factor (a * b) c = act a (factor b c) * factor a (b * c)

namespace FactorSystem

variable {G : Type u} {A : Type v} {B : Type w} [Group G] [CommGroup A] [CommGroup B]

/-- The underlying type of the group constructed from the factor system. -/
def Total (_ : FactorSystem G A) := G × A

instance (D : FactorSystem G A) : Group D.Total := by
  letI : One D.Total := ⟨(1, 1)⟩
  letI : Mul D.Total := ⟨fun x y => (x.1 * D.act x.2 y.1 * D.factor x.2 y.2, x.2 * y.2)⟩
  letI : Inv D.Total := ⟨fun x => ((D.act x.2⁻¹ x.1 * D.factor x.2⁻¹ x.2)⁻¹, x.2⁻¹)⟩
  apply Group.ofLeftAxioms
  · rintro ⟨g, a⟩ ⟨h, b⟩ ⟨k, c⟩
    apply Prod.ext
    · change (g * D.act a h * D.factor a b) * D.act (a * b) k * D.factor (a * b) c =
        g * D.act a (h * D.act b k * D.factor b c) * D.factor a (b * c)
      calc
        _ = g * D.act a h * (D.factor a b * D.act (a * b) k) * D.factor (a * b) c := by
          simp only [mul_assoc]
        _ = g * D.act a h * D.act a (D.act b k) * (D.factor a b * D.factor (a * b) c) := by
          rw [← D.twist]
          simp only [mul_assoc]
        _ = _ := by rw [D.cocycle]; simp only [map_mul, mul_assoc]
    · exact mul_assoc _ _ _
  · rintro ⟨g, a⟩
    change (1 * D.act 1 g * D.factor 1 a, 1 * a) = (g, a)
    simp [D.act_one, D.factor_one_left]
  · rintro ⟨g, a⟩
    change ((D.act a⁻¹ g * D.factor a⁻¹ a)⁻¹ * D.act a⁻¹ g * D.factor a⁻¹ a,
      a⁻¹ * a) = ((1 : G), (1 : A))
    simp [mul_assoc]

/-- The first coordinates of the commutators, computed from the input data. -/
def commutatorValues (D : FactorSystem G A) : Set G :=
  {x | ∃ (g h : G) (a b : A), x =
    (g * D.act a h * D.factor a b) * (h * D.act b g * D.factor b a)⁻¹}

/-- The test that the derived subgroup is the whole embedded kernel. -/
def Generates (D : FactorSystem G A) : Prop :=
  Subgroup.closure D.commutatorValues = ⊤

/-- Changes of coordinates relating two normalized factor systems. -/
def Related (D : FactorSystem G A) (E : FactorSystem G B) : Prop :=
  ∃ (f : G ≃* G) (q : A ≃* B) (t : A → G), t 1 = 1 ∧
    (∀ a x, f (D.act a x) * t a = t a * E.act (q a) (f x)) ∧
    (∀ a b, f (D.factor a b) * t (a * b) =
      t a * E.act (q a) (t b) * E.factor (q a) (q b))

end FactorSystem

/-- Factor systems classify the groups with a prescribed derived subgroup up to isomorphism. -/
theorem main :
    ∀ (G : Type u) [Group G],
      (∀ (H : Type v) [Group H], Nonempty (G ≃* commutator H) ↔
        ∃ (A : Type v) (aGroup : CommGroup A), letI := aGroup
          ∃ D : FactorSystem G A, D.Generates ∧ Nonempty (D.Total ≃* H)) ∧
      (∀ (A : Type v) (B : Type w) [CommGroup A] [CommGroup B]
        (D : FactorSystem G A) (E : FactorSystem G B),
        D.Generates → E.Generates → (Nonempty (D.Total ≃* E.Total) ↔ D.Related E)) ∧
      (∀ (A : Type v) [CommGroup A] (D : FactorSystem G A),
        Finite D.Total ↔ Finite G ∧ Finite A) := by
  sorry

end OMA.S_mo_308984
