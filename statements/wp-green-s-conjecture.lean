import Mathlib

namespace OMA.S_wp_green_s_conjecture

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry BigOperators

noncomputable section

abbrev FieldSpec (K : Type) [Field K] : Scheme := Spec (CommRingCat.of K)

abbrev projectiveGrading (K : Type) [Field K] (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K

local instance (K : Type) [Field K] (N : ℕ) :
    GradedAlgebra (projectiveGrading K N) :=
  MvPolynomial.gradedAlgebra

def projectiveBase (K : Type) [Field K] (N : ℕ) :
    Proj (projectiveGrading K N) ⟶ FieldSpec K :=
  Proj.toSpecZero (projectiveGrading K N) ≫ Spec.map (CommRingCat.ofHom
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) })

def IsProjectiveOver {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ Proj (projectiveGrading K N)),
    IsClosedImmersion i ∧ i ≫ projectiveBase K N = f

/-- The ground field embeds in each local ring through the structure morphism. -/
def stalkConstants {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) (x : X) :
    K →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x (by trivial)).hom

section Curve

variable {K : Type} [Field K] {C : Scheme} [IsIntegral C] [IsLocallyNoetherian C]
variable (f : C ⟶ FieldSpec K)

abbrev curveAlgebra : Algebra K C.functionField :=
  (stalkConstants f (genericPoint C)).toAlgebra

/-- A divisor on the curve is a finite integer sum of closed points. -/
def IsDivisor (D : C →₀ ℤ) : Prop :=
  ∀ x : C, D x ≠ 0 → coheight x = 1

def degree (D : C →₀ ℤ) : ℤ :=
  D.sum (fun _ i => i)

/-- Orders of a nonzero rational differential with respect to regular local generators. -/
def IsCanonical (D : C →₀ ℤ) : Prop :=
  letI := curveAlgebra f
  ∃ ω : Ω[C.functionField⁄K], ω ≠ 0 ∧ IsDivisor D ∧
    ∀ x : C, coheight x = 1 →
      ∃ (a : C.presheaf.stalk x) (u : C.functionField),
        u ≠ 0 ∧
        (letI : Algebra K (C.presheaf.stalk x) := (stalkConstants f x).toAlgebra
         ∃ b : Module.Basis (Fin 1) (C.presheaf.stalk x) Ω[C.presheaf.stalk x⁄K],
           b 0 = KaehlerDifferential.D K (C.presheaf.stalk x) a) ∧
        ω = u • KaehlerDifferential.D K C.functionField
          (algebraMap (C.presheaf.stalk x) C.functionField a) ∧
        D x = Scheme.ord u x

/-- Rational sections of the divisor line bundle, including the zero section. -/
abbrev Sections (D : C →₀ ℤ) :=
  letI := curveAlgebra f
  Submodule.span K {s : C.functionField |
    s = 0 ∨ ∀ x : C, coheight x = 1 → 0 ≤ Scheme.ord s x + D x}

def sectionRank (D : C →₀ ℤ) : ℕ :=
  letI := curveAlgebra f
  Module.finrank K (Sections f D)

def IsNonhyperelliptic : Prop :=
  ¬ ∃ D : C →₀ ℤ, IsDivisor D ∧ degree D = 2 ∧ 2 ≤ sectionRank f D

def CliffordValue (D : C →₀ ℤ) : ℤ :=
  degree D - 2 * (sectionRank f D : ℤ) + 2

/-- In genus three the nonhyperelliptic value is one, since no special divisor contributes. -/
def IsCliffordIndex (canonical : C →₀ ℤ) (c : ℤ) : Prop :=
  (sectionRank f canonical = 3 ∧ c = 1) ∨
  (4 ≤ sectionRank f canonical ∧
    IsLeast {v : ℤ | ∃ D : C →₀ ℤ,
      IsDivisor D ∧ 2 ≤ sectionRank f D ∧
      2 ≤ sectionRank f (canonical - D) ∧ v = CliffordValue f D} c)

open scoped TensorProduct

abbrev KoszulSpace (D : C →₀ ℤ) (p q : ℕ) :=
  letI := curveAlgebra f
  (⋀[K]^p (Sections f D)) ⊗[K] (Sections f ((q : ℤ) • D))

/-- The graph of the Koszul differential spanned by its values on decomposable tensors. -/
def koszulGraph (D : C →₀ ℤ) (p q : ℕ) :
    Submodule K (KoszulSpace f D (p + 1) q × KoszulSpace f D p (q + 1)) :=
  letI := curveAlgebra f
  Submodule.span K { z |
    ∃ (v : Fin (p + 1) → Sections f D)
      (s : Sections f ((q : ℤ) • D))
      (w : Fin (p + 1) → Sections f (((q + 1 : ℕ) : ℤ) • D)),
      (∀ i, (w i).val = (v i).val * s.val) ∧
      z = (exteriorPower.ιMulti K (p + 1) v ⊗ₜ[K] s,
        ∑ i : Fin (p + 1), (-1 : K) ^ i.val •
          (exteriorPower.ιMulti K p (fun j => v (i.succAbove j)) ⊗ₜ[K] w i)) }

/-- Exactness in the middle of the strand computing Koszul cohomology. -/
def KoszulExact (D : C →₀ ℤ) (p q : ℕ) : Prop :=
  match p with
  | 0 => ∀ z : KoszulSpace f D 0 (q + 1),
      ∃ y : KoszulSpace f D 1 q, (y, z) ∈ koszulGraph f D 0 q
  | p + 1 => ∀ z : KoszulSpace f D (p + 1) (q + 1),
      (z, 0) ∈ koszulGraph f D p (q + 1) ↔
        ∃ y : KoszulSpace f D (p + 2) q, (y, z) ∈ koszulGraph f D (p + 1) q

end Curve

/-- Green's canonical syzygy conjecture for smooth nonhyperelliptic curves. -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K),
      Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
      IsNonhyperelliptic f →
      ∀ canonical : C →₀ ℤ, IsCanonical f canonical → 3 ≤ sectionRank f canonical →
      ∀ c : ℤ, IsCliffordIndex f canonical c →
      ∀ p : ℕ, (∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q) ↔ (p : ℤ) < c := by
  sorry

end

end OMA.S_wp_green_s_conjecture
