import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.Basic

namespace OMA.S_mo_326267

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- The scalar is placed first in the bilinear map for a right action. -/
def Intertwines {R E F : Type u}
    [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : R →L[𝕜] E →L[𝕜] E) (f : R →L[𝕜] F →L[𝕜] F)
    (T : E →L[𝕜] F) : Prop :=
  ∀ a x, T (e a x) = f a (T x)

/-- Associativity for a right action, in particular for right multiplication on an algebra. -/
def RightActionLaw {R E : Type u} [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : R →L[𝕜] R →L[𝕜] R) (e : R →L[𝕜] E →L[𝕜] E) : Prop :=
  ∀ a b x, e b (e a x) = e (r b a) x

/-- Bounded maps that factor through the right regular module, using module maps. -/
def rankOne {R E : Type u} [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : R →L[𝕜] R →L[𝕜] R) (e : R →L[𝕜] E →L[𝕜] E) : Set (E →L[𝕜] E) :=
  {T | ∃ (p : E →L[𝕜] R) (q : R →L[𝕜] E),
    Intertwines e r p ∧ Intertwines r e q ∧ T = q.comp p}

/-- Compactness in the question is the operator-norm closure of the finite-rank module maps. -/
def compactOperators {R E : Type u} [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : R →L[𝕜] R →L[𝕜] R) (e : R →L[𝕜] E →L[𝕜] E) :
    Submodule 𝕜 (E →L[𝕜] E) :=
  (Submodule.span 𝕜 (rankOne r e)).topologicalClosure

/-- The universal property of the completed balanced projective tensor product. -/
def IsBalancedProjectiveTensor {A E F P : Type u}
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (e : A →L[𝕜] E →L[𝕜] E) (l : A →L[𝕜] F →L[𝕜] F)
    (τ : E →L[𝕜] F →L[𝕜] P) : Prop :=
  ‖τ‖ ≤ 1 ∧ (∀ a x y, τ (e a x) y = τ x (l a y)) ∧
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    (b : E →L[𝕜] F →L[𝕜] W),
    (∀ a x y, b (e a x) y = b x (l a y)) →
    ∃ g : P →L[𝕜] W, (∀ x y, g (τ x y) = b x y) ∧ ‖g‖ ≤ ‖b‖ ∧
      ∀ g' : P →L[𝕜] W, (∀ x y, g' (τ x y) = b x y) → g' = g

/-- Compact module maps induce a compact operator on the completed balanced projective tensor
product. The second map is linear for both algebra actions. -/
theorem main :
    ∀ (k : Type) [NontriviallyNormedField k] (A B E F P : Type)
      [NormedAddCommGroup A] [NormedSpace k A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace k B] [CompleteSpace B]
      [NormedAddCommGroup E] [NormedSpace k E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace k F] [CompleteSpace F]
      [NormedAddCommGroup P] [NormedSpace k P] [CompleteSpace P]
      (rA : A →L[k] A →L[k] A) (rB : B →L[k] B →L[k] B)
      (e : A →L[k] E →L[k] E) (l : A →L[k] F →L[k] F)
      (f : B →L[k] F →L[k] F) (p : B →L[k] P →L[k] P)
      (τ : E →L[k] F →L[k] P),
      ‖rA‖ ≤ 1 → ‖rB‖ ≤ 1 →
      RightActionLaw rA rA → RightActionLaw rB rB →
      RightActionLaw rA e → RightActionLaw rB f → RightActionLaw rB p →
      IsBalancedProjectiveTensor e l τ →
      (∀ a a' y, l (rA a a') y = l a' (l a y)) →
      (∀ a b y, l a (f b y) = f b (l a y)) →
      (∀ b x y, p b (τ x y) = τ x (f b y)) →
      ∀ (T : E →L[k] E) (S : F →L[k] F),
        T ∈ compactOperators rA e → S ∈ compactOperators rB f →
        Intertwines l l S →
        ∃ U : P →L[k] P, U ∈ compactOperators rB p ∧
          ∀ x y, U (τ x y) = τ (T x) (S y) := by sorry

end OMA.S_mo_326267
