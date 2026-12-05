import Mathlib
/-! # Manifolds and CW-complexes
https://mathoverflow.net/questions/244442
-/
namespace OMA.S_mo_244442
open Topology Manifold
open scoped ContDiff
/-- A countable discrete space is the zero-dimensional CW presentation (one vertex per point). -/
def CWType (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K), Nonempty (ContinuousMap.HomotopyEquiv X K) ∧
    ((Countable K ∧ DiscreteTopology K) ∨
      ∃ c : CWComplex (Set.univ : Set K), CWComplex.FiniteDimensional (Set.univ : Set K) ∧
        ∀ n, Countable (c.cell n))
structure Sq {A X B Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace Y] (r : C(A,X)) (s : C(B,Y)) where
  dom : C(A,B)
  cod : C(X,Y)
  comm : ∀ a, cod (r a) = s (dom a)
def Retr {A X B Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace Y] {r : C(A,X)} {s : C(B,Y)} (u : Sq r s) (v : Sq s r) : Prop :=
  ∃ (G : (v.dom.comp u.dom).Homotopy (ContinuousMap.id A))
    (F : (v.cod.comp u.cod).Homotopy (ContinuousMap.id X)), ∀ t a, F (t,r a) = r (G (t,a))
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem main : ∀ (A X : Type) [TopologicalSpace A] [TopologicalSpace X], CWType A → CWType X →
  ∀ r : C(A,X), ∃ (m n : ℕ) (B Y : Type) (_ : TopologicalSpace B) (_ : TopologicalSpace Y)
    (_ : T2Space B) (_ : T2Space Y) (_ : SecondCountableTopology B) (_ : SecondCountableTopology Y)
    (_ : ChartedSpace (E m) B) (_ : ChartedSpace (E n) Y)
    (_ : IsManifold 𝓘(ℝ, E m) ∞ B) (_ : IsManifold 𝓘(ℝ, E n) ∞ Y) (s : C(B,Y)),
    ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ s ∧ ∃ (u : Sq r s) (v : Sq s r), Retr u v ∧ Retr v u := by sorry
end OMA.S_mo_244442
