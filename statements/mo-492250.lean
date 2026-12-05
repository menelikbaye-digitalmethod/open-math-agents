import Mathlib

/-! # Relation between local-to-global principle in stratification and topology of the Balmer spectrum
Source: https://mathoverflow.net/questions/492250

The tensor-triangular data are expressed at the level of isomorphism classes
using the localization triangle and union identities for Rickard idempotents.
Visibility uses the Thomason *difference* defining the Balmer–Favi point idempotent. -/
namespace OMA.S_mo_492250

def Thomason {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ c : Set X, IsClosed c ∧ IsCompact cᶜ ∧ x ∈ c ∧ c ⊆ s

def WeaklyNoetherian (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ s t : Set X, Thomason s ∧ Thomason t ∧ s \ t = {x}

/-- Every nonempty closed subspace of the Hochster dual has a relatively open
neighborhood of a point contained in its dual closure. -/
def WeaklyScatteredDual (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, Thomason s → s ≠ Set.univ →
    ∃ t : Set X, Thomason t ∧ ∃ x : X, x ∈ t \ s ∧
      ∀ y ∈ t \ s, ∀ u : Set X, Thomason u → y ∈ u → x ∈ u

/-- The ideal-theoretic operations of the Rickard localization triangles. -/
structure Rickard (X A : Type*) [TopologicalSpace X] where
  zero : A
  tensor : A → A → A
  e : Set X → A
  f : Set X → A
  IsLocalizingTensorIdeal : Set A → Prop
  zero_mem : ∀ I, IsLocalizingTensorIdeal I → zero ∈ I
  tensor_mem : ∀ I, IsLocalizingTensorIdeal I → ∀ a b, b ∈ I → tensor a b ∈ I
  triangle : ∀ I, IsLocalizingTensorIdeal I → ∀ s, Thomason s → ∀ a,
    tensor (e s) a ∈ I → tensor (f s) a ∈ I → a ∈ I
  union : ∀ I, IsLocalizingTensorIdeal I → ∀ S : Set (Set X),
    (∀ s ∈ S, Thomason s) → ∀ a, (∀ s ∈ S, tensor (e s) a ∈ I) →
    tensor (e (⋃₀ S)) a ∈ I
  whole : ∀ a, tensor (e Set.univ) a = a
  meet : ∀ s t, Thomason s → Thomason t → ∀ a,
    tensor (e s) (tensor (e t) a) = tensor (e (s ∩ t)) a
  difference : ∀ s t u v, Thomason s → Thomason t → Thomason u → Thomason v →
    s \ t = u \ v → ∀ a, tensor (f t) (tensor (e s) a) = tensor (f v) (tensor (e u) a)

def generated {X A : Type*} [TopologicalSpace X] (R : Rickard X A) (B : Set A) : Set A :=
  {a | ∀ I, R.IsLocalizingTensorIdeal I → B ⊆ I → a ∈ I}

def pointPieces {X A : Type*} [TopologicalSpace X] (R : Rickard X A) (a : A) : Set A :=
  {b | b ≠ R.zero ∧ ∃ (x : X) (u v : Set X),
    Thomason u ∧ Thomason v ∧ u \ v = {x} ∧ b = R.tensor (R.f v) (R.tensor (R.e u) a)}

/-- Weak scatteredness of the Hochster dual gives the Balmer–Favi local-to-global
principle on a weakly noetherian spectrum, for every object. -/
theorem main : ∀ (X A : Type*) [TopologicalSpace X] (R : Rickard X A),
    WeaklyNoetherian X → WeaklyScatteredDual X →
    ∀ a : A, generated R {a} = generated R (pointPieces R a) := by sorry

end OMA.S_mo_492250
