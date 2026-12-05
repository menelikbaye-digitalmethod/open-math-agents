import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.ModelTheory.Semantics

/-!
# Elementary equivalence and cores of right-angled Artin groups

Source: https://arxiv.org/abs/2106.03782, Casals-Ruiz, Kazachkov and de la
Nuez González, Conjecture 1.1. Use the closed-star definition of weak and
redundant vertices (Definitions 7.18 and 7.23). The core is an inclusion-maximal
induced subgraph without redundant vertices. All vertex groups are infinite cyclic.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2106_03782

inductive GroupSymbol : ℕ → Type
  | one : GroupSymbol 0
  | inv : GroupSymbol 1
  | mul : GroupSymbol 2

def groupLanguage : FirstOrder.Language where
  Functions := GroupSymbol
  Relations := fun _ => Empty

local instance groupStructure (G : Type) [Group G] : groupLanguage.Structure G where
  funMap := fun {n} s =>
    match n, s with
    | _, .one => fun _ => 1
    | _, .inv => fun x => (x 0)⁻¹
    | _, .mul => fun x => x 0 * x 1
  RelMap := fun r _ => nomatch r

def relators {V : Type} (G : SimpleGraph V) : Set (FreeGroup V) :=
  {r | ∃ u v, G.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

abbrev RAAG {V : Type} (G : SimpleGraph V) := PresentedGroup (relators G)

def WitnessesLink {V : Type} (G : SimpleGraph V) (v : V) (W : Finset V) : Prop :=
  ∀ u : V, (∀ w ∈ W, u = w ∨ G.Adj w u) ↔ G.Adj v u

def Weak {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ W : Finset V, (∀ w ∈ W, ¬ G.Adj v w) ∧ WitnessesLink G v W

def Redundant {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  Weak G v ∧ ∃ W : Finset V, (∀ w ∈ W, w ≠ v) ∧ WitnessesLink G v W

def NoRedundant {V : Type} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ a : A, ¬ Redundant (G.induce A) a

def IsCore {V : Type} (G : SimpleGraph V) (A : Set V) : Prop :=
  NoRedundant G A ∧ ∀ B : Set V, A ⊆ B → NoRedundant G B → B ⊆ A

theorem main :
    ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
      FirstOrder.Language.ElementarilyEquivalent groupLanguage (RAAG G) (RAAG H) ↔
        ∃ (A : Set V) (B : Set W), IsCore G A ∧ IsCore H B ∧
          Nonempty ((G.induce A) ≃g (H.induce B)) := by
  sorry

end OMA.S_arxiv_2106_03782
