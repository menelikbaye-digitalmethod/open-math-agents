import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.ModelTheory.Semantics

/-!
# Coxeter groups and elementary equivalence with torsion generation

Source: https://arxiv.org/abs/2407.01164, André and Paolini, Conjecture 1.3.
We retain the paper's global convention that all groups are finitely generated.
Elementary equivalence is in the ordinary first-order language of groups.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2407_01164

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

def FinitelyTorsionGenerated (G : Type) [Group G] : Prop :=
  ∃ s : Finset G, Subgroup.closure (s : Set G) = ⊤ ∧
    ∀ g ∈ s, IsOfFinOrder g

theorem main :
    ∀ (W G : Type) [Group W] [Group G], Group.FG W → IsCoxeterGroup W →
      FinitelyTorsionGenerated G →
      FirstOrder.Language.ElementarilyEquivalent groupLanguage W G →
      IsCoxeterGroup G := by
  sorry

end OMA.S_arxiv_2407_01164
