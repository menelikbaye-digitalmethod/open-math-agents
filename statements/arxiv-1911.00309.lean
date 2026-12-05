import Mathlib

/-!
# Defining the largest convex p-divisible subgroup

Sylvy Anscombe and Franziska Jahnke, *Characterizing NIP henselian fields*, Lemma 6.4.
https://arxiv.org/abs/1911.00309

For a fixed prime p, a parameter-free formula defines the largest convex p-divisible subgroup.
It tests whether every element between zero and the absolute value of its input is a p-fold multiple.
-/

namespace OMA.S_arxiv_1911_00309
open FirstOrder Language

inductive GroupFunction : ℕ → Type
  | zero : GroupFunction 0
  | neg : GroupFunction 1
  | add : GroupFunction 2
inductive GroupRelation : ℕ → Type
  | le : GroupRelation 2
def orderedGroupLanguage : Language := ⟨GroupFunction, GroupRelation⟩

instance orderedGroupStructure (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] :
    orderedGroupLanguage.Structure Γ where
  funMap := fun
    | .zero, _ => 0
    | .neg, a => -a 0
    | .add, a => a 0 + a 1
  RelMap := fun | .le, a => a 0 ≤ a 1

def multipleTerm {α : Type*} (t : orderedGroupLanguage.Term α) :
    ℕ → orderedGroupLanguage.Term α
  | 0 => .func GroupFunction.zero Fin.elim0
  | n + 1 => .func GroupFunction.add ![t, multipleTerm t n]

def intervalFormula (p : ℕ) : orderedGroupLanguage.Formula Unit :=
  let x : orderedGroupLanguage.Term (Unit ⊕ Fin 1) := .var (.inl ())
  let y : orderedGroupLanguage.Term (Unit ⊕ Fin 1) := .var (.inr 0)
  let leTerm := Relations.boundedFormula₂ (L := orderedGroupLanguage) GroupRelation.le
  .all (((leTerm (.func GroupFunction.zero Fin.elim0) y) ⊓
    (leTerm y x ⊔ leTerm y (.func GroupFunction.neg ![x]))).imp
    (.ex (.equal (multipleTerm (.var (.inr 1)) p) (.var (.inr 0)))))

def convexDivisible {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] (p : ℕ)
    (H : AddSubgroup Γ) : Prop :=
  Set.OrdConnected (H : Set Γ) ∧ ∀ x ∈ H, ∃ z ∈ H, p • z = x

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ], ∃ H : AddSubgroup Γ, convexDivisible p H ∧
      (∀ K : AddSubgroup Γ, convexDivisible p K → K ≤ H) ∧
      ∀ x : Γ, (intervalFormula p).Realize (fun _ => x) ↔ x ∈ H := by
  sorry
end OMA.S_arxiv_1911_00309
