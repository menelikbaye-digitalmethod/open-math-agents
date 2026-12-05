import Mathlib

/-!
# A colimit for domination of continuous functions at infinity

Source: https://mathoverflow.net/questions/215798 (Dmitry V, CC BY-SA).
Credit: @Cameron-Lyons

The question asks for a description, for example as a colimit, of the order
obtained by identifying mutually dominating functions. Eric Wofsey pointed
out in the comments that positive continuous functions can oscillate between
incomparable growth rates. We therefore use the category of partial orders.

At a nonzero denominator we use the ordinary signed ratio. For the source's
absolute boundedness test at zeros we set a common-zero ratio to zero and a
nonzero-over-zero ratio to infinity. Functions on arbitrary open rays are
represented by globally continuous functions agreeing on a smaller ray.

The diagram consists of the orders for uniform domination on [n,∞). Its arrows
forget the initial interval. The comparison at infinity, failure of totality,
and universal property below specify a concrete answer to the question.
-/

namespace OMA.S_mo_215798
open Filter Asymptotics
open scoped Filter
universe u
abbrev FunctionRep := C(ℝ, ℝ)

noncomputable def ratio (a b : ℝ) : EReal := if b = 0 ∧ a ≠ 0 then ⊤ else ↑(a / b)

def finiteLimits (f g : FunctionRep) : Prop :=
  ⊥ < liminf (fun x => ratio (f x) (g x)) atTop ∧
    limsup (fun x => ratio (f x) (g x)) atTop < ⊤

def tailFilter : Option ℕ → Filter ℝ
  | some n => 𝓟 (Set.Ici (n : ℝ))
  | none => atTop

structure Representative (i : Option ℕ) where
  val : FunctionRep

instance (i : Option ℕ) : Preorder (Representative i) where
  le f g := (f.val : ℝ → ℝ) =O[tailFilter i] (g.val : ℝ → ℝ)
  le_refl f := Asymptotics.isBigO_refl _ _
  le_trans _ _ _ h h' := h.trans h'

abbrev Stage (i : Option ℕ) := Antisymmetrization (Representative i) (· ≤ ·)

def ofFunction (i : Option ℕ) (f : FunctionRep) : Stage i := toAntisymmetrization _ ⟨f⟩

def restrictTail {i j : Option ℕ} (h : tailFilter j ≤ tailFilter i) : Stage i →o Stage j :=
  (show Representative i →o Representative j from
    ⟨fun f => ⟨f.val⟩, fun _ _ hfg => hfg.mono h⟩).antisymmetrization

def transition (n m : ℕ) (h : n ≤ m) : Stage (some n) →o Stage (some m) :=
  restrictTail (Filter.principal_mono.mpr (Set.Ici_subset_Ici.mpr (by exact_mod_cast h)))

def inclusion (n : ℕ) : Stage (some n) →o Stage none :=
  restrictTail (Filter.le_principal_iff.mpr (Ici_mem_atTop (n : ℝ)))

theorem main :
    (∀ (f : ℝ → ℝ) (s : ℝ), ContinuousOn f (Set.Ioi s) →
      ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x) ∧
    (∀ f g : FunctionRep, ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g) ∧
    (∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f) ∧
    (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)),
      inclusion m (transition n m h x) = inclusion n x) ∧
    (∀ (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P),
      (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) →
      ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x) := by
  sorry

end OMA.S_mo_215798
