import Mathlib

/-! # Do the transitive models of ZFC form a canonical Kripke model for the Gödel-Löb axioms?
https://mathoverflow.net/questions/443065 -/
namespace OMA.S_mo_443065
universe u
/-- The pure language of set theory. -/
def SetLang : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun n => PLift (n = 2)
def membershipStructure (s : ZFSet.{u}) : SetLang.Structure {x : ZFSet.{u} // x ∈ s} where
  funMap f := Empty.elim f
  RelMap r v := by
    obtain ⟨h⟩ := r
    subst_vars
    exact (v 0).val ∈ (v 1).val
def SetModel (T : SetLang.Theory) (s : ZFSet.{u}) : Prop :=
  @FirstOrder.Language.Theory.Model SetLang _ (membershipStructure s) T
/-- Nonempty transitive set models of the given theory. -/
def World (T : SetLang.Theory) :=
  {s : ZFSet.{u} // (∀ ⦃x y : ZFSet.{u}⦄, x ∈ y → y ∈ s → x ∈ s) ∧
    Nonempty {x // x ∈ s} ∧ SetModel T s}
def Access {T : SetLang.Theory} (s t : World.{u} T) : Prop := t.val ∈ s.val
inductive Modal
  | atom : ℕ → Modal
  | bot : Modal
  | imp : Modal → Modal → Modal
  | box : Modal → Modal
open Modal
/-- Hilbert presentation of GL. -/
inductive Derivable : Modal → Prop
  | impK (a b) : Derivable (imp a (imp b a))
  | impS (a b c) : Derivable (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  | classical (a b) : Derivable (imp (imp (imp a bot) (imp b bot)) (imp b a))
  | normal (a b) : Derivable (imp (box (imp a b)) (imp (box a) (box b)))
  | loeb (a) : Derivable (imp (box (imp (box a) a)) (box a))
  | mp {a b} : Derivable (imp a b) → Derivable a → Derivable b
  | nec {a} : Derivable a → Derivable (box a)
def Holds {T : SetLang.Theory} (ν : ℕ → SetLang.Sentence) : Modal → World.{u} T → Prop
  | atom p, s => @FirstOrder.Language.Sentence.Realize SetLang _ (membershipStructure s.val) (ν p)
  | bot, _ => False
  | imp a b, s => Holds ν a s → Holds ν b s
  | box a, s => ∀ t, Access s t → Holds ν a t
/-- Uniform in the first-order theory (hence applies to ZFC). All GL theorems
are valid. Local box-false means absence of member models, not external
semantic inconsistency: if the class is inhabited it has a box-false world
while the theory still has a nonempty model. -/
theorem main : ∀ (T : SetLang.Theory) (ν : ℕ → SetLang.Sentence),
    (∀ a, Derivable a → ∀ s : World.{u} T, Holds ν a s) ∧
    (∀ s : World.{u} T, Holds ν (box bot) s ↔
      ¬ ∃ t : World.{u} T, t.val ∈ s.val) ∧
    (Nonempty (World.{u} T) → ∃ s : World.{u} T, Holds ν (box bot) s ∧
      ∃ (M : Type (u + 1)) (str : SetLang.Structure M),
        Nonempty M ∧ @FirstOrder.Language.Theory.Model SetLang M str T) := by sorry
end OMA.S_mo_443065
