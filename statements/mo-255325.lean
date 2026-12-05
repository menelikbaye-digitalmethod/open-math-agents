import Mathlib

/-! # Pointed protomodularity and the cokernel-of-kernel comparison

Source: https://mathoverflow.net/questions/255325

The counterexample is the category of groups. We express its pointed
protomodularity by the split short five lemma over a fixed base (change of
base to zero reflects isomorphisms of points). For a group homomorphism the
coimage is the quotient by the kernel and the kernel of the cokernel is the
normal closure of the range.
-/
namespace OMA.S_mo_255325

def SplitShortFive : Prop :=
  ∀ {A E B : Type} [Group A] [Group E] [Group B]
    (p : A →* B) (q : E →* B) (s : B →* A) (t : B →* E) (u : A →* E),
    p.comp s = MonoidHom.id B → q.comp t = MonoidHom.id B →
    ∀ (qu : q.comp u = p), u.comp s = t →
    Function.Bijective (fun x : p.ker => (⟨u x, by
      change q (u x) = 1
      exact (DFunLike.congr_fun qu (x : A)).trans x.property⟩ : q.ker)) → Function.Bijective u

noncomputable def comparison {A B : Type} [Group A] [Group B] (f : A →* B) :
    (A ⧸ f.ker) →* Subgroup.normalClosure (f.range : Set B) :=
  (Subgroup.inclusion Subgroup.le_normalClosure).comp
    (QuotientGroup.quotientKerEquivRange f).toMonoidHom

theorem main : SplitShortFive ∧ ∃ (A B : Type) (_ : Group A) (_ : Group B)
    (f : A →* B), ¬ Function.Bijective (comparison f) := by sorry
end OMA.S_mo_255325
