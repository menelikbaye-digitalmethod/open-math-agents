import Mathlib

namespace OMA.S_mo_163276

universe u v

structure Presheaf (X : Type u) where
  obj : Set X → Type v
  res {U V : Set X} : V ⊆ U → obj U → obj V
  res_id {U} (s : obj U) : res (fun _ h => h) s = s
  res_comp {U V W} (i : V ⊆ U) (j : W ⊆ V) (s : obj U) :
    res j (res i s) = res (j.trans i) s

def Matching {X : Type u} (Q : Presheaf X) (C : Set (Set X))
    (s : (V : C) → Q.obj V.val) : Prop :=
  ∀ V W : C, Q.res (Set.inter_subset_left (s := V.val) (t := W.val)) (s V) =
    Q.res Set.inter_subset_right (s W)

def Glues {X : Type u} (Q : Presheaf X) (C : Set (Set X))
    (s : (V : C) → Q.obj V.val) (a : Q.obj (⋃₀ C)) : Prop :=
  ∀ V : C, Q.res (Set.subset_sUnion_of_mem V.property) a = s V

def SheafOn {X : Type u} (Q : Presheaf X) (t : TopologicalSpace X) : Prop :=
  ∀ (C : Set (Set X)), (∀ V ∈ C, t.IsOpen V) →
    ∀ s, Matching Q C s → ∃! a, Glues Q C s a

def SeparatedOn {X : Type u} (Q : Presheaf X) (t : TopologicalSpace X) : Prop :=
  ∀ (C : Set (Set X)), (∀ V ∈ C, t.IsOpen V) →
    ∀ s, Matching Q C s → ∀ a b, Glues Q C s a → Glues Q C s b → a = b

theorem main :
    (∀ (X : Type u) (Q : Presheaf.{u,v} X) (t r : TopologicalSpace X),
      (SheafOn Q t → SheafOn Q r → SheafOn Q (t ⊔ r)) ∧
      (SeparatedOn Q t → SeparatedOn Q r → SeparatedOn Q (t ⊔ r))) ∧
    ¬ (∀ (X : Type) (Q : Presheaf.{0,0} X) (t r : TopologicalSpace X),
      SheafOn Q t → SheafOn Q r → SheafOn Q (t ⊓ r)) ∧
    ¬ (∀ (X : Type) (Q : Presheaf.{0,0} X) (t r : TopologicalSpace X),
      SeparatedOn Q t → SeparatedOn Q r → SeparatedOn Q (t ⊓ r)) := by
  sorry

end OMA.S_mo_163276
