import Mathlib

/-!
# Saturated ideals and weak Mahloness

Source: https://mathoverflow.net/questions/355701
Credit: @romechenko

We state the implication asked in the body of the post. As in the
large-cardinal ideal literature, the ideal is proper and contains every
singleton. Completeness then makes every set of cardinality less than κ
belong to the ideal.
-/

universe u

namespace OMA.S_mo_355701

open Cardinal Order Set
open scoped Cardinal

abbrev Below (κ : Cardinal.{u}) := Iio κ.ord

def WeaklyInaccessible (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧ IsSuccLimit κ

def WeaklyMahlo (κ : Cardinal.{u}) : Prop :=
  IsStationary {a : Below κ | ∃ c : Cardinal.{u}, a.val = c.ord ∧ c.IsRegular}

def IsComplete (κ : Cardinal.{u}) (I : Order.Ideal (Set (Below κ))) : Prop :=
  ∀ (ι : Type u), #ι < κ → ∀ (S : ι → Set (Below κ)),
    (∀ i, S i ∈ I) → (⋃ i, S i) ∈ I

/-- There is no family of κ⁺ positive sets with pairwise intersections in the ideal. -/
def IsSuccessorSaturated (κ : Cardinal.{u}) (I : Order.Ideal (Set (Below κ))) : Prop :=
  ¬ ∃ S : (Order.succ κ).out → Set (Below κ),
    (∀ i, S i ∉ I) ∧ Pairwise (fun i j => S i ∩ S j ∈ I)

theorem main :
    ∀ κ : Cardinal.{u}, WeaklyInaccessible κ →
      (∃ I : Order.Ideal (Set (Below κ)),
        Set.univ ∉ I ∧ (∀ a : Below κ, ({a} : Set (Below κ)) ∈ I) ∧
          IsComplete κ I ∧ IsSuccessorSaturated κ I) →
      WeaklyMahlo κ := by
  sorry

end OMA.S_mo_355701
