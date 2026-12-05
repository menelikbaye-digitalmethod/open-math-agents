import Mathlib

/-!
# A225973: Number of union-closed partitions of weight n.

Source: https://oeis.org/A225973

A partition is represented by its multiset of (positive) parts. Give an
exact finite enumeration for every weight, starting from realizations by
union-closed families on unrestricted finite ground sets. `image` removes
duplicate size profiles, since it is the partitions, not their witnesses,
that are counted.
-/
namespace OMA.S_oeis_a225973

def Closed {k : ℕ} (F : Finset (Finset (Fin k))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

instance {k : ℕ} (F : Finset (Finset (Fin k))) : Decidable (Closed F) :=
  inferInstanceAs (Decidable (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F))

def profile {k : ℕ} (F : Finset (Finset (Fin k))) := F.val.map Finset.card

def Realized (n : ℕ) (p : Multiset ℕ) : Prop :=
  p.sum = n ∧ ∃ k : ℕ, ∃ F : Finset (Finset (Fin k)), ∅ ∉ F ∧ Closed F ∧ profile F = p

def enumerate (n : ℕ) : Finset (Multiset ℕ) :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    (fun F => ∅ ∉ F ∧ Closed F ∧ (profile F).sum = n)).image profile

theorem main : ∀ n : ℕ, {p | Realized n p} = ↑(enumerate n) ∧
    Set.ncard {p | Realized n p} = (enumerate n).card := by sorry

end OMA.S_oeis_a225973
