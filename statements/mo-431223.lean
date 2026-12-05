import Mathlib

namespace OMA.S_mo_431223

open scoped BigOperators

noncomputable def shapes (n : ℕ) : Finset (Multiset ℕ) :=
  Finset.univ.image (fun p : Nat.Partition n => p.parts.filter (2 ≤ ·))

def observed (n M : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  (s + Multiset.replicate (n - s.sum) 1).filter (· ≤ M)

def classSize (n : ℕ) (s : Multiset ℕ) : ℕ :=
  if s.sum ≤ n ∧ ∀ i ∈ s, 2 ≤ i then
    n.factorial / ((n - s.sum).factorial * s.prod *
      ∏ i ∈ s.toFinset, (s.count i).factorial)
  else 0

theorem main : ∀ (n M k : ℕ) (a : Multiset ℕ),
    let obs := fun σ : Equiv.Perm (Fin n) => σ.partition.parts.filter (· ≤ M)
    let given := Finset.univ.filter (fun σ => (obs σ).card = k)
    let types := (shapes n).filter (fun s => (observed n M s).card = k)
    given.Nonempty →
      (((given.filter (fun σ => obs σ = a)).card : ℚ) / given.card) =
      ((∑ s ∈ types.filter (fun s => observed n M s = a), classSize n s : ℕ) : ℚ) /
        (∑ s ∈ types, classSize n s : ℕ) := by
  sorry

end OMA.S_mo_431223
