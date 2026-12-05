import OMAStatements.S_mo_490051

/-!
A member B with an element k such that all members avoiding k are
disjoint from B gives a size-increasing injection A ↦ A ∪ B.
This includes every family closed under intersections, by choosing
a smallest nonempty B. The second branch retains the general obstruction.
-/

namespace OMA.R_mo_490051_R1

def H1 : Prop :=
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0 < n →
      (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B) →
      ∃ k : Fin n,
        (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
          ∑ A ∈ F.filter (fun A => k ∈ A), A.card

def H2 : Prop :=
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0 < n →
      (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      ¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B) →
      ∃ k : Fin n,
        (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
          ∑ A ∈ F.filter (fun A => k ∈ A), A.card

theorem main : H1 → H2 → type_of% @OMA.S_mo_490051.main := by
  intro yes no n F npos hcover hunion
  by_cases h : (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)
  · exact yes n F npos hcover hunion h
  · exact no n F npos hcover hunion h

end OMA.R_mo_490051_R1
