import FormalConjectures.ErdosProblems.«44»

/-!
# Greedy construction of a Sidon set

The original proof is by @Rahul-007afk. This revision streamlines the covering
argument: a collision after inserting a new element gives a triple in the
maximal Sidon set whose image is that element.
-/

open Finset

theorem OMA.solution : type_of% @Erdos44.greedy_sidon_construction := by
  classical
  intro N _
  obtain ⟨A, hA, hmax⟩ := exists_max_image ((Icc 1 N).powerset.filter fun A : Finset ℕ => IsSidon (A : Set ℕ)) card ⟨∅, by simp [IsSidon]⟩
  rw [mem_filter, mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  have cover : Icc 1 N ⊆ (A ×ˢ A ×ˢ A).image
      (fun (a, b, c) => if a = b then (b + c) / 2 else b + c - a) := by
    intro x hx
    simp only [mem_image, Prod.exists, mem_product]
    by_cases hxA : x ∈ A
    · exact ⟨x, x, x, by simp [hxA], by simp; omega⟩
    have fail : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ) := by
      intro hs
      have := hmax _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hA.1), hs⟩)
      simp [card_insert_of_notMem hxA] at this
    rw [coe_insert, Set.insert_eq, Set.union_comm, Set.IsSidon.insert hA.2] at fail
    push Not at fail
    obtain ⟨-, a, ha, b, hb, h⟩ := fail
    by_cases e : x + x = a + b
    · exact ⟨a, a, b, by simp_all, by simp; omega⟩
    obtain ⟨c, hc, he⟩ := h e
    exact ⟨a, b, c, by simp_all, by split <;> grind⟩
  simpa [card_product, pow_three] using (card_le_card cover).trans card_image_le
