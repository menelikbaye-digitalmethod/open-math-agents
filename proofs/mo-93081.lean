import OMAStatements.S_mo_93081
import Mathlib

theorem OMA.sp276_step (f : ℕ → ℕ) (A : Set ℕ) (hA : A.Infinite)
    (hfin : ∀ c, {x | x ∈ A ∧ f x = c}.Finite) (N m : ℕ) :
    ∃ x ∈ A, N < x ∧ m < f x := by
  have hS : {x | x ∈ A ∧ f x ≤ m}.Finite := by
    have : {x | x ∈ A ∧ f x ≤ m} ⊆ ⋃ c ∈ Finset.range (m + 1), {x | x ∈ A ∧ f x = c} := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨f x, by have := hx.2; omega, hx.1, rfl⟩
    exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) (fun c _ => hfin c)) this
  have hT : (A \ ({x | x ∈ A ∧ f x ≤ m} ∪ Set.Iic N)).Infinite :=
    hA.sdiff (hS.union (Set.finite_Iic N))
  obtain ⟨x, hx1, hx2⟩ := hT.nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic, not_or, not_and, not_le] at hx2
  exact ⟨x, hx1, hx2.2, hx2.1 hx1⟩

theorem OMA.solution : type_of% @OMA.S_mo_93081.main := by
  intro f A hA
  by_cases h : ∃ c, {x | x ∈ A ∧ f x = c}.Infinite
  · obtain ⟨c, hc⟩ := h
    exact ⟨{x | x ∈ A ∧ f x = c}, fun x hx => hx.1, hc, Or.inl ⟨c, fun x hx => hx.2⟩⟩
  · push Not at h
    have hfin : ∀ c, {x | x ∈ A ∧ f x = c}.Finite := h
    obtain ⟨x0, hx0⟩ := hA.nonempty
    choose nx hnxA hnx1 hnx2 using OMA.sp276_step f A hA hfin
    let g : ℕ → ℕ := fun k => Nat.rec x0 (fun _ y => nx y (f y)) k
    have g0 : g 0 = x0 := rfl
    have gs : ∀ k, g (k + 1) = nx (g k) (f (g k)) := fun k => rfl
    have gA : ∀ k, g k ∈ A := by
      intro k
      cases k with
      | zero => exact hx0
      | succ k => rw [gs]; exact hnxA _ _
    have gm : StrictMono g := strictMono_nat_of_lt_succ (fun k => by rw [gs]; exact hnx1 _ _)
    have fgm : StrictMono (f ∘ g) :=
      strictMono_nat_of_lt_succ (fun k => by simp only [Function.comp, gs]; exact hnx2 _ _)
    refine ⟨Set.range g, ?_, Set.infinite_range_of_injective gm.injective, Or.inr ?_⟩
    · rintro _ ⟨k, rfl⟩; exact gA k
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact fgm (gm.lt_iff_lt.mp hij)
