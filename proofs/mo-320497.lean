import OMAStatements.S_mo_320497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  have hz1 : ∀ a b : ZMod 2, (if a ≠ b then a + 1 else a) = b := by decide
  have hz2 : ∀ a : ZMod 2, ∀ p : Prop, [Decidable p] → (a ≠ (if p then a + 1 else a) ↔ p) := by
    intro a p _
    by_cases hp : p <;> simp [hp]
  have h1 : (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist x y ≤ k).card =
      (Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ k).card := by
    refine Finset.card_bij' (fun y _ => Finset.univ.filter fun i => x i ≠ y i)
      (fun s _ => fun i => if i ∈ s then x i + 1 else x i) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      convert hs using 2
      unfold hammingDist
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hz2 (x i) (i ∈ s)
    · intro y _
      funext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hz1 (x i) (y i)
    · intro s _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hz2 (x i) (i ∈ s)
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have : ((Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ k).filter
        fun s => s.card = i) = Finset.powersetCard i Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.coe_range, Set.mem_Iio] at hs ⊢
    omega
