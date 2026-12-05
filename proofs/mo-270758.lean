import OMAStatements.S_mo_270758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_270758.main := by
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  dsimp only
  have hne : (1 : ZMod n) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod n) = 0 := by linear_combination h
    have hv := congrArg ZMod.val h2
    rw [show (2 : ZMod n) = (↑(2 : ℕ) : ZMod n) by norm_num,
      ZMod.val_natCast_of_lt (by omega)] at hv
    norm_num at hv
  refine ⟨Finset.card_pair hne, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl <;> simp
  · apply top_unique
    intro x hx
    have h1 : (1 : ZMod n) ∈ AddSubgroup.closure (↑({1, -1} : Finset (ZMod n)) : Set (ZMod n)) :=
      AddSubgroup.subset_closure (by simp)
    have h := AddSubgroup.nsmul_mem _ h1 x.val
    simpa using h
  · intro B hB ⟨w, hw, hr, hp⟩
    have hc : ∀ i, i < n - 1 → w i = w 0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hi' : i < n - 1 := by omega
        have a := hw i hi'
        have b := hw (i+1) hi
        have r := hr i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at a b
        have he : w (i+1) = w i := by
          rcases a with a | a <;> rcases b with b | b
          · exact b.trans a.symm
          · exfalso; apply r; simpa [a] using b
          · exfalso; apply r; simpa [a] using b
          · exact b.trans a.symm
        exact he.trans (ih hi')
    have hs : ∀ j, j < n - 1 → (∑ i ∈ Finset.range (j+1), w i) = (j+1 : ℕ) • w 0 := by
      intro j hj
      calc
        _ = ∑ i ∈ Finset.range (j+1), w 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hc i (by have := Finset.mem_range.mp hi; omega)
        _ = _ := by simp
    let f : Fin (n-1) → ZMod n := fun j => (j.val+1) • w 0
    have hf : Function.Injective f := by
      intro a b hab
      have ha : a.val + 1 < n := by have := a.isLt; omega
      have hb : b.val + 1 < n := by have := b.isLt; omega
      have hw0 := hw 0 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw0
      have he : (↑(a.val+1) : ZMod n) = ↑(b.val+1) := by
        rcases hw0 with h | h
        · simpa [f, h] using hab
        · simpa [f, h] using hab
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      apply Fin.ext
      omega
    have hmem : ∀ j, f j ∈ B := by
      intro j
      change (j.val + 1) • w 0 ∈ B
      rw [← hs j.val j.isLt]
      exact hp j.val j.isLt
    let g : Fin (n-1) → {x // x ∈ B} := fun j => ⟨f j, hmem j⟩
    have hg : Function.Injective g := by
      intro a b h
      apply hf
      exact congrArg Subtype.val h
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
