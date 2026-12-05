import OMAStatements.S_mo_235551
import Mathlib

open OMA.S_mo_235551

theorem OMA.solution : type_of% @OMA.S_mo_235551.main := by
  intro R A _ _ _ _
  have hanti : Antitone (nc A) := by
    apply antitone_nat_of_succ_le
    intro n
    apply TwoSidedIdeal.span_le.mpr
    intro a ha
    obtain ⟨l, hl, hs, rfl⟩ := ha
    induction l generalizing n with
    | nil => simp at hs
    | cons p l ih =>
      obtain ⟨k,b⟩ := p
      have hb := hl (k,b) (by simp)
      have hl' : ∀ p ∈ l, ∃ x, bracketWord p.1 x = p.2 := fun p hp => hl p (by simp [hp])
      change k + (l.map Prod.fst).sum = n+1 at hs
      cases k with
      | zero =>
        have he : (l.map Prod.fst).sum = n+1 := by omega
        exact (nc A n).mul_mem_left _ _ (ih n hl' he)
      | succ k =>
        obtain ⟨x, hx⟩ := hb
        change bracketWord (k+1) x = b at hx
        let c := bracketWord k (fun i => x i.succ)
        have hmem (v : A) : weightedWord ((k,c) :: (0,v) :: l) ∈ nc A n := by
          apply TwoSidedIdeal.subset_span
          refine ⟨_, ?_, ?_, rfl⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact ⟨_, rfl⟩
            · exact ⟨fun _ => v, rfl⟩
            · exact hl' p hp
          · simp only [List.map_cons, List.sum_cons, zero_add]
            omega
        have hc : c * weightedWord l ∈ nc A n := by
          simpa [weightedWord] using hmem 1
        rw [← hx]
        change (x 0 * c - c * x 0) * weightedWord l ∈ nc A n
        rw [sub_mul, mul_assoc, mul_assoc]
        exact (nc A n).sub_mem ((nc A n).mul_mem_left _ _ hc) (hmem (x 0))
  let t (i j : ℕ) (h : i ≤ j) := RingCon.map (nc A j).ringCon (nc A i).ringCon
    (TwoSidedIdeal.ringCon_le_iff.mp (hanti h))
  refine ⟨t, fun i j h => rfl, ?_⟩
  let C : Subalgebra R (∀ d : ℕ, Q A d) := {
    carrier := {x | ∀ i j h, t i j h (x j) = x i}
    mul_mem' := fun hx hy i j h => by simp [hx i j h, hy i j h]
    add_mem' := fun hx hy i j h => by simp [hx i j h, hy i j h]
    algebraMap_mem' := fun r i j h => rfl }
  refine ⟨C, fun x => Iff.rfl, ?_⟩
  refine ⟨{ toFun := fun a => ⟨fun d => q A d a, fun i j h => rfl⟩
            map_one' := by ext d; exact map_one (q A d)
            map_zero' := by ext d; exact map_zero (q A d)
            map_add' := by intro x y; ext d; exact map_add (q A d) x y
            map_mul' := by intro x y; ext d; exact map_mul (q A d) x y
            commutes' := fun r => rfl }, fun a d => rfl⟩
