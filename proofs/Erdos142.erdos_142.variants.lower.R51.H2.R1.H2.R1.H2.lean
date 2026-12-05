import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1
import Mathlib
open Finset Nat

/-!
# A window of length M with nearly the average density

Step H2 of reduction R51.H2.R1.H2.R1 of Erdős 142 (reduction by @bennybuoy): for A ⊆ [1, N]
and 0 < M ≤ N there is b with M |A| ≤ (N + M) |{x in [1, M] : b + x in A}|. An averaging
argument.

Proof. Let c be the largest window count over b < N. The elements of A that are at most M all
lie in the window b = 0, so there are at most c of them. Each element a > M of A lies in exactly
M of the windows with 1 ≤ b < N (those with a - M ≤ b ≤ a - 1), so M times the number of such
elements is at most the sum of the window counts over b < N, which is at most N c. Adding the
two bounds gives M |A| ≤ (N + M) c.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1.H2 := by
  classical
  intro M N A hM hMN hA
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℕ → ℕ,
      cnt = fun b => ((Finset.Icc 1 M).filter fun x => b + x ∈ A).card := ⟨_, rfl⟩
  have hne : (range N).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨b, hb, hmax⟩ := exists_max_image (range N) cnt hne
  refine ⟨b, ?_⟩
  have hI : (Finset.Icc 1 M).card = M := by simp
  have h1 : (A.filter (fun a => a ≤ M)).card ≤ cnt 0 := by
    rw [hcnt]
    apply card_le_card
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    have ha3 := mem_Icc.mp (hA ha1)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha3.1, ha2⟩, ?_⟩
    rw [zero_add]
    exact ha1
  have h1' : (A.filter (fun a => a ≤ M)).card ≤ cnt b :=
    h1.trans (hmax 0 (mem_range.mpr (by omega)))
  have e : ∑ b' ∈ range N, cnt b'
      = ((range N ×ˢ Finset.Icc 1 M).filter (fun p => p.1 + p.2 ∈ A)).card := by
    rw [hcnt]
    simp only [card_filter]
    rw [sum_product]
  have h2 : M * (A.filter (fun a => ¬ a ≤ M)).card ≤ ∑ b' ∈ range N, cnt b' := by
    rw [e]
    calc M * (A.filter (fun a => ¬ a ≤ M)).card
        = ((A.filter (fun a => ¬ a ≤ M)) ×ˢ Finset.Icc 1 M).card := by
          rw [card_product, hI, mul_comm]
      _ ≤ _ := by
          apply card_le_card_of_injOn (fun p => (p.1 - p.2, p.2))
          · intro p hp
            obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
            obtain ⟨hp3, hp4⟩ := mem_filter.mp hp1
            have hp5 := mem_Icc.mp (hA hp3)
            have hp6 := mem_Icc.mp hp2
            refine mem_coe.mpr (mem_filter.mpr
              ⟨mem_product.mpr ⟨mem_range.mpr ?_, hp2⟩, ?_⟩)
            · show p.1 - p.2 < N
              omega
            · show p.1 - p.2 + p.2 ∈ A
              rw [Nat.sub_add_cancel (by omega)]
              exact hp3
          · intro p hp p' hp' heq
            obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
            obtain ⟨hq1, hq2⟩ := mem_product.mp (mem_coe.mp hp')
            have hp4 := (mem_filter.mp hp1).2
            have hq4 := (mem_filter.mp hq1).2
            have hp6 := mem_Icc.mp hp2
            have hq6 := mem_Icc.mp hq2
            have heq' : (p.1 - p.2, p.2) = (p'.1 - p'.2, p'.2) := heq
            have e1 := congrArg Prod.fst heq'
            have e2 := congrArg Prod.snd heq'
            have e1' : p.1 - p.2 = p'.1 - p'.2 := e1
            have e2' : p.2 = p'.2 := e2
            exact Prod.ext (by omega) e2'
  have h3 : ∑ b' ∈ range N, cnt b' ≤ N * cnt b := by
    calc ∑ b' ∈ range N, cnt b' ≤ ∑ _b' ∈ range N, cnt b :=
          sum_le_sum hmax
      _ = N * cnt b := by rw [sum_const, card_range, smul_eq_mul]
  have h4 : (A.filter (fun a => a ≤ M)).card + (A.filter (fun a => ¬ a ≤ M)).card = A.card :=
    card_filter_add_card_filter_not _
  have h5 : cnt b = ((Finset.Icc 1 M).filter fun x => b + x ∈ A).card := by rw [hcnt]
  rw [← h5]
  have h6 : M * (A.filter (fun a => a ≤ M)).card ≤ M * cnt b := mul_le_mul_left _ h1'
  calc M * A.card
      = M * (A.filter (fun a => a ≤ M)).card + M * (A.filter (fun a => ¬ a ≤ M)).card := by
        rw [← mul_add, h4]
    _ ≤ M * cnt b + N * cnt b := Nat.add_le_add h6 (h2.trans h3)
    _ = (N + M) * cnt b := by ring
