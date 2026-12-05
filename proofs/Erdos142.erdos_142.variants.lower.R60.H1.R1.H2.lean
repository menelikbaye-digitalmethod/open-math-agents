import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1
import Mathlib

/-! Count each interval block directly using the fibers of `x ↦ (x - 1) / M`. -/

open Erdos142 Finset

private lemma shifted {U : Set ℕ} {k : ℕ} (B : ℕ) (h : U.IsAPOfLength k) :
    ((fun x => B + x) '' U).IsAPOfLength k := by
  obtain ⟨a, d, hc, hU⟩ := h
  refine ⟨B + a, d, ?_, ?_⟩
  · rw [ENat.card_coe_set_eq, Set.InjOn.encard_image]
    · exact hc
    · exact fun _ _ _ _ h => Nat.add_left_cancel h
  · rw [hU]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by rw [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by rw [Nat.add_assoc]⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1.H2 := by
  intro k M N hM hMN
  have cut : r k N ≤ (N / M + 1) * r k M := by
    apply csSup_le'
    rintro _ ⟨S, hS, hfree, rfl⟩
    let cell (x : ℕ) := (x - 1) / M
    have covers : ∀ x ∈ S, cell x ∈ range (N / M + 1) := fun x hx =>
      mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right
        ((Nat.sub_le _ _).trans (mem_Icc.1 (hS hx)).2)))
    calc
      S.card = ∑ j ∈ range (N / M + 1), (S.filter fun x => cell x = j).card :=
        card_eq_sum_card_fiberwise covers
      _ ≤ ∑ _j ∈ range (N / M + 1), r k M := by
        apply sum_le_sum
        intro j _
        let T := (Icc 1 M).filter fun x => j * M + x ∈ S
        have Tfree : (T : Set ℕ).IsAPOfLengthFree k := by
          intro U hU hp
          exact hfree _ (by rintro _ ⟨x, hx, rfl⟩; exact (mem_filter.1 (hU hx)).2)
            (shifted _ hp)
        have bound : T.card ≤ r k M := le_csSup
          ⟨M, by rintro _ ⟨U, hU, -, rfl⟩; simpa using card_le_card hU⟩
          ⟨T, filter_subset _ _, Tfree, rfl⟩
        refine le_trans (card_le_card_of_injOn (fun x => x - j * M) ?_ ?_) bound
        · intro x hx
          obtain ⟨hm, hj⟩ := mem_filter.1 hx
          have hx0 := (mem_Icc.1 (hS hm)).1
          have hlo := Nat.div_mul_le_self (x - 1) M
          have hhi := Nat.lt_div_mul_add (a := x - 1) hM
          change (x - 1) / M = j at hj
          rw [hj] at hlo hhi
          have hleft : j * M < x := by omega
          have hright : x ≤ j * M + M := by omega
          change x - j * M ∈ T
          exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by
            rwa [Nat.add_sub_of_le hleft.le]⟩
        · intro x hx y hy h
          have lower (z : ℕ) (hz : z ∈ S.filter fun x => cell x = j) : j * M ≤ z := by
            have hh := Nat.div_mul_le_self (z - 1) M
            have hj := (mem_filter.1 hz).2
            change (z - 1) / M = j at hj
            rw [hj] at hh
            omega
          have hx := lower x hx
          have hy := lower y hy
          change x - j * M = y - j * M at h
          omega
      _ = (N / M + 1) * r k M := by simp
  calc
    M * r k N ≤ M * ((N / M + 1) * r k M) := Nat.mul_le_mul_left _ cut
    _ = ((N / M) * M + M) * r k M := by ring
    _ ≤ 2 * N * r k M :=
      Nat.mul_le_mul_right _ (by have := Nat.div_mul_le_self N M; omega)
