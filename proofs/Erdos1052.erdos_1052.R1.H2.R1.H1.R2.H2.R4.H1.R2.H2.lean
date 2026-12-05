import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R2

/-! Counting odd prime factors and extracting the odd divisor from the unitary product. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R2.H2 := by
  classical
  intro K z e a n hn _ S hS _ _ hz ha _
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hprime, hne, hsq⟩ := (hS p).mp hp
    exact mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩⟩
  have hcount := card_odd_primeFactors_le hn
  rw [filter_ne', ← Nat.factorization_def n Nat.prime_two, ha] at hcount
  have htwo : 2 ∣ n := by
    by_contra h
    have hm : 2 ∉ n.primeFactors := fun hp => h (Nat.dvd_of_mem_primeFactors hp)
    have ha0 : a = 0 := ha.symm.trans (Nat.factorization_eq_zero_of_not_dvd h)
    have hc : n.primeFactors.card ≤ 1 := by simpa [erase_eq_of_notMem hm, ha0] using hcount
    have hzmem := mem_of_mem_erase (hsub hz)
    have hs : n.primeFactors = {z} := eq_singleton_iff_unique_mem.mpr
      ⟨hzmem, fun p hp => card_le_one.mp hc p hp z hzmem⟩
    have hbal := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hn0
    simp only [hs, prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    simp [hn1] at hzmem
  have hleft : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    exact mem_filter.trans ⟨And.right, fun hp => ⟨hsub hp, hp⟩⟩
  have hright : (n.primeFactors.erase 2).filter (fun p => p ∉ S) =
      n.primeFactors \ insert 2 S := by
    ext p
    simp only [mem_filter, mem_erase, mem_sdiff, mem_insert, not_or]
    tauto
  constructor
  · have hc := card_filter_add_card_filter_not (s := n.primeFactors.erase 2) (fun p => p ∈ S)
    rw [hleft, hright] at hc
    exact hc.le.trans hcount
  · have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
      intro p hp hne hout
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpos := hprime.factorization_pos_of_dvd hn0 hdvd
      have hlt : ¬ 2 ≤ n.factorization p := fun h =>
        hout ((hS p).mpr ⟨hprime, hne, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
      omega
    have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn htwo hsimple
    rw [hleft, hright, ha, mul_assoc, mul_assoc] at hbal
    have hapos : 0 < a := ha ▸ Nat.prime_two.factorization_pos_of_dvd hn0 htwo
    have hodd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero hapos.ne').add_one
    apply (hodd.coprime_two_right.pow_right (a + 1)).dvd_of_dvd_mul_left
    rw [← hbal]
    exact dvd_mul_right _ _
