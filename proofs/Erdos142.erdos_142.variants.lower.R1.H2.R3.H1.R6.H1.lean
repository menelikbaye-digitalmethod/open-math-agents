import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6
import Mathlib

/-!
# A popular difference and a dyadic class of differences

Step H1 of reduction R1.H2.R3.H1.R6 of Erdős 142 (reduction by @mattdorman). Let S be a subset
of [1, M] with at least two elements and let c(d) be the number of x in S with x + d in S.
Then (a) some d₀ in [1, M] has |S| (|S| - 1) ≤ 2 M c(d₀), and (b) there are W ⊆ [1, M] and
1 ≤ D ≤ M with D ≤ c(d) < 2D for all d in W and |S| (|S| - 1) ≤ 4 (log₂ M + 1) |W| D.

Proof. The ordered pairs x < y in S are counted by their differences d = y - x in [1, M], so
|S| (|S| - 1) ≤ 2 ∑ c(d) (`pairs_le`). (a) is the pigeonhole principle over the M differences.
For (b), split the differences with c(d) > 0 by j = log₂ c(d), which lies in [0, log₂ M]
because c(d) ≤ |S| ≤ M; one of the log₂ M + 1 classes carries at least a 1/(log₂ M + 1) share
of the sum, and on that class 2^j ≤ c(d) < 2 · 2^j.
-/

namespace OMADyadic

open Finset

/-- Number of x in S with x + d in S. -/
def cnt (S : Finset ℕ) (d : ℕ) : ℕ := (S.filter (fun x => x + d ∈ S)).card

/-- Ordered pairs of distinct elements of S are counted, twice, by their differences. -/
theorem pairs_le (M : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 M) :
    S.card * (S.card - 1) ≤ 2 * ∑ d ∈ Icc 1 M, cnt S d := by
  classical
  obtain ⟨Plt, hPlt⟩ : ∃ Plt : Finset (ℕ × ℕ),
      Plt = S.offDiag.filter (fun p : ℕ × ℕ => p.1 < p.2) := ⟨_, rfl⟩
  have h1 : S.offDiag.card ≤ 2 * Plt.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S.offDiag)
      (fun p : ℕ × ℕ => p.1 < p.2)
    rw [← hPlt] at hsplit
    have hle : (S.offDiag.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).card ≤ Plt.card := by
      apply Finset.card_le_card_of_injOn Prod.swap
      · intro p hp
        rw [mem_coe, mem_filter, mem_offDiag] at hp
        rw [mem_coe, hPlt, mem_filter, mem_offDiag]
        have hne := hp.1.2.2
        have hnl := hp.2
        exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hne⟩, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
      · exact Prod.swap_injective.injOn
    omega
  have h2 : Plt.card ≤ ∑ d ∈ Icc 1 M, cnt S d := by
    have hmaps : ∀ p ∈ Plt, p.2 - p.1 ∈ Icc 1 M := by
      intro p hp
      rw [hPlt, mem_filter, mem_offDiag] at hp
      have hb := mem_Icc.mp (hS hp.1.2.1)
      have ha := mem_Icc.mp (hS hp.1.1)
      have hlt := hp.2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_le_sum
    intro d _
    unfold cnt
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
    · intro p hp
      rw [mem_coe, mem_filter, hPlt, mem_filter, mem_offDiag] at hp
      rw [mem_coe, mem_filter]
      have hlt := hp.1.2
      have hd := hp.2
      have e : p.1 + d = p.2 := by omega
      exact ⟨hp.1.1.1, by rw [e]; exact hp.1.1.2.1⟩
    · intro p hp q hq hpq
      rw [mem_coe, mem_filter, hPlt, mem_filter, mem_offDiag] at hp hq
      have h3 := hp.1.2
      have h4 := hq.1.2
      have h5 := hp.2
      have h6 := hq.2
      have hpq' : p.1 = q.1 := hpq
      exact Prod.ext hpq' (by omega)
  have h3 : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [← h3]
  exact le_trans h1 (Nat.mul_le_mul_left 2 h2)

/-- A popular difference, and a dyadic class of differences carrying a 1/(log M + 1) share. -/
theorem main (M : ℕ) (S : Finset ℕ) (hM : 1 ≤ M) (hS : S ⊆ Icc 1 M) (h2 : 2 ≤ S.card) :
    (∃ d₀ ∈ Icc 1 M, S.card * (S.card - 1) ≤ 2 * M * cnt S d₀) ∧
    (∃ W : Finset ℕ, ∃ D : ℕ, W ⊆ Icc 1 M ∧ 1 ≤ D ∧ D ≤ M ∧
      S.card * (S.card - 1) ≤ 4 * (Nat.log 2 M + 1) * W.card * D ∧
      ∀ d ∈ W, D ≤ cnt S d ∧ cnt S d < 2 * D) := by
  classical
  have hA := pairs_le M S hS
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = S.card * (S.card - 1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ∑ d ∈ Icc 1 M, cnt S d := ⟨_, rfl⟩
  rw [← hK, ← hT] at hA
  rw [← hK]
  have hK2 : 2 ≤ K := by
    rw [hK]
    have h1 : 1 ≤ S.card - 1 := by omega
    calc 2 ≤ S.card := h2
      _ = S.card * 1 := (mul_one _).symm
      _ ≤ S.card * (S.card - 1) := Nat.mul_le_mul_left _ h1
  have hT1 : 1 ≤ T := by omega
  have hcard : S.card ≤ M := by
    calc S.card ≤ (Icc 1 M).card := card_le_card hS
      _ = M := by
          rw [Nat.card_Icc]
          omega
  have hcnt : ∀ d, cnt S d ≤ M := fun d => le_trans (card_filter_le _ _) hcard
  constructor
  · by_contra hno
    push Not at hno
    have hlt : ∑ d ∈ Icc 1 M, 2 * M * cnt S d < ∑ _d ∈ Icc 1 M, K :=
      Finset.sum_lt_sum_of_nonempty ⟨1, mem_Icc.mpr ⟨le_rfl, hM⟩⟩ hno
    rw [← Finset.mul_sum, ← hT, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hlt
    have hMK : (M + 1 - 1) * K ≤ M * (2 * T) := by
      have e : M + 1 - 1 = M := by omega
      rw [e]
      exact Nat.mul_le_mul_left _ hA
    have e2 : 2 * M * T = M * (2 * T) := by ring
    rw [e2] at hlt
    exact lt_irrefl _ (lt_of_lt_of_le hlt hMK)
  · obtain ⟨L, hL⟩ : ∃ L : ℕ, L = Nat.log 2 M := ⟨_, rfl⟩
    rw [← hL]
    obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = (Icc 1 M).filter (fun d => 0 < cnt S d) := ⟨_, rfl⟩
    have hTI : ∑ d ∈ I, cnt S d = T := by
      rw [hI, hT]
      apply Finset.sum_filter_of_ne
      intro d _ hd
      exact Nat.pos_of_ne_zero hd
    have hmaps : ∀ d ∈ I, Nat.log 2 (cnt S d) ∈ range (L + 1) := by
      intro d _
      rw [mem_range, hL]
      exact Nat.lt_succ_of_le (Nat.log_mono_right (hcnt d))
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun d => cnt S d)
    rw [hTI] at hfib
    have hex : ∃ j ∈ range (L + 1),
        T ≤ (L + 1) * ∑ d ∈ I.filter (fun d => Nat.log 2 (cnt S d) = j), cnt S d := by
      by_contra hno
      push Not at hno
      have hlt : ∑ j ∈ range (L + 1),
          (L + 1) * ∑ d ∈ I.filter (fun d => Nat.log 2 (cnt S d) = j), cnt S d
          < ∑ _j ∈ range (L + 1), T :=
        Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos L)⟩ hno
      rw [← Finset.mul_sum, hfib, Finset.sum_const, card_range, smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨j, _, hj⟩ := hex
    obtain ⟨W, hW⟩ : ∃ W : Finset ℕ, W = I.filter (fun d => Nat.log 2 (cnt S d) = j) :=
      ⟨_, rfl⟩
    rw [← hW] at hj
    have hWmem : ∀ d ∈ W, 2 ^ j ≤ cnt S d ∧ cnt S d < 2 * 2 ^ j := by
      intro d hd
      rw [hW, mem_filter, hI, mem_filter] at hd
      have hpos : cnt S d ≠ 0 := Nat.pos_iff_ne_zero.mp hd.1.2
      have h1 := Nat.pow_log_le_self 2 hpos
      have h2' := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (cnt S d)
      rw [hd.2] at h1 h2'
      rw [pow_succ] at h2'
      exact ⟨h1, by omega⟩
    have hsumW : ∑ d ∈ W, cnt S d ≤ W.card * (2 * 2 ^ j) := by
      calc ∑ d ∈ W, cnt S d ≤ ∑ _d ∈ W, 2 * 2 ^ j :=
            Finset.sum_le_sum (fun d hd => (hWmem d hd).2.le)
        _ = W.card * (2 * 2 ^ j) := by rw [Finset.sum_const, smul_eq_mul]
    have hWne : W.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      rw [hem] at hj
      simp at hj
      omega
    obtain ⟨d, hd⟩ := hWne
    refine ⟨W, 2 ^ j, ?_, Nat.one_le_two_pow, le_trans (hWmem d hd).1 (hcnt d), ?_, hWmem⟩
    · rw [hW, hI]
      exact (filter_subset _ _).trans (filter_subset _ _)
    · calc K ≤ 2 * T := hA
        _ ≤ 2 * ((L + 1) * ∑ d ∈ W, cnt S d) := Nat.mul_le_mul_left _ hj
        _ ≤ 2 * ((L + 1) * (W.card * (2 * 2 ^ j))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsumW)
        _ = 4 * (L + 1) * W.card * 2 ^ j := by ring

end OMADyadic

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6.H1 :=
  fun M S hM hS h2 => OMADyadic.main M S hM hS h2
