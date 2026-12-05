import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1
import Mathlib

/-!
Step Erdos142.erdos_142.variants.lower.R32.H2.R1.H1: hypothesis of reduction Erdos142.erdos_142.variants.lower.R32.H2.R1.

Cut [1, N] into q = N / M + 1 blocks of length M; the part of a progression-free set in each block
translates into [1, M], so r k N <= q * r k M, and M q <= N + M. For k <= 1 one has r k n = n.

The lemmas in namespace A below (interval covering submultiplicativity of r) follow the merged proof
file proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H1.lean of this repository.
-/

namespace A

open Erdos142 Finset

lemma hf0 (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  rintro t ht hAP
  have h : t = ∅ := by simpa using ht
  rw [h] at hAP
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact zero_le_one
  · exact absurd hAP (Set.not_isAPOfLength_empty (by exact_mod_cast hk))

lemma shift {M k : ℕ} {t : Set ℕ} (h : t.IsAPOfLength k) :
    ((fun x => M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, he⟩ := h
  refine ⟨M + a, d, ?_, ?_⟩
  · change ((fun x => M + x) '' t).encard = (k : ℕ∞)
    rw [Set.InjOn.encard_image (fun x _ y _ hxy => Nat.add_left_cancel hxy)]
    exact hc
  · rw [he]
    ext x
    constructor
    · rintro ⟨y, ⟨i, hi, rfl⟩, h2⟩
      exact ⟨i, hi, by rw [Nat.add_assoc]; exact h2⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by rw [Nat.add_assoc]⟩

lemma em {k : ℕ} (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := ⟨∅, empty_subset _, by simpa using hf0 k, rfl⟩
  have hb : BddAbove C := ⟨N, by rintro _ ⟨S, hS, -, rfl⟩; simpa using card_le_card hS⟩
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cr {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ⟨N, ?_⟩ ⟨S, hS, hf, rfl⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

lemma rm {k : ℕ} : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, zc⟩ := em M
  rw [zc]
  exact cr (hS.trans (Icc_subset_Icc_right hMN)) hf

lemma ra {k : ℕ} (M N : ℕ) : r k (M + N) ≤ r k M + r k N := by
  classical
  obtain ⟨S, hS, hf, zc⟩ := em (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply cr
    · intro x hx
      obtain ⟨hxS, hxM⟩ := mem_filter.1 hx
      exact mem_Icc.2 ⟨(mem_Icc.1 (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply cr (filter_subset _ _)
    intro t ht hAP
    exact hf _ (by rintro _ ⟨x, hx, rfl⟩; exact (mem_filter.1 (ht hx)).2) (shift hAP)
  have hRU : R.card ≤ U.card := by
    refine card_le_card_of_injOn (fun x => x - M) ?_ ?_
    · intro x hx
      obtain ⟨hxS, hxM⟩ := mem_filter.1 hx
      obtain ⟨hx1, hxN⟩ := mem_Icc.1 (hS hxS)
      have hMx : M < x := lt_of_not_ge hxM
      refine mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
      · exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt hMx)
      · exact (Nat.sub_le_sub_right hxN M).trans_eq (by rw [Nat.add_comm M N]; exact Nat.add_sub_cancel N M)
      · rw [Nat.add_sub_cancel' hMx.le]
        exact hxS
    · intro x hx y hy hxy
      obtain ⟨-, hxM⟩ := mem_filter.1 hx
      obtain ⟨-, hyM⟩ := mem_filter.1 hy
      have hx' : M ≤ x := (lt_of_not_ge hxM).le
      have hy' : M ≤ y := (lt_of_not_ge hyM).le
      have hxy' : x - M = y - M := hxy
      calc x = x - M + M := (Nat.sub_add_cancel hx').symm
        _ = y - M + M := by rw [hxy']
        _ = y := Nat.sub_add_cancel hy'
  have zp : S.card = L.card + R.card := (card_filter_add_card_filter_not (· ≤ M)).symm
  calc r k (M + N) = S.card := zc
    _ = L.card + R.card := zp
    _ ≤ r k M + r k N := Nat.add_le_add hL (hRU.trans hU)

theorem rl {k q M N : ℕ} (hN : N ≤ q * M) : r k N ≤ q * r k M := by
  have zq : ∀ m : ℕ, r k (m * M) ≤ m * r k M := by
    intro m
    induction m with
    | zero =>
      obtain ⟨S, hS, -, zc⟩ := em (k := k) 0
      have h0 : S = ∅ := by simpa using hS
      simp [zc, h0]
    | succ m ih =>
      calc r k ((m + 1) * M) = r k (m * M + M) := by ring
        _ ≤ r k (m * M) + r k M := ra (m * M) M
        _ ≤ m * r k M + r k M := Nat.add_le_add_right ih _
        _ = (m + 1) * r k M := by ring
  exact (rm hN).trans (zq q)

end A

theorem dens_block_aux (k M N : ℕ) (hM : 0 < M) :
    M * Erdos142.r k N ≤ (N + M) * Erdos142.r k M := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h1 : ∀ n, Erdos142.r k n = n := by
      intro n
      interval_cases k
      · exact Set.IsAPOfLengthFree.maxCard_zero n
      · exact Set.IsAPOfLengthFree.maxCard_one n
    rw [h1 N, h1 M]
    nlinarith [Nat.zero_le (M * M)]
  · have h := A.rl (k := k) (q := N / M + 1) (M := M) (N := N) (by
      rw [Nat.add_mul, one_mul]
      exact (Nat.lt_div_mul_add hM).le)
    calc M * Erdos142.r k N ≤ M * ((N / M + 1) * Erdos142.r k M) := Nat.mul_le_mul_left _ h
      _ = (M * (N / M) + M) * Erdos142.r k M := by ring
      _ ≤ (N + M) * Erdos142.r k M :=
          Nat.mul_le_mul_right _ (by have := Nat.mul_div_le N M; omega)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1.H1 := by
  intro k M N hMN
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have h := dens_block_aux k M N hM
    calc Erdos142.r k N * M = M * Erdos142.r k N := Nat.mul_comm _ _
      _ ≤ (N + M) * Erdos142.r k M := h
      _ ≤ (2 * N) * Erdos142.r k M := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (Erdos142.r k M * N) := by ring
