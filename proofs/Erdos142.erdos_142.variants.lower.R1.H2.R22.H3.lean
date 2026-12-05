import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22
import Mathlib
open Finset Nat
/-!
Erdős 142, step lower.R1.H2.R22.H3: window averaging (reverse Markov inequality).

Let `q = L / J` and `c_m = |T ∩ (t + m J, t + (m + 1) J]|`. The window `(t, t + L]` is the
disjoint union of the `q` full windows and the tail `(t + q J, t + L]`, which lies inside the
window starting at `L - J` because `L < (q + 1) J`. Upper regularity gives `c_m L ≤ 2 |T| J`
and the same bound for the tail. Let `G` be the good windows (`|T| J ≤ 4 c_m L`) and `B` the
bad ones. Summing, `4 |T| L ≤ 8 |G| |T| J + |B| |T| J + 8 |T| J`, and `q J ≤ L` gives
`4 q ≤ 8 |G| + |B| + 8` when `|T| > 0`, hence `3 q ≤ 8 |G| + 8`. If `T` is empty, every window
is good.
-/

namespace OMA.Erdos142_R1_H2_R22_H3

lemma card_inter_Ioc_split (T : Finset ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (T ∩ Finset.Ioc a c).card = (T ∩ Finset.Ioc a b).card + (T ∩ Finset.Ioc b c).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    rw [← inter_union_distrib_left, Finset.Ioc_union_Ioc_eq_Ioc hab hbc]
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_inter, mem_Ioc] at hx hx'
    omega

lemma sum_windows (T : Finset ℕ) (t J n : ℕ) :
    (T ∩ Finset.Ioc t (t + n * J)).card =
      ∑ m ∈ range n, (T ∩ Finset.Ioc (t + m * J) (t + (m + 1) * J)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : t + n * J ≤ t + (n + 1) * J :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) t
    rw [sum_range_succ, ← ih, card_inter_Ioc_split T (b := t + n * J) (by omega) hle]

lemma reverse_markov (q L J n R : ℕ) (c : ℕ → ℕ) (hqJ : q * J ≤ L)
    (hn : n = (∑ m ∈ range q, c m) + R) (hwin : ∀ m < q, c m * L ≤ 2 * n * J)
    (htail : R * L ≤ 2 * n * J) :
    3 * q ≤ 8 * ((range q).filter (fun m ↦ n * J ≤ 4 * c m * L)).card + 8 := by
  set G := (range q).filter (fun m ↦ n * J ≤ 4 * c m * L) with hG
  set B := (range q).filter (fun m ↦ ¬ (n * J ≤ 4 * c m * L)) with hB
  have hGB : G.card + B.card = q := by
    rw [hG, hB, card_filter_add_card_filter_not, card_range]
  have hsum : ∑ m ∈ range q, c m = ∑ m ∈ G, c m + ∑ m ∈ B, c m :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hGs : (∑ m ∈ G, c m) * L ≤ G.card * (2 * n * J) := by
    rw [sum_mul]
    calc ∑ m ∈ G, c m * L ≤ ∑ _m ∈ G, 2 * n * J :=
          sum_le_sum (fun m hm =>
            hwin m (mem_range.mp (mem_filter.mp hm).1))
      _ = G.card * (2 * n * J) := by rw [sum_const, smul_eq_mul]
  have hBs : 4 * ((∑ m ∈ B, c m) * L) ≤ B.card * (n * J) := by
    rw [sum_mul, mul_sum]
    calc ∑ m ∈ B, 4 * (c m * L) ≤ ∑ _m ∈ B, n * J :=
          sum_le_sum (fun m hm => by
            have h := (mem_filter.mp hm).2
            rw [not_le] at h
            rw [← mul_assoc]
            exact h.le)
      _ = B.card * (n * J) := by rw [sum_const, smul_eq_mul]
  have e1 : q * J * n ≤ L * n := mul_le_mul_right n hqJ
  have e2 : n * L = (∑ m ∈ G, c m) * L + (∑ m ∈ B, c m) * L + R * L := by
    rw [hn, hsum]
    ring
  have hmain : 4 * q * (n * J) ≤ (8 * G.card + B.card + 8) * (n * J) := by
    nlinarith [e1, e2, hGs, hBs, htail]
  rcases Nat.eq_zero_or_pos (n * J) with hX | hX
  · have hB0 : B.card = 0 := by
      rw [Finset.card_eq_zero, hB, Finset.filter_eq_empty_iff]
      intro m _
      rw [hX]
      exact not_not.mpr (zero_le _)
    omega
  · have h4 : 4 * q ≤ 8 * G.card + B.card + 8 := le_of_mul_le_mul_right hmain hX
    omega

end OMA.Erdos142_R1_H2_R22_H3

open OMA.Erdos142_R1_H2_R22_H3 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22.H3 := by
  intro t L J T hT hJ hJL hreg
  have hqJ : L / J * J ≤ L := div_mul_le_self L J
  have hLlt : L < L / J * J + J := by
    have h1 := div_add_mod L J
    have h2 := mod_lt L hJ
    have h3 : J * (L / J) = L / J * J := mul_comm _ _
    omega
  have hn : T.card = (∑ m ∈ range (L / J),
      (T ∩ Finset.Ioc (t + m * J) (t + (m + 1) * J)).card) +
      (T ∩ Finset.Ioc (t + L / J * J) (t + L)).card := by
    rw [← sum_windows T t J (L / J),
      ← card_inter_Ioc_split T (a := t) (b := t + L / J * J) (c := t + L) (by omega) (by omega),
      inter_eq_left.mpr hT]
  refine reverse_markov (L / J) L J T.card (T ∩ Finset.Ioc (t + L / J * J) (t + L)).card
    (fun m ↦ (T ∩ Finset.Ioc (t + m * J) (t + (m + 1) * J)).card) hqJ hn ?_ ?_
  · intro m hm
    have h1 : m * J + J ≤ L := by
      have h : (m + 1) * J ≤ L / J * J := mul_le_mul_right _ hm
      have h' : (m + 1) * J = m * J + J := by ring
      omega
    have h2 := hreg (m * J) h1
    have heq : t + m * J + J = t + (m + 1) * J := by ring
    rw [heq] at h2
    exact h2
  · have hsub : T ∩ Finset.Ioc (t + L / J * J) (t + L) ⊆
        T ∩ Finset.Ioc (t + (L - J)) (t + (L - J) + J) :=
      inter_subset_inter (subset_refl T) (Finset.Ioc_subset_Ioc (by omega) (by omega))
    exact (mul_le_mul_right L (card_le_card hsub)).trans (hreg (L - J) (by omega))
