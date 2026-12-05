import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R2
import Mathlib

/-
Erdos 142, step lower.R2.H1.R1.H2.R2.H1.R4.H1.R2.H1 (reduction by @drdedge): for S in [1, n],
|S|^3 <= 64 max(|S|, T) r_3(n)^2, where T is the number of pairs (a, d), 1 <= d <= n, with
a, a + d, a + 2d in S. This is Varnavides' supersaturation inequality (P. Varnavides, 1959) in
the form with r_3(n) itself: a known kind of result, proved here by deletion.

Proof. Removing one element x from a set U kills the progressions through x, and each
progression contains three elements, so the sum over x in U of T(U - x) is at most
(|U| - 3) T(U); some x has |U| T(U - x) <= (|U| - 3) T(U) (`erase_one`). Removing elements one
at a time gives a subset S' of any size m <= s = |S| with
T(S') s (s - 1) (s - 2) <= T(S) m (m - 1) (m - 2) (`shrink`). Deleting the first term of every
progression of S' leaves a progression-free set, so |S'| <= r_3(n) + T(S') (`del`). If
|S| <= 8 r_3(n) the claim is immediate. Otherwise take m = 2 r_3(n): then r_3(n) <= T(S'), so
r s (s - 1) (s - 2) <= 8 T r^3, and s^3 <= 8 s (s - 1) (s - 2) for s >= 9 (`varn`).

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The namespace OMADel is mine;
`le_r` and `del` are from my filing for step lower.R1.H2.R3.H1.R3.H1.R3.H2.R4.H1.
-/
section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have E0 : Set.IsAPOfLength (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have uI : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact yW i hi
    have := h _ uI E0
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · intro h t ht E0
    exfalso
    obtain ⟨a, d, fE, heq⟩ := E0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at fE
      simp at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

namespace OMADel

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- Deleting the first term of every three-term progression leaves a progression-free set. -/
theorem del (M : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 M) :
    S.card ≤ r 3 M + ((S ×ˢ Finset.Icc 1 M).filter
      fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S).card := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ), T = (S ×ˢ Finset.Icc 1 M).filter
      (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S) := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ℕ, S' = S \ T.image Prod.fst := ⟨_, rfl⟩
  have hsub : S' ⊆ S := by
    rw [hS']
    exact Finset.sdiff_subset
  have hfree : (S' : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    rw [xl.Dp (by norm_num : 2 ≤ 3)]
    intro a d hd hall
    have h0 : a ∈ S' := by
      have h := Finset.mem_coe.mp (hall 0 (by norm_num))
      have e : a + 0 * d = a := by omega
      rw [e] at h
      exact h
    have h1 : a + d ∈ S' := by
      have h := Finset.mem_coe.mp (hall 1 (by norm_num))
      have e : a + 1 * d = a + d := by omega
      rw [e] at h
      exact h
    have h2 : a + 2 * d ∈ S' := Finset.mem_coe.mp (hall 2 (by norm_num))
    have ha := hsub h0
    have hb := hsub h1
    have hc := hsub h2
    have hdM : d ≤ M := by
      have h := Finset.mem_Icc.mp (hS hb)
      omega
    have hin : (a, d) ∈ T := by
      rw [hT]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_Icc.mpr ⟨hd, hdM⟩⟩, hb, hc⟩
    have hmem : a ∈ T.image Prod.fst := Finset.mem_image.mpr ⟨(a, d), hin, rfl⟩
    rw [hS'] at h0
    exact (Finset.mem_sdiff.mp h0).2 hmem
  have h1 := le_r 3 M S' (hsub.trans hS) hfree
  have h2 : S.card ≤ S'.card + (T.image Prod.fst).card := by
    rw [hS']
    exact Finset.card_le_card_sdiff_add_card
  have h3 : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
  omega

/-- Pairs (a, d) with 1 ≤ d ≤ n and a, a + d, a + 2d in S. -/
def tr (n : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)

theorem mem_tr (n : ℕ) (S : Finset ℕ) (a d : ℕ) :
    (a, d) ∈ tr n S ↔ a ∈ S ∧ (1 ≤ d ∧ d ≤ n) ∧ a + d ∈ S ∧ a + 2 * d ∈ S := by
  unfold tr
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact and_assoc

/-- Some element can be removed so that the number of progressions drops by the factor
(|S| - 3) / |S|. -/
theorem erase_one (n : ℕ) (S : Finset ℕ) (hne : S.Nonempty) :
    ∃ x ∈ S, S.card * (tr n (S.erase x)).card ≤ (S.card - 3) * (tr n S).card := by
  classical
  have hsum : ∑ x ∈ S, (tr n (S.erase x)).card ≤ (S.card - 3) * (tr n S).card := by
    calc ∑ x ∈ S, (tr n (S.erase x)).card
        ≤ ∑ x ∈ S, ((tr n S).filter
            (fun p => x ≠ p.1 ∧ x ≠ p.1 + p.2 ∧ x ≠ p.1 + 2 * p.2)).card := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.card_le_card
          rintro ⟨a, d⟩ hp
          obtain ⟨ha, hd, h1, h2⟩ := (mem_tr _ _ a d).mp hp
          refine Finset.mem_filter.mpr ⟨(mem_tr _ _ a d).mpr ⟨Finset.mem_of_mem_erase ha, hd,
            Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩, ?_, ?_, ?_⟩
          · exact fun h => (Finset.ne_of_mem_erase ha) h.symm
          · exact fun h => (Finset.ne_of_mem_erase h1) h.symm
          · exact fun h => (Finset.ne_of_mem_erase h2) h.symm
      _ = ∑ p ∈ tr n S, (S.filter
            (fun x => x ≠ p.1 ∧ x ≠ p.1 + p.2 ∧ x ≠ p.1 + 2 * p.2)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _p ∈ tr n S, (S.card - 3) := by
          apply Finset.sum_le_sum
          rintro ⟨a, d⟩ hp
          obtain ⟨ha, hd, h1, h2⟩ := (mem_tr _ _ a d).mp hp
          have h3 : ({a, a + d, a + 2 * d} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem
                (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
              Finset.card_singleton]
          have hdis : Disjoint (S.filter (fun x => x ≠ a ∧ x ≠ a + d ∧ x ≠ a + 2 * d))
              ({a, a + d, a + 2 * d} : Finset ℕ) := by
            rw [Finset.disjoint_left]
            intro x hx hx'
            obtain ⟨_, q1, q2, q3⟩ := Finset.mem_filter.mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact q1 h
            · exact q2 h
            · exact q3 h
          have hsub : S.filter (fun x => x ≠ a ∧ x ≠ a + d ∧ x ≠ a + 2 * d)
              ∪ ({a, a + d, a + 2 * d} : Finset ℕ) ⊆ S := by
            intro x hx
            rcases Finset.mem_union.mp hx with h | h
            · exact (Finset.mem_filter.mp h).1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h
              · rw [h]
                exact ha
              · rw [h]
                exact h1
              · rw [h]
                exact h2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdis, h3] at hc
          show (S.filter (fun x => x ≠ a ∧ x ≠ a + d ∧ x ≠ a + 2 * d)).card ≤ S.card - 3
          omega
      _ = (S.card - 3) * (tr n S).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hcon
  push Not at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty hne hcon
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
  have h4 := Nat.mul_le_mul_left S.card hsum
  omega

/-- Removing j elements one at a time: a subset of size |S| - j whose number of progressions
is at most T m (m - 1) (m - 2) / (s (s - 1) (s - 2)), m = |S| - j, s = |S|. -/
theorem shrink (n : ℕ) (S : Finset ℕ) : ∀ j : ℕ, j ≤ S.card →
    ∃ S' : Finset ℕ, S' ⊆ S ∧ S'.card = S.card - j ∧
      (tr n S').card * (S.card * (S.card - 1) * (S.card - 2))
        ≤ (tr n S).card * ((S.card - j) * (S.card - j - 1) * (S.card - j - 2)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨S, Finset.Subset.refl S, rfl, le_refl _⟩
  | succ j ih =>
    intro hj
    obtain ⟨S', hsub, hcard, hineq⟩ := ih (by omega)
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hx2⟩ := erase_one n S' hne
    refine ⟨S'.erase x, (Finset.erase_subset x S').trans hsub, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hx, hcard]
      omega
    · rw [hcard] at hx2
      generalize hm : S.card - j = m at hx2 hineq
      have hm' : S.card - (j + 1) = m - 1 := by omega
      have hmpos : 0 < m := by omega
      rw [hm']
      generalize (tr n (S'.erase x)).card = t2 at hx2 ⊢
      generalize (tr n S').card = t1 at hx2 hineq
      generalize (tr n S).card = T at hineq ⊢
      generalize S.card * (S.card - 1) * (S.card - 2) = P at hineq ⊢
      rcases Nat.lt_or_ge m 3 with h3 | h3
      · have h0 : m - 3 = 0 := by omega
        rw [h0, zero_mul] at hx2
        have ht2 : t2 = 0 := by
          rcases Nat.eq_zero_or_pos t2 with h | h
          · exact h
          · have h5 := Nat.mul_pos hmpos h
            omega
        rw [ht2, zero_mul]
        exact Nat.zero_le _
      · obtain ⟨u, rfl⟩ : ∃ u, m = u + 3 := ⟨m - 3, by omega⟩
        have e1 : u + 3 - 3 = u := by omega
        have a1 : u + 3 - 1 = u + 2 := by omega
        have a2 : u + 2 - 1 = u + 1 := by omega
        have a3 : u + 2 - 2 = u := by omega
        have a4 : u + 3 - 2 = u + 1 := by omega
        rw [e1] at hx2
        rw [a1, a4] at hineq
        rw [a1, a2, a3]
        have h1 : (u + 3) * t2 * P ≤ u * t1 * P := Nat.mul_le_mul_right P hx2
        have h2 : u * (t1 * P) ≤ u * (T * ((u + 3) * (u + 2) * (u + 1))) :=
          Nat.mul_le_mul_left u hineq
        have h3' : (u + 3) * (t2 * P) ≤ (u + 3) * (T * ((u + 2) * (u + 1) * u)) := by
          calc (u + 3) * (t2 * P) = (u + 3) * t2 * P := by ring
            _ ≤ u * t1 * P := h1
            _ = u * (t1 * P) := by ring
            _ ≤ u * (T * ((u + 3) * (u + 2) * (u + 1))) := h2
            _ = (u + 3) * (T * ((u + 2) * (u + 1) * u)) := by ring
        exact Nat.le_of_mul_le_mul_left h3' (by omega)

/-- Varnavides' inequality in terms of r_3(n): |S|^3 ≤ 64 max(|S|, T) r_3(n)^2. -/
theorem varn (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) :
    S.card ^ 3 ≤ 64 * max S.card (tr n S).card * (r 3 n) ^ 2 := by
  rcases le_or_gt S.card (8 * r 3 n) with hsmall | hbig
  · have h1 : S.card ^ 2 ≤ (8 * r 3 n) ^ 2 := Nat.pow_le_pow_left hsmall 2
    have h2 : S.card ≤ max S.card (tr n S).card := le_max_left _ _
    calc S.card ^ 3 = S.card * S.card ^ 2 := by ring
      _ ≤ max S.card (tr n S).card * (8 * r 3 n) ^ 2 := Nat.mul_le_mul h2 h1
      _ = 64 * max S.card (tr n S).card * (r 3 n) ^ 2 := by ring
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0⟩ := hne
    have hr1 : 1 ≤ r 3 n := by
      have h := le_r 3 n {x0} (Finset.singleton_subset_iff.mpr (hS hx0)) (by
        rw [xl.Dp (by norm_num : 2 ≤ 3)]
        intro a d hd hall
        have h0 := hall 0 (by norm_num)
        have h1 := hall 1 (by norm_num)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0 h1
        omega)
      simpa using h
    obtain ⟨S', hsub, hcard, hineq⟩ := shrink n S (S.card - 2 * r 3 n) (Nat.sub_le _ _)
    have hc2 : S'.card = 2 * r 3 n := by
      rw [hcard]
      omega
    have hdel : S'.card ≤ r 3 n + (tr n S').card := del n S' (hsub.trans hS)
    have hrt : r 3 n ≤ (tr n S').card := by omega
    have e : S.card - (S.card - 2 * r 3 n) = 2 * r 3 n := by omega
    rw [e] at hineq
    generalize S.card = s at hbig hineq ⊢
    generalize (tr n S').card = t' at hrt hineq
    generalize (tr n S).card = T at hineq ⊢
    generalize r 3 n = ρ at hbig hr1 hrt hineq ⊢
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
    have a1 : u + 2 - 1 = u + 1 := by omega
    have a2 : u + 2 - 2 = u := by omega
    rw [a1, a2] at hineq
    have b1 : 2 * ρ * (2 * ρ - 1) * (2 * ρ - 2) ≤ 2 * ρ * (2 * ρ) * (2 * ρ) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have h1 : ρ * ((u + 2) * (u + 1) * u) ≤ T * (2 * ρ * (2 * ρ) * (2 * ρ)) :=
      calc ρ * ((u + 2) * (u + 1) * u) ≤ t' * ((u + 2) * (u + 1) * u) :=
            Nat.mul_le_mul_right _ hrt
        _ ≤ T * (2 * ρ * (2 * ρ - 1) * (2 * ρ - 2)) := hineq
        _ ≤ T * (2 * ρ * (2 * ρ) * (2 * ρ)) := Nat.mul_le_mul_left _ b1
    have h2 : ρ * ((u + 2) * (u + 1) * u) ≤ ρ * (8 * T * ρ ^ 2) := by
      calc ρ * ((u + 2) * (u + 1) * u) ≤ T * (2 * ρ * (2 * ρ) * (2 * ρ)) := h1
        _ = ρ * (8 * T * ρ ^ 2) := by ring
    have h3 : (u + 2) * (u + 1) * u ≤ 8 * T * ρ ^ 2 :=
      Nat.le_of_mul_le_mul_left h2 (by omega)
    have hu : 7 ≤ u := by omega
    have h7 : 7 * u ≤ u * u := Nat.mul_le_mul_right u hu
    have hq : (u + 2) * (u + 2) ≤ 8 * ((u + 1) * u) := by nlinarith [h7]
    have h4 : (u + 2) ^ 3 ≤ 8 * ((u + 2) * (u + 1) * u) := by
      calc (u + 2) ^ 3 = (u + 2) * ((u + 2) * (u + 2)) := by ring
        _ ≤ (u + 2) * (8 * ((u + 1) * u)) := Nat.mul_le_mul_left _ hq
        _ = 8 * ((u + 2) * (u + 1) * u) := by ring
    have h5 : T ≤ max (u + 2) T := le_max_right _ _
    calc (u + 2) ^ 3 ≤ 8 * ((u + 2) * (u + 1) * u) := h4
      _ ≤ 8 * (8 * T * ρ ^ 2) := Nat.mul_le_mul_left _ h3
      _ = 64 * T * ρ ^ 2 := by ring
      _ ≤ 64 * max (u + 2) T * ρ ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)

end OMADel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R2.H1 :=
  fun n S _ hS => OMADel.varn n S hS
