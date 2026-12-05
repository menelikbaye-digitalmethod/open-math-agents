import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2
-- Uses: #254301
-- Closes k = 1 unconditionally (for every N ≥ 40 and C ≥ 2, every m ∈ Icc 9 (N - 9) has t ≤ N < p).
-- For k = 2 and m + 9 < N, every t ∈ Icc (m - 8) (m + 9) satisfies 0 < t < N < p^2, forcing
-- t.factorization p ≤ 1 and simplifying the condition to pure divisibility p ∣ t → p ∣ t.centralBinom (H1).
-- Isolates k ≥ 3 as H2, combining via C = max C1 C2.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2

open Finset
open scoped Classical

private lemma windows_one (N : ℕ) (hN : 40 ≤ N) :
    N < 2 * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ 1 → t.factorization p ≤ t.centralBinom.factorization p)).card := by
  have hsub : Icc 9 (N - 9) ⊆ (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ 1 → t.factorization p ≤ t.centralBinom.factorization p) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hm1, ?_⟩
    intro t ht p _ _ hNp
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
    rw [pow_one] at hNp
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => by
      have hle := Nat.le_of_dvd (show 0 < t by omega) hd
      omega)]
    exact Nat.zero_le _
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

private lemma fac_le_of_sq_gt {t p : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p ^ 2)
    (hdvd : p ∣ t → p ∣ t.centralBinom) :
    t.factorization p ≤ t.centralBinom.factorization p := by
  by_cases hpt : p ∣ t
  · have hle1 : t.factorization p ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ t.factorization p := by omega
      have hp2 : p ^ 2 ∣ t := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2
      have := Nat.le_of_dvd ht hp2
      omega
    have hcb_ne : t.centralBinom ≠ 0 := Nat.ne_of_gt (Nat.centralBinom_pos t)
    have hge1 : 1 ≤ t.centralBinom.factorization p :=
      (hp.dvd_iff_one_le_factorization hcb_ne).mp (hdvd hpt)
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpt]
    exact Nat.zero_le _

def H1 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ 2 → p ∣ t → p ∣ t.centralBinom)).card

def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 3 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ k → t.factorization p ≤ t.centralBinom.factorization p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨C1, hC1, hH1⟩ := h1
  obtain ⟨C2, hC2, hH2⟩ := h2
  refine ⟨max C1 C2, ?_⟩
  intro k hk L
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨max L 40, le_max_left L 40, ?_⟩
    have hw := windows_one (max L 40) (le_max_right L 40)
    have hC : 2 ≤ max C1 C2 := le_trans hC1 (le_max_left C1 C2)
    exact lt_of_lt_of_le hw (Nat.mul_le_mul_right _ hC)
  · by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨N, hNL, hNlt⟩ := hH1 L
      refine ⟨N, hNL, ?_⟩
      have hsub : ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
          ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
            N < p ^ 2 → p ∣ t → p ∣ t.centralBinom)) ⊆
          ((range N).filter (fun m => 9 ≤ m ∧
          ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
            N < p ^ 2 → t.factorization p ≤ t.centralBinom.factorization p)) := by
        intro m hm
        obtain ⟨hmR, hm9, hmN, hdiv⟩ := mem_filter.mp hm
        refine mem_filter.mpr ⟨hmR, hm9, ?_⟩
        intro t ht p hp hp17 hNp2
        obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
        exact fac_le_of_sq_gt hp (by omega) (by omega) (hdiv t ht p hp hp17 hNp2)
      have hcard := card_le_card hsub
      have hC : C1 ≤ max C1 C2 := le_max_left C1 C2
      exact lt_of_lt_of_le hNlt (Nat.mul_le_mul hC hcard)
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨N, hNL, hNlt⟩ := hH2 k hk3 L
      refine ⟨N, hNL, ?_⟩
      have hC : C2 ≤ max C1 C2 := le_max_right C1 C2
      exact lt_of_lt_of_le hNlt (Nat.mul_le_mul_right _ hC)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2
