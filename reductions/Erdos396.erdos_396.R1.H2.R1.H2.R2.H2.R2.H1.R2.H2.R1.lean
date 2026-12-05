import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2

/-!
Eliminate `t.factorization` for all `k ≥ 3` by proving unconditionally that at most `N / (2 * C)`
windows `Icc (m - 8) (m + 9)` contain a multiple of `p^2` for any prime `p > 36 * C` (via the
telescoping sum `∑_{p > B} 1 / ((p - 1) * p) ≤ 1 / B`). Taking `N ≥ (36 * C)^k` rules out all
primes `p ≤ 36 * C` from `N < p^k`, so on the remaining windows every relevant prime divides `t`
to power at most 1 and the condition collapses to `p ∣ t → p ∣ t.centralBinom`. We then split the
`factorization`-free target into `k = 3` (`H1`) and `k ≥ 4` (`H2`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1

open Finset
open scoped Classical

private lemma telescope_inv_sum (B k : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ Ioc B (B + k), (1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) =
      (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + k : ℕ) : ℚ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmem : B + k + 1 ∉ Ioc B (B + k) := by simp
    have hins : Ioc B (B + (k + 1)) = insert (B + k + 1) (Ioc B (B + k)) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hins, sum_insert hmem, ih]
    have hB0 : (B : ℚ) ≠ 0 := by positivity
    have hBk : ((B + k : ℕ) : ℚ) ≠ 0 := by positivity
    have hBk1 : ((B + k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have hcast : ((B + (k + 1) : ℕ) : ℚ) = ((B + k : ℕ) : ℚ) + 1 := by push_cast; ring
    have hcast2 : ((B + k + 1 : ℕ) : ℚ) = ((B + k : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [hcast, hcast2]
    have hsub1 : (((B + k : ℕ) : ℚ) + 1) - 1 = ((B + k : ℕ) : ℚ) := by ring
    rw [hsub1]
    field_simp [hB0, hBk, hBk1]
    ring

private lemma sum_inv_le (B N : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ Ioc B N, (1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) ≤ (1 : ℚ) / (B : ℚ) := by
  by_cases hBN : B ≤ N
  · have hEq : N = B + (N - B) := by omega
    rw [hEq, telescope_inv_sum B (N - B) hB]
    have hpos : (0 : ℚ) ≤ (1 : ℚ) / ((B + (N - B) : ℕ) : ℚ) := by positivity
    linarith
  · have hemp : Ioc B N = ∅ := by
      ext x
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    positivity

private lemma hit_card_le (N p : ℕ) (hp : 1 ≤ p) :
    ((Ico 1 N).filter (fun t => p ^ 2 ∣ t)).card ≤ N / p ^ 2 := by
  have hp2 : 0 < p ^ 2 := by positivity
  have hinj : Set.InjOn (fun t => t / p ^ 2) ↑((Ico 1 N).filter (fun t => p ^ 2 ∣ t)) := by
    intro t1 ht1 t2 ht2 heq
    dsimp only at heq
    simp only [mem_coe, mem_filter] at ht1 ht2
    have h1 : p ^ 2 * (t1 / p ^ 2) = t1 := Nat.mul_div_cancel' ht1.2
    have h2 : p ^ 2 * (t2 / p ^ 2) = t2 := Nat.mul_div_cancel' ht2.2
    rw [← h1, ← h2, heq]
  have hmaps : Set.MapsTo (fun t => t / p ^ 2)
      ↑((Ico 1 N).filter (fun t => p ^ 2 ∣ t)) ↑(Icc 1 (N / p ^ 2)) := by
    intro t ht
    simp only [mem_coe, mem_filter, mem_Ico] at ht
    simp only [mem_coe, mem_Icc]
    have hle : p ^ 2 ≤ t := Nat.le_of_dvd ht.1.1 ht.2
    exact ⟨Nat.div_pos hle hp2, Nat.div_le_div_right ht.1.2.le⟩
  have hcard := card_le_card_of_injOn (fun t => t / p ^ 2) hmaps hinj
  simpa [Nat.card_Icc] using hcard

private lemma badSq_card_bound (C N : ℕ) (hC : 2 ≤ C) :
    C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∃ t ∈ Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ 36 * C < p ∧ p ^ 2 ∣ t)).card ≤ N := by
  let B := 36 * C
  have hB1 : 1 ≤ B := by omega
  let Bad := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∃ t ∈ Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ t)
  let Hit : ℕ → Finset ℕ := fun p => (Ico 1 N).filter (fun t => p ^ 2 ∣ t)
  have hsub : Bad ⊆ (Ioc B N).biUnion (fun p => (Hit p).biUnion (fun t => Icc (t - 9) (t + 8))) := by
    intro m hm
    simp only [Bad, mem_filter, mem_range] at hm
    rcases hm with ⟨_, h9, hm9, t, ht, p, hp, hBp, hp2t⟩
    have ht1 : 1 ≤ t := by
      have := (mem_Icc.mp ht).1
      omega
    have htN : t < N := by
      have := (mem_Icc.mp ht).2
      omega
    have hpN : p ≤ N := by
      have h1 : p ^ 2 ≤ t := Nat.le_of_dvd ht1 hp2t
      have h2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
      omega
    rw [mem_biUnion]
    refine ⟨p, mem_Ioc.mpr ⟨hBp, hpN⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨t, ?_, ?_⟩
    · simp only [Hit, mem_filter, mem_Ico]
      exact ⟨⟨ht1, htN⟩, hp2t⟩
    · rw [mem_Icc]
      have hlo := (mem_Icc.mp ht).1
      have hhi := (mem_Icc.mp ht).2
      omega
  have hcard_nat : Bad.card ≤ 18 * ∑ p ∈ Ioc B N, (N / p ^ 2) := by
    calc Bad.card
        ≤ ((Ioc B N).biUnion (fun p => (Hit p).biUnion (fun t => Icc (t - 9) (t + 8)))).card :=
          card_le_card hsub
      _ ≤ ∑ p ∈ Ioc B N, ((Hit p).biUnion (fun t => Icc (t - 9) (t + 8))).card :=
          card_biUnion_le
      _ ≤ ∑ p ∈ Ioc B N, (Hit p).card * 18 := by
          apply sum_le_sum
          intro p _
          calc ((Hit p).biUnion (fun t => Icc (t - 9) (t + 8))).card
              ≤ ∑ t ∈ Hit p, (Icc (t - 9) (t + 8)).card := card_biUnion_le
            _ ≤ ∑ _t ∈ Hit p, 18 := by
                apply sum_le_sum
                intro t _
                rw [Nat.card_Icc]
                omega
            _ = (Hit p).card * 18 := by simp
      _ ≤ ∑ p ∈ Ioc B N, (N / p ^ 2) * 18 := by
          apply sum_le_sum
          intro p hp
          have hp1 : 1 ≤ p := by
            have := (mem_Ioc.mp hp).1
            omega
          exact Nat.mul_le_mul_right 18 (hit_card_le N p hp1)
      _ = 18 * ∑ p ∈ Ioc B N, (N / p ^ 2) := by
          rw [← sum_mul, Nat.mul_comm]
  have hcard_rat : (Bad.card : ℚ) ≤ (18 : ℚ) * (N : ℚ) / (B : ℚ) := by
    have h1 : (Bad.card : ℚ) ≤ (18 : ℚ) * ∑ p ∈ Ioc B N, ((N / p ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast hcard_nat
    have h2 : ∑ p ∈ Ioc B N, ((N / p ^ 2 : ℕ) : ℚ) ≤
        ∑ p ∈ Ioc B N, (N : ℚ) * ((1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ))) := by
      apply sum_le_sum
      intro p hp
      have hp2 : 2 ≤ p := by
        have := (mem_Ioc.mp hp).1
        omega
      have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
      have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
        linarith
      have hdiv_le : ((N / p ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) / ((p : ℚ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : (N / p ^ 2) * p ^ 2 ≤ N := Nat.div_mul_le_self N (p ^ 2)
        exact_mod_cast hnat
      have hden_le : ((p : ℚ) - 1) * (p : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
      have hfrac_le : (N : ℚ) / ((p : ℚ) ^ 2) ≤ (N : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      calc ((N / p ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) / ((p : ℚ) ^ 2) := hdiv_le
        _ ≤ (N : ℚ) / (((p : ℚ) - 1) * (p : ℚ)) := hfrac_le
        _ = (N : ℚ) * ((1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ))) := by ring
    have h3 : ∑ p ∈ Ioc B N, (N : ℚ) * ((1 : ℚ) / (((p : ℚ) - 1) * (p : ℚ))) ≤
        (N : ℚ) * ((1 : ℚ) / (B : ℚ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_le B N hB1) (by positivity)
    calc (Bad.card : ℚ)
        ≤ (18 : ℚ) * ∑ p ∈ Ioc B N, ((N / p ^ 2 : ℕ) : ℚ) := h1
      _ ≤ (18 : ℚ) * ((N : ℚ) * ((1 : ℚ) / (B : ℚ))) := by
          exact mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity)
      _ = (18 : ℚ) * (N : ℚ) / (B : ℚ) := by ring
  have hmul_rat : ((C * Bad.card : ℕ) : ℚ) ≤ (N : ℚ) := by
    have hCpos : (0 : ℚ) < (C : ℚ) := by positivity
    have hBcast : (B : ℚ) = 36 * (C : ℚ) := by simp [B]
    have hstep : (C : ℚ) * (Bad.card : ℚ) ≤ (C : ℚ) * ((18 : ℚ) * (N : ℚ) / (B : ℚ)) :=
      mul_le_mul_of_nonneg_left hcard_rat hCpos.le
    rw [hBcast] at hstep
    have hsimp : (C : ℚ) * ((18 : ℚ) * (N : ℚ) / (36 * (C : ℚ))) = (N : ℚ) / 2 := by
      field_simp
      ring
    rw [hsimp] at hstep
    push_cast
    linarith [show (0 : ℚ) ≤ (N : ℚ) by positivity]
  exact_mod_cast hmul_rat

private lemma fac_le_of_not_sq_dvd {t p : ℕ} (ht : t ≠ 0) (hp : p.Prime)
    (hnsq : ¬ p ^ 2 ∣ t) (hcb : p ∣ t.centralBinom) :
    t.factorization p ≤ t.centralBinom.factorization p := by
  have ht1 : t.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ t.factorization p := by omega
    exact hnsq ((hp.pow_dvd_iff_le_factorization ht).mpr h2)
  have hcb1 : 1 ≤ t.centralBinom.factorization p :=
    hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero t) hcb
  omega

def H1 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
    2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
        N < p ^ 3 → p ∣ t → p ∣ t.centralBinom)).card

def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 4 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
        N < p ^ k → p ∣ t → p ∣ t.centralBinom)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2.H2 := by
  intro h1 h2
  obtain ⟨C1, hC1_2, hC1⟩ := h1
  obtain ⟨C2, hC2_2, hC2⟩ := h2
  let C := max C1 C2
  have hC2' : 2 ≤ C := le_trans hC1_2 (le_max_left C1 C2)
  refine ⟨C, hC2', ?_⟩
  intro k hk L
  have hstep : ∃ N ≥ max L ((36 * C) ^ k),
      2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
        ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
          N < p ^ k → p ∣ t → p ∣ t.centralBinom)).card := by
    by_cases hk3 : k = 3
    · subst hk3
      obtain ⟨N, hNge, hNgood⟩ := hC1 (max L ((36 * C) ^ 3))
      refine ⟨N, hNge, ?_⟩
      have hC1le : C1 ≤ C := le_max_left C1 C2
      refine lt_of_lt_of_le hNgood (Nat.mul_le_mul hC1le (card_le_card ?_))
      intro m hm
      simp only [mem_filter] at hm ⊢
      refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
      intro t ht p hp hCp hNp hpt
      exact hm.2.2.2 t ht p hp (by omega) hNp hpt
    · have hk4 : 4 ≤ k := by omega
      obtain ⟨N, hNge, hNgood⟩ := hC2 k hk4 (max L ((36 * C) ^ k))
      refine ⟨N, hNge, ?_⟩
      have hC2le : C2 ≤ C := le_max_right C1 C2
      refine lt_of_lt_of_le hNgood (Nat.mul_le_mul hC2le (card_le_card ?_))
      intro m hm
      simp only [mem_filter] at hm ⊢
      refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
      intro t ht p hp hCp hNp hpt
      exact hm.2.2.2 t ht p hp (by omega) hNp hpt
  obtain ⟨N, hNge, hNgood⟩ := hstep
  refine ⟨N, le_trans (le_max_left L ((36 * C) ^ k)) hNge, ?_⟩
  let S := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 36 * C < p →
      N < p ^ k → p ∣ t → p ∣ t.centralBinom)
  let Bad := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∃ t ∈ Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ 36 * C < p ∧ p ^ 2 ∣ t)
  let T := (range N).filter (fun m => 9 ≤ m ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
      N < p ^ k → t.factorization p ≤ t.centralBinom.factorization p)
  have hNpow : (36 * C) ^ k ≤ N := le_trans (le_max_right L ((36 * C) ^ k)) hNge
  have hsub : S \ Bad ⊆ T := by
    intro m hm
    rw [mem_sdiff] at hm
    rcases hm with ⟨hmS, hmBad⟩
    simp only [S, mem_filter] at hmS
    rcases hmS with ⟨hmR, h9, hm9, hdiv⟩
    simp only [T, mem_filter]
    refine ⟨hmR, h9, ?_⟩
    intro t ht p hp hp17 hNpk
    have hCp : 36 * C < p := by
      by_contra hle
      have hle' : p ≤ 36 * C := by omega
      have hpow : p ^ k ≤ (36 * C) ^ k := Nat.pow_le_pow_left hle' k
      omega
    by_cases hpt : p ∣ t
    · have hnsq : ¬ p ^ 2 ∣ t := by
        intro hsq
        apply hmBad
        simp only [Bad, mem_filter]
        exact ⟨hmR, h9, hm9, t, ht, p, hp, hCp, hsq⟩
      have htne : t ≠ 0 := by
        have := (mem_Icc.mp ht).1
        omega
      exact fac_le_of_not_sq_dvd htne hp hnsq (hdiv t ht p hp hCp hNpk hpt)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpt]
      exact Nat.zero_le _
  have hcard1 : S.card ≤ (S \ Bad).card + Bad.card := by
    have hu : S ⊆ (S \ Bad) ∪ Bad := by
      intro x hx
      by_cases hxb : x ∈ Bad
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
    exact le_trans (card_le_card hu) (card_union_le _ _)
  have hcard2 : (S \ Bad).card ≤ T.card := card_le_card hsub
  have hBad : C * Bad.card ≤ N := badSq_card_bound C N hC2'
  have hS : 2 * N < C * S.card := hNgood
  have hmul : C * S.card ≤ C * T.card + C * Bad.card := by
    calc C * S.card ≤ C * (T.card + Bad.card) := Nat.mul_le_mul_left C (by omega)
      _ = C * T.card + C * Bad.card := Nat.mul_add C T.card Bad.card
  change N < C * T.card
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1
