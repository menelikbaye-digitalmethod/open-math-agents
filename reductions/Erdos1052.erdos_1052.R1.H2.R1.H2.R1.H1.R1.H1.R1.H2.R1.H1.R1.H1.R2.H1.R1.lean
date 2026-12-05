import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2 (where
8191, 16381, and 126943 divide n) into simple 126943 (H1) versus kernel 126943 (H2).

When 126943 is simple (¬ 126943^2 | n), 126943 enters the simple-prime set P alongside
{3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381}. By abundancy on P, any additional simple prime
q in P must satisfy (q + 1) * E1 < 2 * q * E2 where E1 = prod_{p in B} (p + 1) and
E2 = prod_{p in B} p, forcing q >= 148213 and doubling the simple-prime exclusion gap from
68378 to 148213.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem prod_B_succ :
    ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ), (p + 1) =
      1131288852775487364220846080 := by
  repeat rw [Finset.prod_insert (by norm_num)]
  rw [Finset.prod_singleton]
  norm_num

theorem prod_B_self :
    ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ), p =
      565648242826537555134227295 := by
  repeat rw [Finset.prod_insert (by norm_num)]
  rw [Finset.prod_singleton]
  norm_num

theorem abund_contradict_148213 {q : ℕ} (hq : q < 148213)
    (h : (q + 1) * 1131288852775487364220846080 < 2 * (q * 565648242826537555134227295)) :
    False := by
  omega

theorem simple_gap_148213 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n)
    (h64 : 64 ≤ padicValNat 2 n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (h126 : 126943 ∣ n)
    (hn126sq : ¬ 126943 ^ 2 ∣ n) :
    ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
        q = 3967 ∨ q = 8191 ∨ q = 16381 ∨ q = 126943 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h64)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  obtain ⟨K, K', P, hP, hK, hKK1, _, E, hmem⟩ := setup7 hn hS h2
  have hmem_simp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → ¬ p ^ 2 ∣ n → p ∈ P :=
    fun p hp hp2 hpn hpsq =>
      (hmem p).mpr ⟨hp, hp2, hpn, fun hpS => hpsq ((hS p).mp hpS).2.2⟩
  have hmem_lt : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p < 25000 → p ∈ P :=
    fun p hp hp2 hpn hlt =>
      (hmem p).mpr ⟨hp, hp2, hpn, fun hpS => absurd (hge p hpS) (not_le.mpr hlt)⟩
  have m3 : 3 ∈ P := hmem_lt 3 (by norm_num) (by norm_num) h3 (by norm_num)
  have m5 : 5 ∈ P := hmem_lt 5 (by norm_num) (by norm_num) h5 (by norm_num)
  have m7 : 7 ∈ P := hmem_lt 7 (by norm_num) (by norm_num) h7 (by norm_num)
  have m19 : 19 ∈ P := hmem_lt 19 (by norm_num) (by norm_num) h19 (by norm_num)
  have m31 : 31 ∈ P := hmem_lt 31 (by norm_num) (by norm_num) h31 (by norm_num)
  have m223 : 223 ∈ P := hmem_lt 223 (by norm_num) (by norm_num) h223 (by norm_num)
  have m607 : 607 ∈ P := hmem_lt 607 (by norm_num) (by norm_num) h607 (by norm_num)
  have m3967 : 3967 ∈ P := hmem_lt 3967 (by norm_num) (by norm_num) h3967 (by norm_num)
  have m8191 : 8191 ∈ P := hmem_lt 8191 (by norm_num) (by norm_num) h8191 (by norm_num)
  have m16381 : 16381 ∈ P := hmem_lt 16381 (by norm_num) (by norm_num) h16381 (by norm_num)
  have m126 : 126943 ∈ P :=
    hmem_simp 126943 (by norm_num) (by norm_num) h126 hn126sq
  intro q hqp hqn hqsq hqlt
  by_cases hq2 : q = 2
  · exact Or.inl hq2
  by_cases hq3 : q = 3
  · exact Or.inr (Or.inl hq3)
  by_cases hq5 : q = 5
  · exact Or.inr (Or.inr (Or.inl hq5))
  by_cases hq7 : q = 7
  · exact Or.inr (Or.inr (Or.inr (Or.inl hq7)))
  by_cases hq19 : q = 19
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq19))))
  by_cases hq31 : q = 31
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq31)))))
  by_cases hq223 : q = 223
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq223))))))
  by_cases hq607 : q = 607
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq607)))))))
  by_cases hq3967 : q = 3967
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq3967))))))))
  by_cases hq8191 : q = 8191
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl hq8191)))))))))
  by_cases hq16381 : q = 16381
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl hq16381))))))))))
  by_cases hq126 : q = 126943
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr hq126))))))))))
  exfalso
  have mq : q ∈ P := hmem_simp q hqp hq2 hqn hqsq
  let B : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943}
  have hqB : q ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    intro hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h
    · exact hq3 h
    · exact hq5 h
    · exact hq7 h
    · exact hq19 h
    · exact hq31 h
    · exact hq223 h
    · exact hq607 h
    · exact hq3967 h
    · exact hq8191 h
    · exact hq16381 h
    · exact hq126 h
  have hsub : insert q B ⊆ P := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mq
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact m223
    · exact m607
    · exact m3967
    · exact m8191
    · exact m16381
    · exact m126
  have hab := S_abund hP (K_pos hNS hK) hKK1 E hsub
  rw [Finset.prod_insert hqB, Finset.prod_insert hqB] at hab
  dsimp only [B] at hab
  rw [prod_B_succ, prod_B_self] at hab
  exact abund_contradict_148213 hqlt hab

/-- Simple 126943 branch with doubled simple-prime exclusion bound q < 148213. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ¬ 126943 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943) →
    padicValNat 2 n ≤ A

/-- Kernel 126943 branch with 126943^2 | n and 126943 in S. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    126943 ^ 2 ∣ n →
    126943 ∈ S →
    padicValNat 2 n ≤ A

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223
      h607 h3967 h64 hlow hup hge h8191 hn7933 h16381 hn19423 h126 hgap => ?_⟩
  by_cases h126sq : 126943 ^ 2 ∣ n
  · have hm126S : 126943 ∈ S := (hS 126943).mpr ⟨by norm_num, by norm_num, h126sq⟩
    exact le_trans (hA2 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223
      h607 h3967 h64 hlow hup hge h8191 hn7933 h16381 hn19423 h126 hgap h126sq hm126S)
      (le_max_right A1 A2)
  · have hgap2 := simple_gap_148213 h hS hadm1 h3 h5 h7 h19 h31 h223 h607 h3967 h64 hge
      h8191 h16381 h126 h126sq
    exact le_trans (hA1 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223
      h607 h3967 h64 hlow hup hge h8191 hn7933 h16381 hn19423 h126 hgap h126sq hgap2)
      (le_max_left A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1
