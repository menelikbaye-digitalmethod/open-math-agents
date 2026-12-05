import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H1.R3.H1.R1.H1`

We prove that a dyadic odd-integer density bound `(c, k₀)` yields `X ≤ 2 * c * |{n < X | reaches1 n}|`
for all `X ≥ 2 ^ (k₀ + 2)`:
1. Halving closure: if `m` reaches `1` in `t` steps, then `2 * m` reaches `1` in `t + 1` steps.
2. Writing `Nat.log 2 X = r + 2` (`k₀ ≤ r`), `Finset.range X` contains three pairwise-disjoint sets
   of convergent integers: odd convergent integers in `[2^(r+1), 2^(r+2))`, odd convergent integers
   in `[2^r, 2^(r+1))`, and the doubled (even) images of the latter in `[2^(r+1), 2^(r+2))`.
   Their combined cardinality is at least `2^(r+2) / c`, yielding `X < 2^(r+3) ≤ 2 * c * card`.
-/

private lemma reaches_one_two_mul {m : ℕ}
    (hm : ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1) :
    ∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * m) = 1 := by
  obtain ⟨t, ht⟩ := hm
  refine ⟨t + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have hstep : CollatzConjecture.collatzStep (2 * m) = m := by
    simp only [CollatzConjecture.collatzStep, if_pos (even_two_mul m)]
    omega
  rw [hstep]
  exact ht

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R1.H1 := by
  intro c k₀ _ hdyad X hX
  classical
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity : 0 < 2 ^ (k₀ + 2)) hX
  let m : ℕ := Nat.log 2 X
  have hm_ge : k₀ + 2 ≤ m := by
    have hlog := Nat.log_mono_right (b := 2) hX
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at hlog
  have hlo : 2 ^ m ≤ X := Nat.pow_log_le_self 2 hX_pos.ne'
  have hhi : X < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
  have hr_ge : k₀ ≤ r := by omega
  have hr1_ge : k₀ ≤ r + 1 := by omega
  let S : Finset ℕ := (Finset.range X).filter
    (fun n => ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
  let A : Finset ℕ := (Finset.Ico (2 ^ (r + 1)) (2 ^ (r + 2))).filter
    (fun n => Odd n ∧ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
  let B : Finset ℕ := (Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter
    (fun n => Odd n ∧ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
  let C : Finset ℕ := B.image (fun n => 2 * n)
  have hA_card : ({n : ℕ | 2 ^ (r + 1) ≤ n ∧ n < 2 ^ (r + 2) ∧ Odd n ∧
      ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard = A.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hB_card : ({n : ℕ | 2 ^ r ≤ n ∧ n < 2 ^ (r + 1) ∧ Odd n ∧
      ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard = B.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hS_card : ({n : ℕ | n < X ∧
      ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1} : Set ℕ).ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact Iff.rfl
  have hA_bound : 2 ^ (r + 1) ≤ c * A.card := by
    rw [← hA_card]
    exact hdyad (r + 1) hr1_ge
  have hB_bound : 2 ^ r ≤ c * B.card := by
    rw [← hB_card]
    exact hdyad r hr_ge
  have hC_card : C.card = B.card :=
    Finset.card_image_of_injective B (fun a b hab => by omega)
  have hA_sub : A ⊆ S := by
    intro n hn
    simp only [A, Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le hn.1.2 (hr ▸ hlo), hn.2.2⟩
  have hB_sub : B ⊆ S := by
    intro n hn
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hpow : 2 ^ (r + 1) ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨lt_of_lt_of_le hn.1.2 (hpow.trans (hr ▸ hlo)), hn.2.2⟩
  have hC_sub : C ⊆ S := by
    intro n hn
    simp only [C, Finset.mem_image] at hn
    obtain ⟨b, hbB, rfl⟩ := hn
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hbB
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hlt : 2 * b < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
      omega
    exact ⟨lt_of_lt_of_le hlt (hr ▸ hlo), reaches_one_two_mul hbB.2.2⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro n hnA hnB
    simp only [A, B, Finset.mem_filter, Finset.mem_Ico] at hnA hnB
    omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro n hnA hnC
    simp only [A, Finset.mem_filter] at hnA
    simp only [C, Finset.mem_image] at hnC
    obtain ⟨b, _, rfl⟩ := hnC
    exact (Nat.not_odd_iff_even.mpr (even_two_mul b)) hnA.2.1
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro n hnB hnC
    simp only [B, Finset.mem_filter] at hnB
    simp only [C, Finset.mem_image] at hnC
    obtain ⟨b, _, rfl⟩ := hnC
    exact (Nat.not_odd_iff_even.mpr (even_two_mul b)) hnB.2.1
  have hsub : A ∪ B ∪ C ⊆ S :=
    Finset.union_subset (Finset.union_subset hA_sub hB_sub) hC_sub
  have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hcard_sum : A.card + B.card + C.card ≤ S.card := by
    calc A.card + B.card + C.card
        = (A ∪ B).card + C.card := by rw [Finset.card_union_of_disjoint hAB]
      _ = (A ∪ B ∪ C).card := (Finset.card_union_of_disjoint hdisj_AB_C).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have h2m : 2 ^ (r + 2) ≤ c * S.card := by
    have hpow_eq : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ r + 2 ^ r := by ring
    calc 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ r + 2 ^ r := hpow_eq
      _ ≤ c * A.card + c * B.card + c * B.card := by omega
      _ = c * (A.card + B.card + C.card) := by rw [hC_card]; ring
      _ ≤ c * S.card := Nat.mul_le_mul_left c hcard_sum
  rw [hS_card]
  have hX_lt : X < 2 * 2 ^ (r + 2) := by
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ (r + 2) := by rw [hr]; ring
    rw [← h1]
    exact hhi
  calc X ≤ 2 * 2 ^ (r + 2) := Nat.le_of_lt hX_lt
    _ ≤ 2 * (c * S.card) := Nat.mul_le_mul_left 2 h2m
    _ = 2 * c * S.card := by ring
