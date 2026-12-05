import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R1.H2.R1.H1`

We prove the 2-adic valuation density-zero lifting theorem:
1. By strong induction, every positive integer factors as `n = 2 ^ k * m` with `Odd m` and
   `0 < m`; repeated halving gives `P (2 ^ k * m) → P m`.
2. Given `d > 0`, set `K := 4 * d`, so `4 * d ≤ 2 ^ K` (using `k < 2 ^ k`).
3. Apply the odd density-zero hypothesis at `2 * K * d` to get `N`. For any `X ≥ N` and any
   `S ⊆ [1, X)` satisfying `P`, split `S` into:
   - `S_div`: multiples of `2 ^ K` in `S`, which lie in the image of `Finset.range (X / 2 ^ K)`
     under `q ↦ 2 ^ K * (q + 1)`, so `S_div.card ≤ X / 2 ^ K` and `4 * d * S_div.card ≤ X`.
   - Elements `n = 2 ^ k * m` with `k < K` and `m ∈ S_odd := (Finset.range X).filter (Odd ∧ P)`,
     giving at most `K * S_odd.card` elements, with `2 * K * d * S_odd.card < X`.
4. Combining both bounds yields `2 * (d * S.card) < 2 * X`, hence `d * S.card < X`.
-/

private lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, Odd m ∧ 2 ^ k * m = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · obtain ⟨r, hr⟩ := he
      have hr_pos : 0 < r := by omega
      have hr_lt : r < n := by omega
      obtain ⟨k, m, hm, hkm⟩ := ih r hr_lt hr_pos
      refine ⟨k + 1, m, hm, ?_⟩
      calc 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
        _ = 2 * r := by rw [hkm]
        _ = n := by omega
    · refine ⟨0, n, ?_, by simp⟩
      rw [Nat.odd_iff]
      have hne : n % 2 ≠ 0 := fun h => he ⟨n / 2, by omega⟩
      omega

private lemma lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro P hhalf hodd d hd
  have hpow : ∀ k m : ℕ, 0 < m → P (2 ^ k * m) → P m := by
    intro k
    induction k with
    | zero =>
      intro m _ hpm
      rw [pow_zero, one_mul] at hpm
      exact hpm
    | succ k ih =>
      intro m hm hpm
      have h2m : P (2 * m) := by
        apply ih (2 * m) (by omega)
        have heq : 2 ^ k * (2 * m) = 2 ^ (k + 1) * m := by ring
        rw [heq]
        exact hpm
      exact hhalf m hm h2m
  let K : ℕ := 4 * d
  have hKpos : 0 < K := by omega
  have hKpow : 4 * d ≤ 2 ^ K := le_of_lt (lt_two_pow K)
  obtain ⟨N, hN⟩ := hodd (2 * K * d) (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hKpos) hd)
  refine ⟨N, fun X hX S hS => ?_⟩
  let S_div : Finset ℕ := S.filter (fun n => 2 ^ K ∣ n)
  let S_odd : Finset ℕ := (Finset.range X).filter (fun m => Odd m ∧ P m)
  have hdiv_sub : S_div ⊆ (Finset.range (X / 2 ^ K)).image (fun q => 2 ^ K * (q + 1)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnX, hn0, _⟩ := hS n hn.1
    obtain ⟨r, hr⟩ := hn.2
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr
      omega
    have hr_le : r ≤ X / 2 ^ K := by
      rw [Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) K)]
      rw [mul_comm r (2 ^ K)]
      omega
    refine Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hreq : r - 1 + 1 = r := by omega
    rw [hreq, hr]
  have hdiv_card : S_div.card ≤ X / 2 ^ K :=
    (Finset.card_le_card hdiv_sub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hS_sub :
      S ⊆ S_div ∪ (Finset.range K).biUnion (fun k => S_odd.image (fun m => 2 ^ k * m)) := by
    intro n hn
    obtain ⟨hnX, hn0, hnP⟩ := hS n hn
    by_cases hdiv : 2 ^ K ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hdiv⟩)
    · refine Finset.mem_union_right _ ?_
      obtain ⟨k, m, hm_odd, hkm⟩ := exists_two_pow_mul_odd n hn0
      have hkK : k < K := by
        by_contra hge
        have hKk : K ≤ k := by omega
        exact hdiv (dvd_trans (Nat.pow_dvd_pow 2 hKk) ⟨m, hkm.symm⟩)
      have hm0 : 0 < m := by
        by_contra h0
        have hm_zero : m = 0 := by omega
        rw [hm_zero, mul_zero] at hkm
        omega
      have hmX : m < X := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        calc m = 1 * m := (one_mul m).symm
          _ ≤ 2 ^ k * m := Nat.mul_le_mul_right m h1
          _ = n := hkm
          _ < X := hnX
      have hmP : P m := hpow k m hm0 (by rw [hkm]; exact hnP)
      have hm_mem : m ∈ S_odd := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmX, hm_odd, hmP⟩
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hkK, Finset.mem_image.mpr ⟨m, hm_mem, hkm⟩⟩
  have hbi_card :
      ((Finset.range K).biUnion (fun k => S_odd.image (fun m => 2 ^ k * m))).card ≤
        K * S_odd.card := by
    calc ((Finset.range K).biUnion (fun k => S_odd.image (fun m => 2 ^ k * m))).card
        ≤ ∑ k ∈ Finset.range K, (S_odd.image (fun m => 2 ^ k * m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range K, S_odd.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = K * S_odd.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hS_card : S.card ≤ S_div.card + K * S_odd.card :=
    (Finset.card_le_card hS_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi_card _))
  have hodd_bound : 2 * K * d * S_odd.card < X := by
    apply hN X hX S_odd
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  have hdiv_bound : 4 * d * S_div.card ≤ X := by
    calc 4 * d * S_div.card
        ≤ 4 * d * (X / 2 ^ K) := Nat.mul_le_mul_left (4 * d) hdiv_card
      _ ≤ 2 ^ K * (X / 2 ^ K) := Nat.mul_le_mul_right (X / 2 ^ K) hKpow
      _ ≤ X := Nat.mul_div_le X (2 ^ K)
  have hdiv2 : 2 * (d * S_div.card) ≤ X := by
    have h4 : 4 * d * S_div.card = 2 * (2 * (d * S_div.card)) := by ring
    omega
  have hmul : 2 * (d * S.card) ≤ 2 * (d * S_div.card) + 2 * K * d * S_odd.card := by
    have h1 : 2 * (d * S.card) ≤ 2 * (d * (S_div.card + K * S_odd.card)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hS_card)
    have h2 : 2 * (d * (S_div.card + K * S_odd.card)) =
        2 * (d * S_div.card) + 2 * K * d * S_odd.card := by ring
    omega
  omega
