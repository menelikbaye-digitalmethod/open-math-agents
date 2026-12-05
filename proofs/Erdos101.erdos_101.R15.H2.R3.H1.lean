import OMAReductions.R_Erdos101_erdos_101_R15_H2_R3

/-! Shorter proof of dyadic bucketing for high-degree points. -/
-- Credit: @Cameron-Lyons

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R15_H2_R3.H1 := by
  intro η hη
  let K : ℕ := Nat.ceil (1 / (6 * η)) + 1
  let ρ : ℝ := min (2 * η) (6 * η / K)
  have hKp : (0 : ℝ) < K := by positivity
  refine ⟨ρ, lt_min (by positivity) (by positivity), 1, fun S Q hN hQ hstar hsum => ?_⟩
  let deg (p : ℝ²) : ℕ := (Q.filter fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2).card
  have hSp : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  let D0 : ℕ := Nat.ceil (2 * η * S.card)
  have hD0 : 2 * η * S.card ≤ D0 := Nat.le_ceil _
  have hD0p : 0 < D0 := Nat.ceil_pos.mpr (by positivity)
  let H := S.filter fun p => 2 * η * S.card ≤ (deg p : ℝ)
  have hL : ∑ p ∈ S.filter (fun p => ¬ 2 * η * S.card ≤ (deg p : ℝ)), (deg p : ℝ) ≤ 2 * η * S.card ^ 2 := by
    have h1 : _ ≤ ∑ _ ∈ S.filter (fun p => ¬ 2 * η * S.card ≤ (deg p : ℝ)), 2 * η * S.card :=
      sum_le_sum fun p hp => le_of_not_ge (mem_filter.mp hp).2
    have h2 : ((S.filter fun p => ¬ 2 * η * S.card ≤ (deg p : ℝ)).card : ℝ) ≤ S.card := by
      exact_mod_cast card_le_card (filter_subset _ _)
    rw [sum_const, nsmul_eq_mul] at h1; nlinarith [mul_pos hη hSp]
  have hHsum : 3 * ∑ p ∈ H, (deg p : ℝ) ≤ H.card * (S.card : ℝ) := by
    rw [mul_sum]
    exact (sum_le_sum fun p hp => show 3 * (deg p : ℝ) ≤ S.card by exact_mod_cast hstar p (mem_filter.mp hp).1).trans
      (by rw [sum_const, nsmul_eq_mul])
  have hsumR : ∑ p ∈ S, (deg p : ℝ) = 4 * Q.card := by exact_mod_cast hsum
  have hsp := sum_filter_add_sum_filter_not S (fun p => 2 * η * S.card ≤ (deg p : ℝ)) (fun p => (deg p : ℝ))
  have hHc : 6 * η * S.card ≤ H.card := le_of_mul_le_mul_right (by nlinarith) hSp
  have hKlt : S.card < 3 * (2 ^ K * D0) := by
    have h1 : 1 / (6 * η) < (2 ^ K : ℝ) :=
      ((Nat.le_ceil _).trans_lt (show (Nat.ceil (1 / (6 * η)) : ℝ) < K by push_cast [K]; linarith)).trans
        (by exact_mod_cast Nat.lt_two_pow_self (n := K))
    have h2 : (1 : ℝ) < (2 ^ K : ℝ) * (6 * η) := (div_lt_iff₀ (by positivity)).mp h1
    exact_mod_cast (show (S.card : ℝ) < 3 * ((2 ^ K : ℝ) * D0) by nlinarith [show (0 : ℝ) ≤ 2 ^ K by positivity])
  let B (j : Fin K) : Finset ℝ² := H.filter fun p => 2 ^ (j : ℕ) * D0 ≤ deg p ∧ deg p < 2 ^ ((j : ℕ) + 1) * D0
  have hcov : H ⊆ univ.biUnion B := fun p hp => by
    have hge : D0 ≤ deg p := Nat.ceil_le.mpr (mem_filter.mp hp).2
    have hlt : deg p < 2 ^ K * D0 := by have : 3 * deg p ≤ S.card := hstar p (mem_filter.mp hp).1; omega
    let q := deg p / D0; let j := Nat.log 2 q
    have hlo : 2 ^ j * D0 ≤ deg p :=
      (Nat.mul_le_mul_right D0 (Nat.pow_log_le_self 2 (Nat.div_pos hge hD0p).ne')).trans (Nat.div_mul_le_self _ _)
    have hhi : deg p < 2 ^ (j + 1) * D0 :=
      lt_of_lt_of_le (by have := Nat.div_add_mod (deg p) D0; have := Nat.mod_lt (deg p) hD0p; dsimp [q]; nlinarith)
        (Nat.mul_le_mul_right D0 (Nat.lt_pow_succ_log_self (by decide) q))
    have hjK : j < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
      by_contra h; have := Nat.mul_le_mul_right D0 (not_lt.mp h); omega)
    exact mem_biUnion.mpr ⟨⟨j, hjK⟩, mem_univ _, mem_filter.mpr ⟨hp, hlo, hhi⟩⟩
  have hsumB : (H.card : ℝ) ≤ ∑ j : Fin K, ((B j).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  have ⟨j, hj⟩ : ∃ j : Fin K, (H.card : ℝ) / K ≤ (B j).card := by
    by_contra h; push Not at h
    have := sum_lt_sum_of_nonempty (⟨⟨0, Nat.succ_pos _⟩, mem_univ _⟩) fun j _ => h j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKp.ne'] at this; linarith
  refine ⟨B j, 2 ^ (j : ℕ) * D0, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_, ?_, ?_⟩
  · have : (6 * η / K) * S.card ≤ H.card / K := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hHc hKp.le
    nlinarith [min_le_right (2 * η) (6 * η / K)]
  · have : (1 : ℝ) ≤ 2 ^ (j : ℕ) := by exact_mod_cast Nat.one_le_two_pow (n := (j : ℕ))
    push_cast; nlinarith [min_le_left (2 * η) (6 * η / K)]
  · have hpos : 0 < (B j).card := Nat.cast_pos.mp ((div_pos (by nlinarith) hKp).trans_le hj)
    obtain ⟨p0, hp0⟩ := card_pos.mp hpos
    exact (Nat.mul_le_mul_left 3 (mem_filter.mp hp0).2.1).trans (hstar p0 (mem_filter.mp (mem_filter.mp hp0).1).1)
  · intro p hp; obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hp
    exact ⟨hlo, by change deg p < 2 * (2 ^ (j : ℕ) * D0); rw [pow_succ', mul_assoc] at hhi; exact hhi⟩
