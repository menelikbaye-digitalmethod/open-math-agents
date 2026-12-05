import OMAReductions.R_Erdos263_erdos_263_parts_i_R1

namespace OMAErdos263H1

open Filter
open scoped Topology

theorem pow_bound (M n : ℕ) : 2 ^ M + n ≤ 2 ^ (n + M) := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

theorem term_bound (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (M : ℕ)
    (ht : ∀ n : ℕ, M ≤ n → 2 ^ 2 ^ n ≤ 2 * b n) (n : ℕ) :
    1 / (b (n + M) : ℝ) ≤ 2 / (2 : ℝ) ^ 2 ^ M * (1 / 2) ^ n := by
  have hbn : (0 : ℝ) < b (n + M) := by exact_mod_cast hb _
  have hnat : 2 ^ 2 ^ M * 2 ^ n ≤ 2 * b (n + M) := by
    rw [← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (pow_bound M n)) (ht _ (by omega))
  have hR : (2 : ℝ) ^ 2 ^ M * 2 ^ n ≤ 2 * b (n + M) := by exact_mod_cast hnat
  have hA : (0 : ℝ) < 2 ^ 2 ^ M := by positivity
  have e : (2 : ℝ) / 2 ^ 2 ^ M * (1 / 2) ^ n = 2 / (2 ^ 2 ^ M * 2 ^ n) := by
    rw [one_div_pow]; field_simp
  rw [e, div_le_div_iff₀ hbn (by positivity)]
  linarith

theorem main_H1 : OMA.R_Erdos263_erdos_263_parts_i_R1.H1 := by
  intro hyp
  refine ⟨fun n => by positivity, ?_, ?_⟩
  · intro m n hmn
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hmn)
  · rintro b ⟨hb, ht⟩
    have sand : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        k * 2 ^ 2 ^ n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * 2 ^ 2 ^ n := by
      intro k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hlo : (k : ℝ) / (k + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hhi : (1 : ℝ) < (k + 1) / k := by rw [one_lt_div hk']; linarith
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht (Ioo_mem_nhds hlo hhi))
      refine ⟨N, fun n hn => ?_⟩
      have hmem := hN n hn
      simp only [Set.mem_Ioo] at hmem
      obtain ⟨h1, h2⟩ := hmem
      have hbn : (0 : ℝ) < b n := by exact_mod_cast hb n
      push_cast at h1 h2
      have e1 := (div_lt_div_iff₀ (by positivity) hbn).mp h1
      have e2 := (div_lt_div_iff₀ hbn hk').mp h2
      constructor
      · have : ((k * 2 ^ 2 ^ n : ℕ) : ℝ) ≤ (((k + 1) * b n : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      · have : ((k * b n : ℕ) : ℝ) ≤ (((k + 1) * 2 ^ 2 ^ n : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
    have fpos : ∀ n, (0 : ℝ) < 1 / (b n : ℝ) := fun n => by
      have : (0 : ℝ) < b n := by exact_mod_cast hb n
      positivity
    obtain ⟨M0, ht0, -⟩ := hyp b hb sand 0 1 le_rfl
    have hsum : Summable (fun n => 1 / (b n : ℝ)) := by
      rw [← summable_nat_add_iff M0]
      exact Summable.of_nonneg_of_le (fun n => (fpos _).le) (term_bound b hb M0 ht0)
        (summable_geometric_two.mul_left _)
    have Spos : (0 : ℝ) < ∑' n, 1 / (b n : ℝ) := hsum.tsum_pos (fun n => (fpos n).le) 0 (fpos 0)
    rintro ⟨r, hr⟩
    have hr0 : 0 ≤ r := by
      have : (0 : ℝ) ≤ r := by rw [hr]; exact Spos.le
      exact_mod_cast this
    have hp : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)
    have e : ((r.num.toNat : ℕ) : ℚ) / ((r.den : ℕ) : ℚ) = r := by
      rw [show ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) by exact_mod_cast hp]
      exact Rat.num_div_den r
    obtain ⟨M, htM, hdich⟩ := hyp b hb sand r.num.toNat r.den r.den_pos
    rw [e] at hdich
    have hsplit := hsum.sum_add_tsum_nat_add M
    have hTsum : Summable (fun n => 1 / (b (n + M) : ℝ)) := (summable_nat_add_iff M).mpr hsum
    have Tpos : (0 : ℝ) < ∑' n, 1 / (b (n + M) : ℝ) :=
      hTsum.tsum_pos (fun n => (fpos _).le) 0 (fpos _)
    have Tle : ∑' n, 1 / (b (n + M) : ℝ) ≤ 4 / (2 : ℝ) ^ 2 ^ M := by
      calc ∑' n, 1 / (b (n + M) : ℝ) ≤ ∑' n : ℕ, 2 / (2 : ℝ) ^ 2 ^ M * (1 / 2) ^ n :=
            hTsum.tsum_le_tsum (term_bound b hb M htM) (summable_geometric_two.mul_left _)
        _ = 4 / (2 : ℝ) ^ 2 ^ M := by
            rw [tsum_mul_left, tsum_geometric_two]; ring
    rcases hdich with h | h
    · have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h'
      linarith
    · have h' := (Rat.cast_lt (K := ℝ)).mpr h
      push_cast at h'
      linarith

end OMAErdos263H1

theorem OMA.solution : OMA.R_Erdos263_erdos_263_parts_i_R1.H1 := OMAErdos263H1.main_H1
