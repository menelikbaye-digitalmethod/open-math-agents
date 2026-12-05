import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1
import Mathlib

open Filter Finset

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_ii_R1.H1 := by
  intro h a ha1 ha hfree
  classical
  set S : ℕ → ℕ := fun n => ∑ l ∈ Finset.range n, a l with hSdef
  have hSsucc : ∀ n, S (n + 1) = S n + a n := fun n => by simp [S, Finset.sum_range_succ]
  have hdiff : ∀ n, S (n + 1) - S n = a n := fun n => by rw [hSsucc]; omega
  have hS0 : S 0 = 0 := by simp [S]
  have hSlt : ∀ n, S n < S (n + 1) := fun n => by rw [hSsucc]; have := ha1 n; omega
  have hconv : ∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1) := fun n => by
    rw [hdiff, show n + 2 = (n + 1) + 1 by ring, hdiff]; exact ha (Nat.lt_succ_self n)
  have hchord : ∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k := by
    intro i j k hjk hki heq
    have hsplit : S k = S j + ∑ l ∈ Finset.Ico j k, a l := by
      simp only [S]; rw [Finset.sum_range_add_sum_Ico _ hjk.le]
    have hIco : Finset.Ico j k = Finset.Icc j (k - 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    apply hfree i j (k - 1) (by omega) (by omega)
    rw [← hIco]
    rw [hSsucc, hsplit] at heq
    omega
  have hai : ∀ i, i + 1 ≤ a i := by
    intro i
    induction i with
    | zero => exact ha1 0
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha (Nat.lt_succ_self n)))
  unfold Set.HasLogDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (ε * Real.log 2))
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  obtain ⟨N₀, hN₀⟩ := h S hS0 hSlt hconv hchord m hm1
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hb := hN₀ n hn0
  -- rewrite the hypothesis' sum through `a`
  have hfilt : ((Finset.range (n + 1)).filter (fun i => S (i + 1) - S i ≤ n)) =
      (Finset.range (n + 1)).filter (fun i => a i ≤ n) := by
    ext i; simp [hdiff]
  rw [hfilt] at hb
  simp only [hdiff] at hb
  -- the log-density sum equals the sum over indices
  have himg : ((Finset.range (n + 1)).filter (fun i => a i ≤ n)).image a =
      (Finset.Iic n).filter (fun k => k ∈ Set.range a) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Iic, Set.mem_range]
    constructor
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact ⟨hi, i, rfl⟩
    · rintro ⟨hk, i, rfl⟩; exact ⟨i, ⟨by have := hai i; omega, hk⟩, rfl⟩
  have hsum : (∑ k ∈ (Finset.Iic n).filter (fun k => k ∈ Set.range a), (k : ℝ)⁻¹) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n), ((a i : ℝ))⁻¹ := by
    rw [← himg, Finset.sum_image (fun x _ y _ hxy => ha.injective hxy)]
  have hbR : (m : ℝ) * (∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n), ((a i : ℝ))⁻¹)
      ≤ (Nat.log 2 n : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at this
    simpa [one_div] using this
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hnl : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ n := by exact_mod_cast h
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow] at this
  set T := ∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n), ((a i : ℝ))⁻¹
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => by positivity)
  rw [Real.dist_eq, sub_zero]
  have hexpr : (∑ k ∈ (Finset.Iic n).filter (fun k => k ∈ Set.range a), ((k : ℝ)⁻¹ / Real.log n))
      = T / Real.log n := by
    rw [← Finset.sum_div, hsum]
  rw [hexpr, abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ hlogn]
  -- m T ≤ log2 n ≤ log n / log 2,  and  1/(m log 2) < ε
  have hmT : (m : ℝ) * T * Real.log 2 ≤ Real.log n := by nlinarith
  have hme : 2 < (m : ℝ) * (ε * Real.log 2) := by
    rw [div_lt_iff₀ (by positivity)] at hm; linarith
  nlinarith
