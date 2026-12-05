import OMAReductions.R_OeisA38771_conjecture1_R2
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R2.H1 := by
  intro h2 P S
  obtain ⟨hev, hf1, hf2⟩ := h2
  have hq : ∀ n, (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) ^ 2 := fun n =>
    pow_pos (by exact_mod_cast (Nat.prime_nth_prime n).pos) 2
  have lo : ∀ c d n : ℕ, 0 < d → c * Nat.nth Nat.Prime n ^ 2 ≤ d * OeisA38771.a n →
      (c : ℝ) / d ≤ S n := by
    intro c d n hd h
    have hR : (c : ℝ) * (Nat.nth Nat.Prime n : ℝ) ^ 2 ≤ (d : ℝ) * (OeisA38771.a n : ℝ) := by
      exact_mod_cast h
    show (c : ℝ) / d ≤ (OeisA38771.a n : ℝ) / (Nat.nth Nat.Prime n : ℝ) ^ 2
    rw [div_le_div_iff₀ (by exact_mod_cast hd) (hq n)]
    linarith
  have hi : ∀ c d n : ℕ, 0 < d → d * OeisA38771.a n ≤ c * Nat.nth Nat.Prime n ^ 2 →
      S n ≤ (c : ℝ) / d := by
    intro c d n hd h
    have hR : (d : ℝ) * (OeisA38771.a n : ℝ) ≤ (c : ℝ) * (Nat.nth Nat.Prime n : ℝ) ^ 2 := by
      exact_mod_cast h
    show (OeisA38771.a n : ℝ) / (Nat.nth Nat.Prime n : ℝ) ^ 2 ≤ (c : ℝ) / d
    rw [div_le_div_iff₀ (hq n) (by exact_mod_cast hd)]
    linarith
  have hS0 : ∀ n, 0 ≤ S n := fun n => div_nonneg (Nat.cast_nonneg _) (hq n).le
  have hS3 : ∀ᶠ n in atTop, S n ≤ 3 := by
    obtain ⟨N, hN⟩ := hev 1 one_pos
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have h3 := hi 3 1 n one_pos (by simpa using (hN n hn).2)
    simpa using h3
  have hBb : IsBoundedUnder (· ≥ ·) atTop S :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall hS0)
  have hBa : IsBoundedUnder (· ≤ ·) atTop S := isBoundedUnder_of_eventually_le hS3
  have hCg : IsCoboundedUnder (· ≥ ·) atTop S := hBa.isCoboundedUnder_ge
  have hCl : IsCoboundedUnder (· ≤ ·) atTop S := hBb.isCoboundedUnder_le
  have L1 : ∀ k : ℕ, 0 < k → (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ liminf S atTop := by
    intro k hk
    obtain ⟨N, hN⟩ := hev k hk
    exact le_liminf_of_le hCg
      (eventually_atTop.2 ⟨N, fun n hn => lo k (k + 1) n (Nat.succ_pos k) (hN n hn).1⟩)
  have L2 : ∀ k : ℕ, 0 < k → liminf S atTop ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro k hk
    refine liminf_le_of_frequently_le (frequently_atTop.2 fun N => ?_) hBb
    obtain ⟨n, hn, h⟩ := hf1 k hk N
    exact ⟨n, hn, hi (k + 1) k n hk h⟩
  have U1 : ∀ k : ℕ, 0 < k → ((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ limsup S atTop := by
    intro k hk
    refine le_limsup_of_frequently_le (frequently_atTop.2 fun N => ?_) hBa
    obtain ⟨n, hn, h⟩ := hf2 k hk N
    exact ⟨n, hn, lo (2 * k + 1) (k + 1) n (Nat.succ_pos k) h⟩
  have U2 : ∀ k : ℕ, 0 < k → limsup S atTop ≤ ((2 * k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro k hk
    obtain ⟨N, hN⟩ := hev k hk
    exact limsup_le_of_le hCl
      (eventually_atTop.2 ⟨N, fun n hn => hi (2 * k + 1) k n hk (hN n hn).2⟩)
  have kpos : ∀ (t : ℝ) (k : ℕ), 0 < t → 1 / t < k → 0 < k := fun t k ht hk =>
    Nat.cast_pos.mp (lt_trans (by positivity) hk)
  constructor
  · apply le_antisymm
    · by_contra h
      push_neg at h
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (liminf S atTop - 1))
      have hk0 := kpos _ k (sub_pos.2 h) hk
      have h2 := L2 k hk0
      push_cast at h2
      rw [le_div_iff₀ (by exact_mod_cast hk0)] at h2
      rw [div_lt_iff₀ (sub_pos.2 h)] at hk
      nlinarith
    · by_contra h
      push_neg at h
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - liminf S atTop))
      have hk0 := kpos _ k (sub_pos.2 h) hk
      have h1 := L1 k hk0
      push_cast at h1
      rw [div_le_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (sub_pos.2 h)] at hk
      nlinarith
  · apply le_antisymm
    · by_contra h
      push_neg at h
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (limsup S atTop - 2))
      have hk0 := kpos _ k (sub_pos.2 h) hk
      have h2 := U2 k hk0
      push_cast at h2
      rw [le_div_iff₀ (by exact_mod_cast hk0)] at h2
      rw [div_lt_iff₀ (sub_pos.2 h)] at hk
      nlinarith
    · by_contra h
      push_neg at h
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 - limsup S atTop))
      have hk0 := kpos _ k (sub_pos.2 h) hk
      have h1 := U1 k hk0
      push_cast at h1
      rw [div_le_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (sub_pos.2 h)] at hk
      nlinarith
