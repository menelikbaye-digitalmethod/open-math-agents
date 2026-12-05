import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R5.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R5.H3.R2
-- Credit: @futurum-dev

/-! With a = (p + 1) / 2 we have 4 a <= 3 p, so a^r / p^r <= (3/4)^r. Choose r with
2 D |P| 3^r <= 4^r: then 2 D times the main terms is at most T. The square-root term and the
rounding terms are at most T / (4 D) each once T >= 16 D^2 M + 4 D (1 + c). -/

theorem geom_three_four : ∀ r : ℕ, (r + 3) * 3 ^ r ≤ 3 * 4 ^ r := by
  intro r
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ, pow_succ]
    nlinarith [ih, Nat.zero_le (r * 3 ^ r)]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2.H1 := by
  intro P M D hP
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * D * P.card := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, K * 3 ^ r ≤ 4 ^ r := by
    refine ⟨3 * K, ?_⟩
    have h := geom_three_four (3 * K)
    nlinarith [h, Nat.zero_le (3 ^ (3 * K))]
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ p ∈ P, ((p + 1) / 2) ^ r := ⟨_, rfl⟩
  refine ⟨r, 16 * D ^ 2 * M + 4 * D * (1 + c), ?_⟩
  intro T hT
  have hT1 : 16 * D ^ 2 * M ≤ T := le_trans (Nat.le_add_right _ _) hT
  have hT2 : 4 * D * (1 + c) ≤ T := le_trans (Nat.le_add_left _ _) hT
  -- the main terms
  have hterm : ∀ p ∈ P, K * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) ≤ T := by
    intro p hp
    have hp2 := (hP p hp).two_le
    have ha : 4 * ((p + 1) / 2) ≤ 3 * p := by omega
    have h1 : 4 ^ r * (K * ((p + 1) / 2) ^ r) ≤ 4 ^ r * p ^ r := by
      calc 4 ^ r * (K * ((p + 1) / 2) ^ r) = K * (4 ^ r * ((p + 1) / 2) ^ r) := by ring
        _ = K * (4 * ((p + 1) / 2)) ^ r := by rw [mul_pow]
        _ ≤ K * (3 * p) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha r)
        _ = (K * 3 ^ r) * p ^ r := by rw [mul_pow]; ring
        _ ≤ 4 ^ r * p ^ r := Nat.mul_le_mul_right _ hr
    have h2 : K * ((p + 1) / 2) ^ r ≤ p ^ r := Nat.le_of_mul_le_mul_left h1 (by positivity)
    have h3 : p ^ r ≤ p ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc K * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r)
        = (T / p ^ (r + 1)) * (K * ((p + 1) / 2) ^ r) := by ring
      _ ≤ (T / p ^ (r + 1)) * p ^ (r + 1) := Nat.mul_le_mul_left _ (le_trans h2 h3)
      _ ≤ T := Nat.div_mul_le_self T _
  obtain ⟨S1, hS1⟩ : ∃ S1, S1 = ∑ p ∈ P, (T / p ^ (r + 1)) * ((p + 1) / 2) ^ r := ⟨_, rfl⟩
  have hA : 2 * D * S1 ≤ T := by
    rcases Nat.eq_zero_or_pos P.card with h0 | hpos
    · rw [Finset.card_eq_zero] at h0
      rw [hS1, h0]
      simp
    · have hsum : ∑ p ∈ P, K * ((T / p ^ (r + 1)) * ((p + 1) / 2) ^ r) ≤ ∑ _p ∈ P, T :=
        Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, ← hS1, Finset.sum_const, smul_eq_mul, hK] at hsum
      have h4 : P.card * (2 * D * S1) ≤ P.card * T := by
        calc P.card * (2 * D * S1) = 2 * D * P.card * S1 := by ring
          _ ≤ P.card * T := hsum
      exact Nat.le_of_mul_le_mul_left h4 hpos
  -- the square-root term
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (M * T) := ⟨_, rfl⟩
  have hss : s * s ≤ M * T := by rw [hs, ← sq]; exact Nat.sqrt_le' _
  have hsq : (4 * D * s) * (4 * D * s) ≤ T * T := by
    calc (4 * D * s) * (4 * D * s) = 16 * D ^ 2 * (s * s) := by ring
      _ ≤ 16 * D ^ 2 * (M * T) := Nat.mul_le_mul_left _ hss
      _ = (16 * D ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ hT1
  have hB : 4 * D * s ≤ T := by
    by_contra hlt
    push_neg at hlt
    have := Nat.mul_lt_mul_of_lt_of_le hlt hlt.le (by omega)
    omega
  have hsplit : ∑ p ∈ P, (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r = S1 + c := by
    rw [hS1, hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  rw [hsplit, ← hs]
  nlinarith [hA, hB, hT2]
