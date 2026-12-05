import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib.NumberTheory.Chebyshev

/-!
For centers below `N`, the windows `[m - 8, m + 9]` meeting a multiple of a prime
above `N / 4` have density zero. We count the possible multiples and apply Chebyshev's bound.
-/

open Finset Filter
open scoped Classical

-- Chebyshev's upper bound suffices here, as in the prime_sparsity lemma
-- of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.
private lemma eventually_sparse_primes (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, J * n.primeCounting ≤ n := by
  have sparse : ∀ᶠ x : ℝ in atTop, (J : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x := by
    filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
      Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4 + 1) * J),
      eventually_gt_atTop (1 : ℝ)] with x hπ hlog hx
    have hxlog := Real.log_pos hx
    have hπ' := (le_div_iff₀ hxlog).mp hπ
    apply (mul_le_mul_iff_left₀ hxlog).mp
    calc
      _ = (J : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x) := by ring
      _ ≤ J * ((Real.log 4 + 1) * x) := mul_le_mul_of_nonneg_left hπ' (Nat.cast_nonneg J)
      _ ≤ x * Real.log x := by
        have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ x by linarith)
        linarith
  simpa only [Nat.floor_natCast, ← Nat.cast_mul, Nat.cast_le] using
    (tendsto_natCast_atTop_atTop.eventually sparse)

private lemma large_prime_window_count {N : ℕ} (hN : 32 ≤ N) :
    ((range N).filter (fun m => ∃ t ∈ Icc (m - 8) (m + 9),
      ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)).card ≤ 90 * (2 * N).primeCounting := by
  -- A multiple p*q can occur in at most 18 windows, with centers in this interval.
  let centers := fun p q : ℕ => Icc (p * q - 9) (p * q + 8)
  let primes := (2 * N).primesLE
  calc
    _ ≤ (primes.biUnion fun p => (range 5).biUnion (centers p)).card := by
      apply card_le_card
      intro m hm
      simp only [mem_filter, mem_range, mem_Icc] at hm
      obtain ⟨hmN, t, ⟨hlo, hhi⟩, p, hp, hlarge, hd⟩ := hm
      by_cases hz : t = 0
      · -- Every prime divides zero. These windows are covered by p=2, q=0.
        refine mem_biUnion.mpr ⟨2, Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩,
          mem_biUnion.mpr ⟨0, by decide, ?_⟩⟩
        apply mem_Icc.mpr
        simp only [Nat.mul_zero, Nat.zero_sub, Nat.zero_add]
        omega
      obtain ⟨q, hq⟩ := hd
      have hp_le : p ≤ 2 * N := (Nat.le_of_dvd (by omega : 0 < t) ⟨q, hq⟩).trans (by omega)
      have hq_lt : q < 5 := by
        by_contra! h
        have := Nat.mul_le_mul_left p h
        omega
      refine mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hp_le, hp⟩,
        mem_biUnion.mpr ⟨q, mem_range.mpr hq_lt, ?_⟩⟩
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    _ ≤ ∑ p ∈ primes, ((range 5).biUnion (centers p)).card := card_biUnion_le
    _ ≤ ∑ p ∈ primes, ∑ q ∈ range 5, (centers p q).card :=
      sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _p ∈ primes, ∑ _q ∈ range 5, 18 :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => by
        dsimp [centers]
        rw [Nat.card_Icc]
        omega
    _ = _ := by simp [primes, Nat.primesLE_card_eq_primeCounting, Nat.mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H2 := by
  intro C _hC
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_sparse_primes (180 * C))
  refine ⟨max 32 T, fun N hN => ?_⟩
  have sparse := hT (2 * N) (by omega)
  have bound := Nat.mul_le_mul_left C (large_prime_window_count (N := N) (by omega))
  have twice : 2 * (C * (90 * (2 * N).primeCounting)) ≤ 2 * N := by
    calc
      _ = (180 * C) * (2 * N).primeCounting := by ring
      _ ≤ _ := sparse
  omega
