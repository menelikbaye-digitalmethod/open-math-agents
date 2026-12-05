import OMAStatements.S_mo_95899
import Mathlib

open OMA.S_mo_95899

private theorem large_prime_sum (C : ℝ) :
    ∃ K : ℕ, C < ∑ p ∈ K.primesBelow, (1 : ℝ) / p := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le
  · intro n
    exact Set.indicator_nonneg (fun p _ => by positivity) _
  · intro K
    simpa [Nat.primesBelow, Finset.sum_filter, Set.indicator] using h K

private theorem lower_term {N d : ℕ} (hd : 2 ≤ d) (hdiv : d ∣ N + 1) :
    (1 : ℝ) / (2 * d) ≤ term N d := by
  have hzero := Nat.mod_eq_zero_of_dvd hdiv
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega)] at hzero
  have hr := Nat.mod_lt N (show 0 < d by omega)
  have he : N % d = d - 1 := by
    by_contra! h
    have hs : N % d + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hs] at hzero
    omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  unfold term
  rw [he, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hrewrite : (1 : ℝ) / (2 * d) = ((d : ℝ) / 2) / (d : ℝ)^2 := by
    field_simp
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_95899.main := by
  intro B M
  obtain ⟨K, hK⟩ := large_prime_sum (4 * B)
  let P := 2 * ∏ p ∈ K.primesBelow, p
  have hP : 0 < P := by
    exact Nat.mul_pos (by decide) (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primesBelow hp).pos)
  let N := (M + K + 4) * P - 1
  have hN : N + 1 = (M + K + 4) * P := by
    have hpos := Nat.mul_pos (show 0 < M + K + 4 by omega) hP
    dsimp [N]
    omega
  have hNlarge : M + K + 4 ≤ N + 1 := by
    rw [hN]
    simpa using Nat.mul_le_mul_left (M + K + 4) (show 1 ≤ P by omega)
  have hsub : K.primesBelow ⊆ N.primesBelow := by
    intro p hp
    obtain ⟨hpk, hprime⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, hprime⟩
  have h2 : 2 ∈ N.primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  have hdiv (p : ℕ) (hp : p ∈ K.primesBelow) : p * 2 ∣ N + 1 := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    have hPdiv : p * 2 ∣ P := by
      refine ⟨c, ?_⟩
      dsimp only [P]
      rw [hc]
      ring
    rw [hN]
    exact dvd_mul_of_dvd_right hPdiv _
  have hB : B < ∑ p ∈ K.primesBelow, ((1 : ℝ) / p) / 4 := by
    rw [← Finset.sum_div]
    linarith
  have hpair (p : ℕ) (hp : p ∈ K.primesBelow) :
      ((1 : ℝ) / p) / 4 ≤ term N (p * 2) := by
    have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    convert lower_term (show 2 ≤ p * 2 by omega) (hdiv p hp) using 1
    push_cast
    field_simp <;> norm_num
  refine ⟨N, by omega, hB.trans_le ?_, hB.trans_le ?_⟩
  · calc
      _ ≤ ∑ p ∈ K.primesBelow, term N p := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        refine le_trans ?_ (lower_term hp2 ((dvd_mul_right p 2).trans (hdiv p hp)))
        have hr : ((1 : ℝ) / p) / 4 = 1 / (4 * p) := by field_simp
        rw [hr]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by unfold term; positivity)
  · calc
      _ ≤ ∑ p ∈ K.primesBelow, ∑ q ∈ N.primesBelow, term N (p * q) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (hpair p hp).trans (Finset.single_le_sum
          (f := fun q => term N (p * q)) (fun q _ => by unfold term; positivity) h2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        Finset.sum_nonneg fun q _ => by unfold term; positivity)
