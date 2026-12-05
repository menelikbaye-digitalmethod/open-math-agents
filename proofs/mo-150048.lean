import OMAStatements.S_mo_150048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150048.main := by
  intro x y _ _ hxy
  set N := max (Nat.log 2 x + 1) (Nat.log 2 y + 1)
  have hN : 1 ≤ N := le_max_of_le_left (Nat.le_add_left 1 _)
  set S := (Finset.range (3 * N)).filter fun i => x % Nat.nth Nat.Prime i = y % Nat.nth Nat.Prime i
  set d := max x y - min x y
  have hxN : x < 2 ^ N := (Nat.lt_pow_succ_log_self one_lt_two x).trans_le (Nat.pow_le_pow_right two_pos (le_max_left _ _))
  have hyN : y < 2 ^ N := (Nat.lt_pow_succ_log_self one_lt_two y).trans_le (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hd : 0 < d ∧ d < 2 ^ N := by rcases le_total x y with h | h <;> simp [d, h] <;> omega
  have hsub : S.image (Nat.nth Nat.Prime) ⊆ d.primeFactors := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hm := (Finset.mem_filter.mp hi).2
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime i, ?_, hd.1.ne'⟩
    rcases le_total x y with h | h <;> simp only [d, max_eq_right, max_eq_left, min_eq_left, min_eq_right, h]
    · exact (Nat.modEq_iff_dvd' h).mp hm
    · exact (Nat.modEq_iff_dvd' h).mp hm.symm
  have hcard : S.card < N := by
    rw [← Finset.card_image_of_injective S (Nat.nth_injective Nat.infinite_setOfPred_prime)]
    have h1 : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 := Nat.le_of_dvd hd.1 (Nat.prod_primeFactors_dvd d)
    exact (Finset.card_le_card hsub).trans_lt ((Nat.pow_lt_pow_iff_right one_lt_two).mp (by omega))
  have hq : (S.card : ℚ) ≤ N := by exact_mod_cast hcard.le
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < 3 * N by omega) : (0 : ℚ) < (3 * N : ℕ))]
  push_cast; linarith
