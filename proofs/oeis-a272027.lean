import OMAStatements.S_oeis_a272027
import Mathlib
open ArithmeticFunction
-- Golfed version of the original: write n = p^a m with p ∤ m; multiplicativity reduces the identity
-- to sigma(p^a) = p^a, which holds exactly when a = 0.
theorem OMA.solution : type_of% @OMA.S_oeis_a272027.main := by
  have key (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) : (p + 1) * sigma 1 n = sigma 1 (p * n) ↔ ¬ p ∣ n := by
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
    have c (b : ℕ) : Nat.Coprime (p ^ b) m := (hp.coprime_iff_not_dvd.2 hm).pow_left b
    have hM : 0 < sigma 1 m := sigma_pos 1 m (by rintro rfl; simp at hn)
    rw [show p * (p ^ a * m) = p ^ (a + 1) * m by ring, isMultiplicative_sigma.map_mul_of_coprime (c _),
      isMultiplicative_sigma.map_mul_of_coprime (c _), sigma_one_apply_prime_pow hp,
      sigma_one_apply_prime_pow hp, Finset.sum_range_succ _ (a + 1)]
    set S := ∑ k ∈ Finset.range (a + 1), p ^ k with hS
    rw [show (p + 1) * (S * sigma 1 m) = (S + p ^ (a + 1)) * sigma 1 m ↔ S = p ^ a from
      ⟨fun h => Nat.eq_of_mul_eq_mul_left hp.pos (Nat.eq_of_mul_eq_mul_right hM (by rw [pow_succ'] at h; ring_nf at h ⊢; linarith)),
        fun h => by rw [h, pow_succ']; ring⟩]
    rcases a with _ | b
    · simp [hS, hm]
    · simp only [(dvd_pow_self p (Nat.succ_ne_zero b)).mul_right m, not_true_eq_false, iff_false]
      rw [hS, Finset.sum_range_succ, Finset.sum_range_succ']
      simp
  refine ⟨fun n hn => ?_, key⟩
  rw [OMA.S_oeis_a272027.a, Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  exact key 2 Nat.prime_two n hn
