import OMAStatements.S_oeis_a087371

-- With F = (10^(M+1)+2)!, the least prime p above F + 1 exceeds F + 10^(M+1) + 2 (F+2..F+t+2 are
-- composite). For 2n-1 = p - 10^(M+1), each 10^k + 2n-1 with k < M lies in (F+1, p), so is composite.
open Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087371.main) := fun ⟨M, hM⟩ => by
  have := factorial_pos (10 ^ (M + 1) + 2)
  have := pow_succ 10 M
  have : 0 < 10 ^ M := by positivity
  obtain ⟨p, ⟨h0, hp⟩, hmin⟩ : ∃ p, ((10 ^ (M + 1) + 2)! + 2 ≤ p ∧ p.Prime) ∧ ∀ q < p, ¬((10 ^ (M + 1) + 2)! + 2 ≤ q ∧ q.Prime) := ⟨_, Nat.find_spec (exists_infinite_primes _), fun _ => Nat.find_min _⟩
  have g : (10 ^ (M + 1) + 2)! + 10 ^ (M + 1) + 2 < p := by
    by_contra!
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : (10 ^ (M + 1) + 2)! ≤ p)
    exact not_prime_of_dvd_of_lt ((Nat.dvd_add_right (dvd_factorial (by omega) (by omega : i ≤ 10 ^ (M + 1) + 2))).2 dvd_rfl) (by omega) (by omega) hp
  have := hp.eq_two_or_odd
  refine not_le.2 (hM ((p - 10 ^ (M + 1) + 1) / 2) (by omega)) (le_csInf ⟨M + 1, by omega, ?_⟩ fun k ⟨_, hk⟩ => by_contra fun h => hmin _ ?_ ⟨?_, hk⟩)
  · convert hp using 2; omega
  all_goals have := Nat.pow_lt_pow_right (by norm_num : 1 < 10) (by omega : k < M + 1); have := (10 ^ k).zero_le; omega
