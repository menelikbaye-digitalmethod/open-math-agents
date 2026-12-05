import OMAStatements.S_oeis_a245778
import Mathlib

-- The conjecture fails at n = a(19) = 2805112815395742720 = 2^10 3^10 5 11 23 89 107 3851 (Max Alekseyev,
-- OEIS A245778: A009194(a(19)) < A009194(a(18))): n/tau(n) - sigma(n)/n is an integer, but
-- m = a(18) = 1377514502970107040 = 2^5 3^4 5 7^2 11^2 19^4 151 911 < n has a larger gcd(m, sigma(m)).

namespace OMA.P21A245778

open ArithmeticFunction

/-- sigma_k of a product of powers of distinct primes, read off the factorization. -/
lemma sig (k : ℕ) : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime) → (l.map Prod.fst).Nodup →
    sigma k (l.map fun x => x.1 ^ x.2).prod =
      (l.map fun x => ∑ j ∈ Finset.range (x.2 + 1), x.1 ^ (j * k)).prod
  | [], _, _ => by simp
  | (p, a) :: l, hp, hd => by
    have hl : ∀ x ∈ l, x.1.Prime := fun x hx => hp x (by simp [hx])
    have hp' : p.Prime := hp (p, a) (by simp)
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime, sig k l hl hd.2,
      sigma_apply_prime_pow hp']
    · simp
    · refine Nat.Coprime.pow_left _ (Nat.coprime_list_prod_right_iff.2 fun n hn => ?_)
      obtain ⟨⟨q, b⟩, hq, rfl⟩ := List.mem_map.1 hn
      exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp' (hl _ hq)).2
        fun e => hd.1 (List.mem_map.2 ⟨_, hq, e.symm⟩))

lemma sn : OMA.S_oeis_a245778.divisorSum 2805112815395742720 = 11730471773473105920 := by
  rw [OMA.S_oeis_a245778.divisorSum, ← sigma_one_apply, show (2805112815395742720 : ℕ) =
    ([(2, 10), (3, 10), (5, 1), (11, 1), (23, 1), (89, 1), (107, 1), (3851, 1)].map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num, sig 1 _ (by norm_num) (by decide)]
  simp [Finset.sum_range_succ]

lemma tn : (Nat.divisors 2805112815395742720).card = 7744 := by
  rw [← sigma_zero_apply, show (2805112815395742720 : ℕ) =
    ([(2, 10), (3, 10), (5, 1), (11, 1), (23, 1), (89, 1), (107, 1), (3851, 1)].map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num, sig 0 _ (by norm_num) (by decide)]
  simp

lemma sm : OMA.S_oeis_a245778.divisorSum 1377514502970107040 = 6612069614256513792 := by
  rw [OMA.S_oeis_a245778.divisorSum, ← sigma_one_apply, show (1377514502970107040 : ℕ) =
    ([(2, 5), (3, 4), (5, 1), (7, 2), (11, 2), (19, 4), (151, 1), (911, 1)].map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num, sig 1 _ (by norm_num) (by decide)]
  simp [Finset.sum_range_succ]

end OMA.P21A245778

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245778.main) := by
  intro h
  have hterm : OMA.S_oeis_a245778.isTerm 2805112815395742720 :=
    ⟨362230477194694, by rw [OMA.P21A245778.tn, OMA.P21A245778.sn]; norm_num⟩
  have hrec := h 2805112815395742720 (by norm_num) hterm 1377514502970107040 (by norm_num) (by norm_num)
  rw [OMA.P21A245778.sm, OMA.P21A245778.sn] at hrec
  norm_num at hrec
