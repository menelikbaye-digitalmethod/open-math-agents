import OMAReductions.R_oeis_a081978_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.ReduceModChar

/-!
For a triangular index the two coprime factors are u and 2u+1, or u and
2u-1.  The first hypothesis asks only about neighboring prime powers and
primes.  At a prime index j, the nontrivial divisor counts can only be j
and 2.  Composite indices also allow other factorizations of 2j.

The finite witnesses use J. E. Schoenfield's table linked from OEIS A081978.
Only existence is used.  All divisor counts are checked by multiplying
the contributions of the distinct prime powers.
-/
namespace OMA.R_oeis_a081978_R1_H2_R1

open OMA.S_oeis_a081978

private theorem neighbor_coprime {u v : ℕ} (hn : 2*u=v+1 ∨ v=2*u+1) : u.Coprime v := by
  change u.gcd v = 1
  have h₁ := Nat.gcd_dvd_left u v
  have h₂ := Nat.gcd_dvd_right u v
  have h₃ : u.gcd v ∣ 2*u := dvd_mul_of_dvd_right h₁ 2
  rcases hn with h | h
  · have h₄ : u.gcd v ∣ v+1 := h ▸ h₃
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₂).mpr h₄)
  · have h₄ : u.gcd v ∣ 2*u+1 := by simpa only [← h] using h₂
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₃).mpr h₄)

private theorem from_neighbors {j u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hn : 2*u = v+1 ∨ v = 2*u+1)
    (hc : u.divisors.card * v.divisors.card = 2*j) :
    ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*j := by
  have cop := neighbor_coprime hn
  rcases hn with h | h
  · refine ⟨v, hv, ?_⟩
    have ht : tri v = u*v := by
      unfold tri
      rw [← h, show v*(2*u) = (u*v)*2 by ring, Nat.mul_div_cancel _ (by decide)]
    rwa [ht, cop.card_divisors_mul]
  · refine ⟨2*u, by omega, ?_⟩
    have ht : tri (2*u) = u*v := by
      unfold tri
      rw [← h, show 2*u*v = (u*v)*2 by ring, Nat.mul_div_cancel _ (by decide)]
    rwa [ht, cop.card_divisors_mul]

private theorem prime_power_count {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]

private theorem count_factor (p e r : ℕ) (hp : p.Prime) (hc : p.Coprime r) :
    (p^e * r).divisors.card = (e+1)*r.divisors.card := by
  rw [(hc.pow_left e).card_divisors_mul, prime_power_count hp]

-- List-factor formulation from the merged reduction oeis-a051179.R2.
private theorem lucas_from_prime_factors {p : ℕ} (base : ZMod p) (factors : List ℕ)
    (hp : 1 < p) (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, q.Prime)
    (hfull : base ^ (p - 1) = 1)
    (hproper : ∀ q ∈ factors, base ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  have hperm := Nat.primeFactorsList_unique hprod hprime
  apply lucas_primality p base hfull
  intro q hq hd
  exact hproper q (hperm.mem_iff.mpr (Nat.mem_primeFactorsList'.mpr ⟨hq, hd, by omega⟩))

private theorem cert_617831551 : Nat.Prime 617831551 := by
  refine lucas_from_prime_factors 15 [2, 3, 3, 3, 3, 5, 5, 7, 19, 31, 37] (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem cert_275716983697 : Nat.Prime 275716983697 := by
  refine lucas_from_prime_factors 10 [2, 2, 2, 2, 3, 7, 11, 2411, 30941] (by decide) (by decide) ?_ ?_ ?_
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem witness_11 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*11 := by
  refine ⟨275716983697, by decide, ?_⟩
  rw [show tri 275716983697 = (13^10 * (275716983697^1 * 1)) by decide,
      count_factor 13 10 (275716983697^1 * 1) (by norm_num) (by decide),
      count_factor 275716983697 1 1 cert_275716983697 (by decide)]
  decide

private theorem witness_12 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*12 := by
  refine ⟨35, by decide, ?_⟩
  rw [show tri 35 = (2^1 * (3^2 * (5^1 * (7^1 * 1)))) by decide,
      count_factor 2 1 (3^2 * (5^1 * (7^1 * 1))) (by norm_num) (by decide),
      count_factor 3 2 (5^1 * (7^1 * 1)) (by norm_num) (by decide),
      count_factor 5 1 (7^1 * 1) (by norm_num) (by decide),
      count_factor 7 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_13 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*13 := by
  refine ⟨8191, by decide, ?_⟩
  rw [show tri 8191 = (2^12 * (8191^1 * 1)) by decide,
      count_factor 2 12 (8191^1 * 1) (by norm_num) (by decide),
      count_factor 8191 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_14 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*14 := by
  refine ⟨128, by decide, ?_⟩
  rw [show tri 128 = (2^6 * (3^1 * (43^1 * 1))) by decide,
      count_factor 2 6 (3^1 * (43^1 * 1)) (by norm_num) (by decide),
      count_factor 3 1 (43^1 * 1) (by norm_num) (by decide),
      count_factor 43 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_15 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*15 := by
  refine ⟨647, by decide, ?_⟩
  rw [show tri 647 = (2^2 * (3^4 * (647^1 * 1))) by decide,
      count_factor 2 2 (3^4 * (647^1 * 1)) (by norm_num) (by decide),
      count_factor 3 4 (647^1 * 1) (by norm_num) (by decide),
      count_factor 647 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_16 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*16 := by
  refine ⟨84, by decide, ?_⟩
  rw [show tri 84 = (2^1 * (3^1 * (5^1 * (7^1 * (17^1 * 1))))) by decide,
      count_factor 2 1 (3^1 * (5^1 * (7^1 * (17^1 * 1)))) (by norm_num) (by decide),
      count_factor 3 1 (5^1 * (7^1 * (17^1 * 1))) (by norm_num) (by decide),
      count_factor 5 1 (7^1 * (17^1 * 1)) (by norm_num) (by decide),
      count_factor 7 1 (17^1 * 1) (by norm_num) (by decide),
      count_factor 17 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_17 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*17 := by
  refine ⟨131071, by decide, ?_⟩
  rw [show tri 131071 = (2^16 * (131071^1 * 1)) by decide,
      count_factor 2 16 (131071^1 * 1) (by norm_num) (by decide),
      count_factor 131071 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_18 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*18 := by
  refine ⟨63, by decide, ?_⟩
  rw [show tri 63 = (2^5 * (3^2 * (7^1 * 1))) by decide,
      count_factor 2 5 (3^2 * (7^1 * 1)) (by norm_num) (by decide),
      count_factor 3 2 (7^1 * 1) (by norm_num) (by decide),
      count_factor 7 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_19 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*19 := by
  refine ⟨524287, by decide, ?_⟩
  rw [show tri 524287 = (2^18 * (524287^1 * 1)) by decide,
      count_factor 2 18 (524287^1 * 1) (by norm_num) (by decide),
      count_factor 524287 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_20 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*20 := by
  refine ⟨80, by decide, ?_⟩
  rw [show tri 80 = (2^3 * (3^4 * (5^1 * 1))) by decide,
      count_factor 2 3 (3^4 * (5^1 * 1)) (by norm_num) (by decide),
      count_factor 3 4 (5^1 * 1) (by norm_num) (by decide),
      count_factor 5 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_21 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*21 := by
  refine ⟨1151, by decide, ?_⟩
  rw [show tri 1151 = (2^6 * (3^2 * (1151^1 * 1))) by decide,
      count_factor 2 6 (3^2 * (1151^1 * 1)) (by norm_num) (by decide),
      count_factor 3 2 (1151^1 * 1) (by norm_num) (by decide),
      count_factor 1151 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_22 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*22 := by
  refine ⟨2047, by decide, ?_⟩
  rw [show tri 2047 = (2^10 * (23^1 * (89^1 * 1))) by decide,
      count_factor 2 10 (23^1 * (89^1 * 1)) (by norm_num) (by decide),
      count_factor 23 1 (89^1 * 1) (by norm_num) (by decide),
      count_factor 89 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_24 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*24 := by
  refine ⟨104, by decide, ?_⟩
  rw [show tri 104 = (2^2 * (3^1 * (5^1 * (7^1 * (13^1 * 1))))) by decide,
      count_factor 2 2 (3^1 * (5^1 * (7^1 * (13^1 * 1)))) (by norm_num) (by decide),
      count_factor 3 1 (5^1 * (7^1 * (13^1 * 1))) (by norm_num) (by decide),
      count_factor 5 1 (7^1 * (13^1 * 1)) (by norm_num) (by decide),
      count_factor 7 1 (13^1 * 1) (by norm_num) (by decide),
      count_factor 13 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_25 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*25 := by
  refine ⟨2591, by decide, ?_⟩
  rw [show tri 2591 = (2^4 * (3^4 * (2591^1 * 1))) by decide,
      count_factor 2 4 (3^4 * (2591^1 * 1)) (by norm_num) (by decide),
      count_factor 3 4 (2591^1 * 1) (by norm_num) (by decide),
      count_factor 2591 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_26 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*26 := by
  refine ⟨8192, by decide, ?_⟩
  rw [show tri 8192 = (2^12 * (3^1 * (2731^1 * 1))) by decide,
      count_factor 2 12 (3^1 * (2731^1 * 1)) (by norm_num) (by decide),
      count_factor 3 1 (2731^1 * 1) (by norm_num) (by decide),
      count_factor 2731 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_27 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*27 := by
  refine ⟨360, by decide, ?_⟩
  rw [show tri 360 = (2^2 * (3^2 * (5^1 * (19^2 * 1)))) by decide,
      count_factor 2 2 (3^2 * (5^1 * (19^2 * 1))) (by norm_num) (by decide),
      count_factor 3 2 (5^1 * (19^2 * 1)) (by norm_num) (by decide),
      count_factor 5 1 (19^2 * 1) (by norm_num) (by decide),
      count_factor 19 2 1 (by norm_num) (by decide)]
  decide

private theorem witness_28 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*28 := by
  refine ⟨895, by decide, ?_⟩
  rw [show tri 895 = (2^6 * (5^1 * (7^1 * (179^1 * 1)))) by decide,
      count_factor 2 6 (5^1 * (7^1 * (179^1 * 1))) (by norm_num) (by decide),
      count_factor 5 1 (7^1 * (179^1 * 1)) (by norm_num) (by decide),
      count_factor 7 1 (179^1 * 1) (by norm_num) (by decide),
      count_factor 179 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_30 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*30 := by
  refine ⟨287, by decide, ?_⟩
  rw [show tri 287 = (2^4 * (3^2 * (7^1 * (41^1 * 1)))) by decide,
      count_factor 2 4 (3^2 * (7^1 * (41^1 * 1))) (by norm_num) (by decide),
      count_factor 3 2 (7^1 * (41^1 * 1)) (by norm_num) (by decide),
      count_factor 7 1 (41^1 * 1) (by norm_num) (by decide),
      count_factor 41 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_32 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*32 := by
  refine ⟨255, by decide, ?_⟩
  rw [show tri 255 = (2^7 * (3^1 * (5^1 * (17^1 * 1)))) by decide,
      count_factor 2 7 (3^1 * (5^1 * (17^1 * 1))) (by norm_num) (by decide),
      count_factor 3 1 (5^1 * (17^1 * 1)) (by norm_num) (by decide),
      count_factor 5 1 (17^1 * 1) (by norm_num) (by decide),
      count_factor 17 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_33 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*33 := by
  refine ⟨18432, by decide, ?_⟩
  rw [show tri 18432 = (2^10 * (3^2 * (18433^1 * 1))) by decide,
      count_factor 2 10 (3^2 * (18433^1 * 1)) (by norm_num) (by decide),
      count_factor 3 2 (18433^1 * 1) (by norm_num) (by decide),
      count_factor 18433 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_34 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*34 := by
  refine ⟨131072, by decide, ?_⟩
  rw [show tri 131072 = (2^16 * (3^1 * (43691^1 * 1))) by decide,
      count_factor 2 16 (3^1 * (43691^1 * 1)) (by norm_num) (by decide),
      count_factor 3 1 (43691^1 * 1) (by norm_num) (by decide),
      count_factor 43691 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_35 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*35 := by
  refine ⟨10368, by decide, ?_⟩
  rw [show tri 10368 = (2^6 * (3^4 * (10369^1 * 1))) by decide,
      count_factor 2 6 (3^4 * (10369^1 * 1)) (by norm_num) (by decide),
      count_factor 3 4 (10369^1 * 1) (by norm_num) (by decide),
      count_factor 10369 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_36 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*36 := by
  refine ⟨279, by decide, ?_⟩
  rw [show tri 279 = (2^2 * (3^2 * (5^1 * (7^1 * (31^1 * 1))))) by decide,
      count_factor 2 2 (3^2 * (5^1 * (7^1 * (31^1 * 1)))) (by norm_num) (by decide),
      count_factor 3 2 (5^1 * (7^1 * (31^1 * 1))) (by norm_num) (by decide),
      count_factor 5 1 (7^1 * (31^1 * 1)) (by norm_num) (by decide),
      count_factor 7 1 (31^1 * 1) (by norm_num) (by decide),
      count_factor 31 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_38 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*38 := by
  refine ⟨524288, by decide, ?_⟩
  rw [show tri 524288 = (2^18 * (3^1 * (174763^1 * 1))) by decide,
      count_factor 2 18 (3^1 * (174763^1 * 1)) (by norm_num) (by decide),
      count_factor 3 1 (174763^1 * 1) (by norm_num) (by decide),
      count_factor 174763 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_39 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*39 := by
  refine ⟨73727, by decide, ?_⟩
  rw [show tri 73727 = (2^12 * (3^2 * (73727^1 * 1))) by decide,
      count_factor 2 12 (3^2 * (73727^1 * 1)) (by norm_num) (by decide),
      count_factor 3 2 (73727^1 * 1) (by norm_num) (by decide),
      count_factor 73727 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_40 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*40 := by
  refine ⟨351, by decide, ?_⟩
  rw [show tri 351 = (2^4 * (3^3 * (11^1 * (13^1 * 1)))) by decide,
      count_factor 2 4 (3^3 * (11^1 * (13^1 * 1))) (by norm_num) (by decide),
      count_factor 3 3 (11^1 * (13^1 * 1)) (by norm_num) (by decide),
      count_factor 11 1 (13^1 * 1) (by norm_num) (by decide),
      count_factor 13 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_42 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*42 := by
  refine ⟨639, by decide, ?_⟩
  rw [show tri 639 = (2^6 * (3^2 * (5^1 * (71^1 * 1)))) by decide,
      count_factor 2 6 (3^2 * (5^1 * (71^1 * 1))) (by norm_num) (by decide),
      count_factor 3 2 (5^1 * (71^1 * 1)) (by norm_num) (by decide),
      count_factor 5 1 (71^1 * 1) (by norm_num) (by decide),
      count_factor 71 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_44 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*44 := by
  refine ⟨6144, by decide, ?_⟩
  rw [show tri 6144 = (2^10 * (3^1 * (5^1 * (1229^1 * 1)))) by decide,
      count_factor 2 10 (3^1 * (5^1 * (1229^1 * 1))) (by norm_num) (by decide),
      count_factor 3 1 (5^1 * (1229^1 * 1)) (by norm_num) (by decide),
      count_factor 5 1 (1229^1 * 1) (by norm_num) (by decide),
      count_factor 1229 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_45 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*45 := by
  refine ⟨224, by decide, ?_⟩
  rw [show tri 224 = (2^4 * (3^2 * (5^2 * (7^1 * 1)))) by decide,
      count_factor 2 4 (3^2 * (5^2 * (7^1 * 1))) (by norm_num) (by decide),
      count_factor 3 2 (5^2 * (7^1 * 1)) (by norm_num) (by decide),
      count_factor 5 2 (7^1 * 1) (by norm_num) (by decide),
      count_factor 7 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_46 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*46 := by
  refine ⟨8388607, by decide, ?_⟩
  rw [show tri 8388607 = (2^22 * (47^1 * (178481^1 * 1))) by decide,
      count_factor 2 22 (47^1 * (178481^1 * 1)) (by norm_num) (by decide),
      count_factor 47 1 (178481^1 * 1) (by norm_num) (by decide),
      count_factor 178481 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_48 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*48 := by
  refine ⟨399, by decide, ?_⟩
  rw [show tri 399 = (2^3 * (3^1 * (5^2 * (7^1 * (19^1 * 1))))) by decide,
      count_factor 2 3 (3^1 * (5^2 * (7^1 * (19^1 * 1)))) (by norm_num) (by decide),
      count_factor 3 1 (5^2 * (7^1 * (19^1 * 1))) (by norm_num) (by decide),
      count_factor 5 2 (7^1 * (19^1 * 1)) (by norm_num) (by decide),
      count_factor 7 1 (19^1 * 1) (by norm_num) (by decide),
      count_factor 19 1 1 (by norm_num) (by decide)]
  decide

private theorem witness_49 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*49 := by
  refine ⟨617831551, by decide, ?_⟩
  rw [show tri 617831551 = (2^6 * (13^6 * (617831551^1 * 1))) by decide,
      count_factor 2 6 (13^6 * (617831551^1 * 1)) (by norm_num) (by decide),
      count_factor 13 6 (617831551^1 * 1) (by norm_num) (by decide),
      count_factor 617831551 1 1 cert_617831551 (by decide)]
  decide

private theorem witness_50 : ∃ m : ℕ, 0 < m ∧ (tri m).divisors.card = 2*50 := by
  refine ⟨1376, by decide, ?_⟩
  rw [show tri 1376 = (2^4 * (3^4 * (17^1 * (43^1 * 1)))) by decide,
      count_factor 2 4 (3^4 * (17^1 * (43^1 * 1))) (by norm_num) (by decide),
      count_factor 3 4 (17^1 * (43^1 * 1)) (by norm_num) (by decide),
      count_factor 17 1 (43^1 * 1) (by norm_num) (by decide),
      count_factor 43 1 1 (by norm_num) (by decide)]
  decide

/-- A prime divisor count forces a single prime power.  This explains why
the prime-index branch can search for just a prime and a prime power. -/
theorem prime_power_of_prime_count {s j : ℕ} (hj : j.Prime)
    (hs : s.divisors.card = j) : ∃ p : ℕ, p.Prime ∧ s = p ^ (j-1) := by
  have hj₂ := hj.two_le
  induction s using Nat.recOnPrimePow with
  | zero => simp at hs; omega
  | one => simp at hs; omega
  | prime_pow_mul a p e hprime hnd he _ =>
    have hc := count_factor p e a hprime (hprime.coprime_iff_not_dvd.mpr hnd)
    have hmul := hc.symm.trans hs
    have hdiv : e+1 ∣ j := ⟨_, hmul.symm⟩
    have hej := ((Nat.dvd_prime hj).mp hdiv).resolve_left (by omega)
    have hone : a.divisors.card = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < e+1)
      simpa only [Nat.mul_one, hej] using hmul
    have ha : a = 1 := by
      rcases a with _ | a
      · simp at hone
      · by_contra hn
        have hcard : 1 < (a+1).divisors.card := Finset.one_lt_card.mpr
          ⟨1, Nat.one_mem_divisors.mpr (by omega), a+1,
           Nat.mem_divisors_self _ (by omega), by omega⟩
        omega
    exact ⟨p,hprime,by rw [ha, Nat.mul_one, show j-1=e by omega]⟩

private theorem split_counts {a b j : ℕ} (hj : j.Prime) (ha : 1<a) (hb : 1<b)
    (h : a*b = 2*j) : (a=j ∧ b=2) ∨ (a=2 ∧ b=j) := by
  have hd : j ∣ a*b := ⟨2, h.trans (Nat.mul_comm ..)⟩
  have split {c d : ℕ} (hc : 1<c) (he : c*d=2*j) (hdj : j ∣ d) : c=2 ∧ d=j := by
    obtain ⟨k, rfl⟩ := hdj
    have hprod : j * (c*k) = j * 2 := by calc
      j*(c*k) = c*(j*k) := by ring
      _ = 2*j := he
      _ = j*2 := Nat.mul_comm ..
    have hk := Nat.eq_of_mul_eq_mul_left hj.pos hprod
    have hc2 : c ∣ 2 := ⟨k,hk.symm⟩
    have hc' := ((Nat.dvd_prime Nat.prime_two).mp hc2).resolve_left (by omega)
    rw [hc'] at hk
    have hk1 : k=1 := by omega
    exact ⟨hc',by simp [hk1]⟩
  rcases hj.dvd_mul.mp hd with hda | hdb
  · obtain ⟨h₂,h₁⟩ := split hb ((Nat.mul_comm b a).trans h) hda
    exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr (split ha h hdb)

private theorem count_gt_one {u : ℕ} (hu : 1<u) : 1<u.divisors.card :=
  Finset.one_lt_card.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega), u,
    Nat.mem_divisors_self _ (by omega), by omega⟩

/-- In a product of two nontrivial coprime factors with exactly twice a
prime number of divisors, one factor is prime and the other a prime power. -/
theorem classify_factors {u v j : ℕ} (hu : 1<u) (hv : 1<v)
    (cop : u.Coprime v) (hj : j.Prime) (h : (u*v).divisors.card=2*j) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ((u=p^(j-1) ∧ v=q) ∨ (v=p^(j-1) ∧ u=q)) := by
  rw [cop.card_divisors_mul] at h
  rcases split_counts hj (count_gt_one hu) (count_gt_one hv) h with h | h
  · obtain ⟨p,hp,e⟩ := prime_power_of_prime_count hj h.1
    obtain ⟨q,hq,f⟩ := prime_power_of_prime_count Nat.prime_two h.2
    exact ⟨p,q,hp,hq,Or.inl ⟨e,by simpa using f⟩⟩
  · obtain ⟨p,hp,e⟩ := prime_power_of_prime_count hj h.2
    obtain ⟨q,hq,f⟩ := prime_power_of_prime_count Nat.prime_two h.1
    exact ⟨p,q,hp,hq,Or.inr ⟨e,by simpa using f⟩⟩


private theorem decompose_index {m j : ℕ} (hj : 10<j) (h : (tri m).divisors.card=2*j) :
    ∃ u v : ℕ, 1<u ∧ 1<v ∧ (2*u=v+1 ∨ v=2*u+1) ∧ tri m=u*v := by
  have hm : 4 ≤ m := by
    by_contra! hsmall
    have hc : (tri m).divisors.card ≤ 4 := by interval_cases m <;> decide
    omega
  rcases Nat.even_or_odd m with ⟨k,hk⟩ | ⟨k,hk⟩
  · refine ⟨k,m+1,by omega,by omega,Or.inr (by omega),?_⟩
    unfold tri
    rw [show m*(m+1)=(k*(m+1))*2 by rw [hk]; ring, Nat.mul_div_cancel _ (by decide)]
  · refine ⟨k+1,m,by omega,by omega,Or.inl (by omega),?_⟩
    unfold tri
    rw [show m*(m+1)=((k+1)*m)*2 by rw [hk]; ring, Nat.mul_div_cancel _ (by decide)]

def H1 : Prop :=
  ∀ j : ℕ, 22 < j → j.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    (2 * p ^ (j-1) = q+1 ∨ q = 2 * p ^ (j-1)+1 ∨
     2*q = p ^ (j-1)+1 ∨ p ^ (j-1) = 2*q+1)

def H2 : Prop :=
  ∀ j : ℕ, 50 < j → ¬ j.Prime → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (2*u = v+1 ∨ v = 2*u+1) ∧ u.divisors.card * v.divisors.card = 2*j

theorem main : H1 → H2 → OMA.R_oeis_a081978_R1.H2 := by
  intro hpairs hcomp j hj
  by_cases hp : j.Prime
  · by_cases hs : j ≤ 22
    · interval_cases j <;> first
        | exact witness_11
        | exact witness_12
        | exact witness_13
        | exact witness_14
        | exact witness_15
        | exact witness_16
        | exact witness_17
        | exact witness_18
        | exact witness_19
        | exact witness_20
        | exact witness_21
        | exact witness_22
    · obtain ⟨p,q,hp,hq,h⟩ := hpairs j (by omega) hp
      have hpow : 0 < p ^ (j-1) := pow_pos hp.pos _
      have hc : (p ^ (j-1)).divisors.card = j := by rw [prime_power_count hp]; omega
      have hqcard : q.divisors.card = 2 := by
        simpa using prime_power_count hq 1
      rcases h with h | h | h | h
      · exact from_neighbors hpow hq.pos (Or.inl h) (by rw [hc,hqcard]; omega)
      · exact from_neighbors hpow hq.pos (Or.inr h) (by rw [hc,hqcard]; omega)
      · exact from_neighbors hq.pos hpow (Or.inl h) (by rw [hc,hqcard])
      · exact from_neighbors hq.pos hpow (Or.inr h) (by rw [hc,hqcard])
  · by_cases hs : j ≤ 50
    · interval_cases j <;> first
        | exact witness_11
        | exact witness_12
        | exact witness_13
        | exact witness_14
        | exact witness_15
        | exact witness_16
        | exact witness_17
        | exact witness_18
        | exact witness_19
        | exact witness_20
        | exact witness_21
        | exact witness_22
        | exact witness_24
        | exact witness_25
        | exact witness_26
        | exact witness_27
        | exact witness_28
        | exact witness_30
        | exact witness_32
        | exact witness_33
        | exact witness_34
        | exact witness_35
        | exact witness_36
        | exact witness_38
        | exact witness_39
        | exact witness_40
        | exact witness_42
        | exact witness_44
        | exact witness_45
        | exact witness_46
        | exact witness_48
        | exact witness_49
        | exact witness_50
        | exact (hp (by decide)).elim
    · obtain ⟨u,v,hu,hv,hn,hc⟩ := hcomp j (by omega) hp
      exact from_neighbors hu hv hn hc

/-- Both residual hypotheses follow from the original tail. -/
theorem residuals_of_tail (tail : OMA.R_oeis_a081978_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro j hj hjp
    obtain ⟨m,_,hc⟩ := tail j (by omega)
    obtain ⟨u,v,hu,hv,hn,ht⟩ := decompose_index (by omega : 10<j) hc
    rw [ht] at hc
    obtain ⟨p,q,hp,hq,h⟩ := classify_factors hu hv (neighbor_coprime hn) hjp hc
    refine ⟨p,q,hp,hq,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  · intro j hj _
    obtain ⟨m,_,hc⟩ := tail j (by omega)
    obtain ⟨u,v,hu,hv,hn,ht⟩ := decompose_index (by omega : 10<j) hc
    rw [ht,(neighbor_coprime hn).card_divisors_mul] at hc
    exact ⟨u,v,by omega,by omega,hn,hc⟩

end OMA.R_oeis_a081978_R1_H2_R1
