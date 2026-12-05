import FormalConjectures.ErdosProblems.«890»

/-!
Every integer ≥ 2 has at least one prime factor, and among every two consecutive
integers at least one is even and hence has ≥ 2 prime factors unless it is a power of 2.
An interval of length k ≤ n contains at most one power of 2, and no three consecutive
integers ≥ 8 are all prime powers (ruled out via 2^a mod 16, 15 and 3^c mod 80).
Since at most one of k + 3 and k + 4 is prime, induction in steps of 2 directly gives
k + π(k) ≤ ∑_{i < k} ω(n + i) + 1 for n ≥ k + 8.
-/

open Finset ArithmeticFunction Filter Nat
open scoped ArithmeticFunction.omega Nat.Prime

lemma W (n) : n ≤ 1 ∨ 1 ≤ ω n := (le_or_gt n 1).imp_right cardDistinctFactors_pos.2

lemma P {p m} (hp : p.Prime) (hd : p ∣ m) (hw : ω m = 1) : ∃ a, m = p ^ a := by
  obtain ⟨q, a, hq, -, rfl⟩ := (isPrimePow_nat_iff _).1 (cardDistinctFactors_eq_one_iff.1 hw)
  exact ⟨a, (hq.dvd_iff_eq hp.ne_one).1 (hp.dvd_of_dvd_pow hd) ▸ rfl⟩

lemma S (a b) : 2 ^ b ≤ 2 ^ a ∨ 2 ^ (a + 1) ∣ 2 ^ b ∧ 2 * 2 ^ a ≤ 2 ^ b :=
  (le_or_gt b a).imp (Nat.pow_le_pow_right two_pos) fun h ↦
    ⟨Nat.pow_dvd_pow 2 h, by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos h⟩

lemma B (m) (h : ω m + ω (m + 1) < 3) : ∃ a, m ≤ 2 ^ a ∧ 2 ^ a ≤ m + 1 := by
  by_cases m < 2; · exact ⟨0, by omega⟩
  have := W m; have := W (m + 1)
  rcases (by omega : 2 ∣ m ∨ 2 ∣ m + 1) with he | he <;>
  · obtain ⟨a, ha⟩ := P prime_two he (by omega); exact ⟨a, by omega⟩

lemma M (m b e) (h : b ^ 4 % m = 1) : b ^ e % m = b ^ (e % 4) % m ∧ e % 4 < 4 :=
  ⟨by rw [← div_add_mod e 4, pow_add, pow_mul, mul_mod, pow_mod, h]; simp, by omega⟩

lemma C (k n) (hn : k + 8 ≤ n) : k + π k ≤ (∑ i ∈ range k, ω (n + i)) + 1 := by
  match k with
  | 0 | 1 => simp [primeCounting_zero, primeCounting_one]
  | 2 =>
    have := W n; have := W (n + 1); have : π 2 = 1 := by decide
    simp [sum_range_succ]; omega
  | 3 =>
    have : π 3 = 2 := by decide
    simp [sum_range_succ]; by_contra! h
    have := W n; have := W (n + 1); have := W (n + 2)
    obtain ⟨a, ha⟩ := B n (by omega)
    obtain ⟨b, hb⟩ := B (n + 1) (by simp [add_assoc]; omega)
    have := S a b
    have := S 3 a
    have ⟨h3, _⟩ : (3 ∣ n ∨ 3 ∣ n + 2) ∧ ¬ 5 ∣ 2 ^ a := by
      have ⟨_, _⟩ := M 15 2 a rfl; interval_cases a % 4 <;> omega
    rcases h3 with h | h <;>
    · obtain ⟨c, hc⟩ := P prime_three h (by omega)
      have ⟨_, _⟩ := M 80 3 c rfl; interval_cases c % 4 <;> omega
  | k + 4 =>
    have h1 := C (k + 2) (n + 2) (by omega)
    have h2 := C (k + 2) n (by omega)
    have : π (k + 4) ≤ π (k + 2) + 1 := by
      change count _ (k + 5) ≤ count _ (k + 3) + 1
      rw [count_succ, count_succ]
      split_ifs with a b <;> try omega
      have := a.eq_two_or_odd; have := b.eq_two_or_odd; omega
    by_contra! h
    have hr := h; rw [sum_range_succ, sum_range_succ] at hr
    rw [sum_range_succ', sum_range_succ'] at h
    simp [add_assoc, add_comm 2] at h1 h
    obtain ⟨a, ha⟩ := B n (by omega)
    obtain ⟨b, hb⟩ := B (n + k + 2) (by simp [add_assoc]; omega)
    have := S a b; omega

theorem OMA.solution : type_of% @Erdos890.erdos_890.variants.liminf_lower_bound := fun k ↦
  le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨k + 8, fun n hn ↦
    EReal.sub_le_of_le_add (by rw [← cast_sum]; exact_mod_cast C k n hn)⟩)
