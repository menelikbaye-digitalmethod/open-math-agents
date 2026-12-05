import OMAStatements.S_oeis_a293715
import Mathlib

open OMA.S_oeis_a293715

namespace A293715Aux

/-- Number of `j < k` coprime to `n`, by structural recursion (fast in the kernel). -/
def cop (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cop n k + if Nat.gcd n k = 1 then 1 else 0

theorem cop_eq (n k : ℕ) : cop n k = ((Finset.range k).filter n.Coprime).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cop, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

/-- The totient, computed through `cop`. -/
def phi (n : ℕ) : ℕ := cop n n

theorem tot_eq : Nat.totient = phi := by
  funext n; rw [phi, cop_eq, Nat.totient]

set_option maxRecDepth 100000 in
theorem chain_2329 : phi^[12] 2329 = 1 ∧ ∀ k < 12, phi^[k] 2329 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem high_rough_b : (List.range' 2048 281).all (fun m => m % 2 == 0 || m % 3 == 0 ||
    m % 5 == 0 || m % 7 == 0 || phi^[11] m == 1) = true := by decide +kernel

theorem high_rough (m : ℕ) (h1 : m < 2329) (h2 : 2048 ≤ m) (a : m % 2 ≠ 0) (b : m % 3 ≠ 0)
    (c : m % 5 ≠ 0) (d : m % 7 ≠ 0) : phi^[11] m = 1 := by
  have hmem : m ∈ List.range' 2048 281 := List.mem_range'_1.mpr ⟨h2, by omega⟩
  have := List.all_eq_true.mp high_rough_b m hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with (((h | h) | h) | h) | h
  · exact absurd h a
  · exact absurd h b
  · exact absurd h c
  · exact absurd h d
  · exact h

theorem totient_prime_mul_le (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Nat.totient (p * k) ≤ (p - 1) * k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hd : p ∣ k
    · obtain ⟨j, rfl⟩ := hd
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      have hjk : j < p * j := by
        have := hp.two_le
        nlinarith
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p j)]
      have := ih j hjk
      calc p * Nat.totient (p * j) ≤ p * ((p - 1) * j) := Nat.mul_le_mul_left p this
        _ = (p - 1) * (p * j) := by ring
    · have hc : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp).mpr hd
      rw [Nat.totient_mul hc, Nat.totient_prime hp]
      exact Nat.mul_le_mul_left _ (Nat.totient_le k)

theorem small_factor_bound (m p : ℕ) (hp : p.Prime) (hp7 : p ≤ 7) (hd : p ∣ m) (hm : m < 2329) :
    Nat.totient m < 2048 := by
  obtain ⟨k, rfl⟩ := hd
  have h := totient_prime_mul_le p hp k
  have h2 := hp.two_le
  interval_cases p <;> omega

theorem totient_double_le (k : ℕ) (hk : 0 < k) : Nat.totient (2 * k) ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
    · have hj : 0 < j := by omega
      have h2 : 2 * (j + j) = 2 * (2 * j) := by ring
      rw [h2, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 j)]
      have := ih j (by omega) hj
      omega
    · have hc : Nat.Coprime 2 k := (Nat.coprime_two_left).mpr hodd
      rw [Nat.totient_mul hc, Nat.totient_two, one_mul]
      exact Nat.totient_le k

theorem iter_small (j : ℕ) : ∀ x : ℕ, 0 < x → (x = 1 ∨ Even x) → x < 2 ^ (j + 1) →
    Nat.totient^[j] x = 1 := by
  induction j with
  | zero =>
    intro x h0 _ hlt
    simp only [zero_add, pow_one] at hlt
    have : x = 1 := by omega
    subst this; rfl
  | succ j ih =>
    intro x h0 hx hlt
    rcases hx with rfl | ⟨k, rfl⟩
    · exact Function.iterate_fixed Nat.totient_one _
    · rw [Function.iterate_succ_apply]
      have hk : 0 < k := by omega
      have hle : Nat.totient (k + k) ≤ k := by rw [← two_mul]; exact totient_double_le k hk
      apply ih
      · exact Nat.totient_pos.mpr h0
      · by_cases h2 : k + k = 2
        · left; rw [h2, Nat.totient_two]
        · right; exact Nat.totient_even (by omega)
      · rw [pow_succ] at hlt; omega

theorem low_range (m : ℕ) (hm : m < 2048) (h0 : 0 < m) : Nat.totient^[11] m = 1 := by
  rw [Function.iterate_succ_apply]
  apply iter_small 10
  · exact Nat.totient_pos.mpr h0
  · by_cases h2 : m ≤ 2
    · left; interval_cases m <;> simp [Nat.totient_two]
    · right; exact Nat.totient_even (by omega)
  · have := Nat.totient_le m
    omega

theorem below_2329 (m : ℕ) (hm : m < 2329) (h0 : 0 < m) : Nat.totient^[11] m = 1 := by
  by_cases hl : m < 2048
  · exact low_range m hl h0
  · by_cases hs : m % 2 = 0 ∨ m % 3 = 0 ∨ m % 5 = 0 ∨ m % 7 = 0
    · have hlt : Nat.totient m < 2048 := by
        rcases hs with h | h | h | h
        · exact small_factor_bound m 2 Nat.prime_two (by norm_num) (Nat.dvd_of_mod_eq_zero h) hm
        · exact small_factor_bound m 3 Nat.prime_three (by norm_num) (Nat.dvd_of_mod_eq_zero h) hm
        · exact small_factor_bound m 5 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h) hm
        · exact small_factor_bound m 7 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h) hm
      rw [Function.iterate_succ_apply]
      apply iter_small 10
      · exact Nat.totient_pos.mpr h0
      · right; exact Nat.totient_even (by omega)
      · simpa using hlt
    · push Not at hs
      rw [tot_eq]
      exact high_rough m hm (by omega) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

theorem steps_2329 : steps 2329 = 12 := by
  unfold steps
  rw [tot_eq]
  apply le_antisymm
  · exact Nat.sInf_le chain_2329.1
  · apply le_csInf ⟨12, chain_2329.1⟩
    intro k hk
    by_contra hlt
    exact chain_2329.2 k (by omega) hk

theorem steps_le (m : ℕ) (hm : m < 2329) (h0 : 0 < m) : steps m ≤ 11 := by
  unfold steps
  exact Nat.sInf_le (below_2329 m hm h0)

theorem a13 : A007755 13 = 2329 := by
  unfold A007755
  apply le_antisymm
  · exact Nat.sInf_le (show 2329 ∈ {m : ℕ | 0 < m ∧ steps m = 13 - 1} from ⟨by norm_num, steps_2329⟩)
  · apply le_csInf ⟨2329, show 2329 ∈ {m : ℕ | 0 < m ∧ steps m = 13 - 1} from ⟨by norm_num, steps_2329⟩⟩
    rintro m ⟨h0, hs⟩
    by_contra hlt
    have := steps_le m (by omega) h0
    omega

end A293715Aux

open A293715Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293715.main) := by
  intro h
  have h13 := h 13 (by norm_num)
  rw [a13] at h13
  norm_num at h13
