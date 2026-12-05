import OMAStatements.S_oeis_a391205
import Mathlib

/-! Reduction oeis-a391205.R1 of A391205 (least k with a digit 7 in n^k; conjecture: a(n) <= 15,
a(n) = -1 iff n is a power of 10, a(n) = 15 iff n = 2 * 10^j).

Proved here:
* a(10^j) = -1 and a(2 * 10^j) = 15 exactly (the two easy directions of the two iffs, including
  minimality of 15 for 2 * 10^j);
* trailing zeros do not matter: writing n = 10^j * m with 10 not dividing m, the digit 7 occurs in
  n^k iff it occurs in m^k, so all three claims for n follow from one bounded statement about m;
* that bounded statement (some k <= 14 with a digit 7 in m^k, for m >= 3 not divisible by 10)
  whenever a 7 already shows among the last six digits of some m^k with k <= 14, which is a
  condition on m mod 10^6 only.

Left over: the residue classes m mod 10^6 whose powers m^1..m^14 show no 7 in the last six digits,
split by parity: m odd (H1) and m even (H2). -/

namespace OMA.R_oeis_a391205_R1

/-- Odd `m`: if the last six digits of `m^k`, `k ≤ 14`, show no 7, some `m^k` still has a 7. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 ≠ 0 → m % 2 = 1 →
  (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m ^ k / 10 ^ i % 10 ≠ 7) →
  ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

/-- Even `m` not divisible by 10: same statement. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 ≠ 0 → m % 2 = 0 →
  (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m ^ k / 10 ^ i % 10 ≠ 7) →
  ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

lemma mem7 : ∀ (i m : ℕ), m / 10 ^ i % 10 = 7 → 7 ∈ Nat.digits 10 m := by
  intro i
  induction i with
  | zero =>
    intro m h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hm]
    simp at h
    rw [h]
    simp
  | succ i ih =>
    intro m h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hm]
    refine List.mem_cons_of_mem _ (ih _ ?_)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

lemma dz (j m : ℕ) (hm : 0 < m) :
    7 ∈ Nat.digits 10 (10 ^ j * m) ↔ 7 ∈ Nat.digits 10 m := by
  rw [Nat.digits_base_pow_mul (by norm_num) hm]
  simp [List.mem_append, List.mem_replicate]

lemma F1 (j k : ℕ) : 7 ∉ Nat.digits 10 ((10 ^ j) ^ k) := by
  intro h
  rw [← pow_mul] at h
  have h' : 7 ∈ Nat.digits 10 (10 ^ (j * k) * 1) := by rwa [mul_one]
  have := (dz (j * k) 1 one_pos).mp h'
  revert this
  first | norm_num | simp

lemma two_small : ∀ k : ℕ, k < 15 → 7 ∉ Nat.digits 10 (2 ^ k) := by
  intro k hk
  interval_cases k <;> first | norm_num | simp

lemma F2a (j k : ℕ) (hk : k < 15) : 7 ∉ Nat.digits 10 ((2 * 10 ^ j) ^ k) := by
  intro h
  rw [mul_pow, ← pow_mul, mul_comm (2 ^ k) _] at h
  exact two_small k hk ((dz (j * k) (2 ^ k) (by positivity)).mp h)

lemma F2b (j : ℕ) : 7 ∈ Nat.digits 10 ((2 * 10 ^ j) ^ 15) := by
  rw [mul_pow, ← pow_mul, mul_comm (2 ^ 15) _]
  exact (dz (j * 15) (2 ^ 15) (by positivity)).mpr (mem7 2 _ (by norm_num))

open Classical in
lemma a_spec (n : ℕ) :
    ((¬ ∃ k : ℕ, 7 ∈ Nat.digits 10 (n ^ k)) ∧ OMA.S_oeis_a391205.a n = -1) ∨
    (∃ k : ℕ, OMA.S_oeis_a391205.a n = (k : ℤ) ∧ 7 ∈ Nat.digits 10 (n ^ k) ∧
      ∀ j, j < k → 7 ∉ Nat.digits 10 (n ^ j)) := by
  unfold OMA.S_oeis_a391205.a
  split_ifs with h
  · right
    refine ⟨_, rfl, ?_, ?_⟩
    · first | exact Nat.find_spec h | convert Nat.find_spec h
    · intro j hj
      first | exact Nat.find_min h hj | convert Nat.find_min h hj
  · left
    exact ⟨h, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391205.main := by
  intro h1 h2 n hn
  have key : (∃ j : ℕ, n = 10 ^ j) ∨ (∃ j : ℕ, n = 2 * 10 ^ j) ∨
      (∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (n ^ k)) := by
    obtain ⟨j, m, hm, rfl⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 10 (by norm_num)
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hm
      · exact h
    by_cases m1 : m = 1
    · left; exact ⟨j, by rw [m1, mul_one]⟩
    by_cases m2 : m = 2
    · right; left; exact ⟨j, by rw [m2, mul_comm]⟩
    right; right
    have hm3 : 3 ≤ m := by omega
    have hm10 : m % 10 ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
    have red : (∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)) →
        ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10 ^ j * m) ^ k) := by
      rintro ⟨k, hk, h7⟩
      refine ⟨k, hk, ?_⟩
      rw [mul_pow, ← pow_mul]
      exact (dz _ _ (by positivity)).mpr h7
    apply red
    by_cases hw : ∃ k, k ≤ 14 ∧ ∃ i, i ≤ 5 ∧ m ^ k / 10 ^ i % 10 = 7
    · obtain ⟨k, hk, i, _, h⟩ := hw
      exact ⟨k, hk, mem7 i _ h⟩
    · have hw' : ∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m ^ k / 10 ^ i % 10 ≠ 7 := by
        intro k hk i hi h
        exact hw ⟨k, hk, i, hi, h⟩
      rcases Nat.mod_two_eq_zero_or_one m with e | e
      · exact h2 m hm3 hm10 e hw'
      · exact h1 m hm3 hm10 e hw'
  rcases a_spec n with ⟨hP, ha⟩ | ⟨k, ha, hk7, hkmin⟩
  · have hpow : ∃ j : ℕ, n = 10 ^ j := by
      rcases key with h | ⟨j, rfl⟩ | ⟨k, _, h⟩
      · exact h
      · exact absurd ⟨15, F2b j⟩ hP
      · exact absurd ⟨k, h⟩ hP
    refine ⟨by rw [ha]; norm_num, ⟨fun _ => hpow, fun _ => ha⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [ha] at h; norm_num at h
    · obtain ⟨j, rfl⟩ := h
      exact absurd ⟨15, F2b j⟩ hP
  · have hnp : ¬ ∃ j : ℕ, n = 10 ^ j := by
      rintro ⟨j, rfl⟩
      exact F1 j k hk7
    have hcase : (k = 15 ∧ ∃ j : ℕ, n = 2 * 10 ^ j) ∨ (k ≤ 14 ∧ ¬ ∃ j : ℕ, n = 2 * 10 ^ j) := by
      rcases key with h | ⟨j, rfl⟩ | ⟨k', hk', h⟩
      · exact absurd h hnp
      · left
        refine ⟨?_, j, rfl⟩
        have h1' : ¬ k < 15 := fun hlt => F2a j k hlt hk7
        have h2' : ¬ 15 < k := fun hlt => hkmin 15 hlt (F2b j)
        omega
      · right
        have hkk : k ≤ k' := by
          by_contra hc
          exact hkmin k' (by omega) h
        refine ⟨by omega, ?_⟩
        rintro ⟨j, rfl⟩
        exact F2a j k' (by omega) h
    rcases hcase with ⟨hk15, hj⟩ | ⟨hk14, hnj⟩
    · refine ⟨by rw [ha, hk15]; norm_num, ⟨fun h => ?_, fun h => absurd h hnp⟩,
        ⟨fun _ => hj, fun _ => by rw [ha, hk15]; norm_num⟩⟩
      rw [ha] at h; omega
    · refine ⟨by rw [ha]; omega, ⟨fun h => ?_, fun h => absurd h hnp⟩,
        ⟨fun h => ?_, fun h => absurd h hnj⟩⟩
      · rw [ha] at h; omega
      · rw [ha] at h; omega

end OMA.R_oeis_a391205_R1
