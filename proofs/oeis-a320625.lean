import OMAStatements.S_oeis_a320625
import Mathlib

namespace OMA.Helpers
open OMA.S_oeis_a320625 Finset

/-- The nontrivial character mod 3. -/
def chi (d : ℕ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

/-- `(-1)^j` on the integers prime to 3. -/
def g (j : ℕ) : ℤ := if j % 3 = 0 then 0 else (-1) ^ j

theorem chi_sum3 (D : ℕ) : chi D + chi (D + 1) + chi (D + 2) = 0 := by
  have h : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases h with h | h | h
  · have h1 : (D + 1) % 3 = 1 := by omega
    have h2 : (D + 2) % 3 = 2 := by omega
    simp [chi, h, h1, h2]
  · have h1 : (D + 1) % 3 = 2 := by omega
    have h2 : (D + 2) % 3 = 0 := by omega
    simp [chi, h, h1, h2]
  · have h1 : (D + 1) % 3 = 0 := by omega
    have h2 : (D + 2) % 3 = 1 := by omega
    simp [chi, h, h1, h2]

theorem chi_periodic (x y : ℕ) (h : x % 3 = y % 3) : chi x = chi y := by
  unfold chi
  rw [h]

theorem boundary (c : ℕ → ℤ) (D : ℕ) :
    ∑ i ∈ range D, chi (i + 1) * (c i + 2 * c (i + 1) + c (i + 2))
      = c 0 + ∑ i ∈ range D, chi (i + 1) * c (i + 1) - chi (D + 1) * c D
        + chi D * c (D + 1) := by
  induction D with
  | zero => simp [chi]
  | succ D ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h := chi_sum3 D
    rw [show D + 1 + 1 = D + 2 from rfl]
    linear_combination (c (D + 1)) * h

theorem pascal2 (N e : ℕ) :
    (2 * N + 2).choose (N + e + 2)
      = (2 * N).choose (N + e) + 2 * (2 * N).choose (N + (e + 1))
        + (2 * N).choose (N + (e + 2)) := by
  have a1 : (2 * N + 2).choose (N + e + 2)
      = (2 * N + 1).choose (N + e + 1) + (2 * N + 1).choose (N + e + 2) :=
    Nat.choose_succ_succ' _ _
  have a2 : (2 * N + 1).choose (N + e + 1)
      = (2 * N).choose (N + e) + (2 * N).choose (N + (e + 1)) := Nat.choose_succ_succ' _ _
  have a3 : (2 * N + 1).choose (N + e + 2)
      = (2 * N).choose (N + (e + 1)) + (2 * N).choose (N + (e + 2)) :=
    Nat.choose_succ_succ' _ _
  rw [a1, a2, a3]
  ring

/-- The one-sided twisted row sum. -/
def T (N : ℕ) : ℤ := ∑ i ∈ range N, chi (i + 1) * (((2 * N).choose (N + i + 1) : ℕ) : ℤ)

theorem T_succ (N : ℕ) : T (N + 1) = T N + (((2 * N).choose N : ℕ) : ℤ) := by
  unfold T
  have hb := boundary (fun e => (((2 * N).choose (N + e) : ℕ) : ℤ)) (N + 1)
  have hstep : ∀ i ∈ range (N + 1),
      chi (i + 1) * (((2 * (N + 1)).choose (N + 1 + i + 1) : ℕ) : ℤ)
        = chi (i + 1) * ((((2 * N).choose (N + i) : ℕ) : ℤ)
            + 2 * (((2 * N).choose (N + (i + 1)) : ℕ) : ℤ)
            + (((2 * N).choose (N + (i + 2)) : ℕ) : ℤ)) := by
    intro i _
    have h := pascal2 N i
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, show N + 1 + i + 1 = N + i + 2 by ring, h]
    push_cast
    ring
  rw [Finset.sum_congr rfl hstep, hb, Finset.sum_range_succ]
  have z1 : (2 * N).choose (N + (N + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have z2 : (2 * N).choose (N + (N + 1 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [z1, z2, Nat.cast_zero, mul_zero, add_zero, sub_zero]
  rw [add_comm]
  rfl

theorem T_eq (N : ℕ) : T N = ∑ k ∈ range N, (((2 * k).choose k : ℕ) : ℤ) := by
  induction N with
  | zero => simp [T]
  | succ N ih => rw [T_succ, ih, Finset.sum_range_succ]

theorem T_row (M Q : ℕ) (hQ : 2 * M = Q + 1) (hM : M % 3 = 2) :
    T M = -∑ e ∈ range M, chi (M + e) * ((Q.choose (M + e) : ℕ) : ℤ) := by
  unfold T
  rw [hQ, ← Finset.sum_neg_distrib]
  have h1 : ∀ i ∈ range M, chi (i + 1) * (((Q + 1).choose (M + i + 1) : ℕ) : ℤ)
      = chi (i + 1) * ((Q.choose (M + i) : ℕ) : ℤ)
        + chi (i + 1) * ((Q.choose (M + (i + 1)) : ℕ) : ℤ) := by
    intro i _
    rw [Nat.choose_succ_succ', Nat.add_assoc M i 1]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ range M, chi (i + 1) * ((Q.choose (M + (i + 1)) : ℕ) : ℤ)
      = ∑ e ∈ range M, chi e * ((Q.choose (M + e) : ℕ) : ℤ) := by
    have h := Finset.sum_range_succ' (fun e => chi e * ((Q.choose (M + e) : ℕ) : ℤ)) M
    have hz : Q.choose (M + M) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have c0 : chi 0 = 0 := by simp [chi]
    rw [Finset.sum_range_succ] at h
    simp only [hz, c0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
    exact h.symm
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h3 := chi_sum3 e
  have h4 : chi (M + e) = chi (e + 2) := chi_periodic _ _ (by omega)
  rw [h4]
  linear_combination ((Q.choose (M + e) : ℕ) : ℤ) * h3

theorem choose_pred_mod (n i : ℕ) (hi : i < 3 ^ n) :
    ((((3 ^ n - 1).choose i : ℕ) : ℤ) - (-1) ^ i) % 3 = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ih' := ih (by omega)
    have h3 : 3 ∣ (3 ^ n).choose (i + 1) :=
      Nat.Prime.dvd_choose_pow Nat.prime_three (by omega) (by omega)
    have hp := Nat.choose_succ_succ' (3 ^ n - 1) i
    have e : 3 ^ n - 1 + 1 = 3 ^ n := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
    rw [e] at hp
    obtain ⟨q, hq⟩ := h3
    have hz : ((3 * q : ℕ) : ℤ) = (((3 ^ n - 1).choose i : ℕ) : ℤ)
        + (((3 ^ n - 1).choose (i + 1) : ℕ) : ℤ) := by
      rw [← hq, hp]
      push_cast
      ring
    push_cast at hz
    rw [pow_succ]
    omega

theorem term_mod (n j : ℕ) (hj1 : 1 ≤ j) (hjQ : j ≤ 3 ^ n) :
    (chi j * (((3 ^ n).choose j / 3 ^ n : ℕ) : ℤ) + g j) % 3 = 0 ∧
      chi j * (((3 ^ n).choose j : ℕ) : ℤ)
        = 3 ^ n * (chi j * (((3 ^ n).choose j / 3 ^ n : ℕ) : ℤ)) := by
  by_cases h3 : j % 3 = 0
  · have c0 : chi j = 0 := by simp [chi, h3]
    have g0 : g j = 0 := by simp [g, h3]
    simp [c0, g0]
  · have hQpos : 0 < 3 ^ n := by positivity
    have hcop : Nat.Coprime (3 ^ n) j :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
    have hmul : 3 ^ n * (3 ^ n - 1).choose (j - 1) = (3 ^ n).choose j * j := by
      have h := Nat.add_one_mul_choose_eq (3 ^ n - 1) (j - 1)
      rwa [Nat.sub_add_cancel hQpos, Nat.sub_add_cancel hj1] at h
    have hdvd : 3 ^ n ∣ (3 ^ n).choose j := hcop.dvd_of_dvd_mul_right ⟨_, hmul.symm⟩
    obtain ⟨t, ht⟩ := hdvd
    have hdiv : (3 ^ n).choose j / 3 ^ n = t := by
      rw [ht]
      exact Nat.mul_div_cancel_left t hQpos
    have htj : t * j = (3 ^ n - 1).choose (j - 1) := by
      have h : 3 ^ n * (t * j) = 3 ^ n * (3 ^ n - 1).choose (j - 1) := by
        rw [hmul, ht]
        ring
      exact Nat.eq_of_mul_eq_mul_left hQpos h
    have hmod := choose_pred_mod n (j - 1) (by omega)
    rw [← htj] at hmod
    push_cast at hmod
    rw [hdiv, ht]
    constructor
    · have hg : g j = -((-1 : ℤ) ^ (j - 1)) := by
        unfold g
        rw [if_neg h3]
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      rw [hg]
      generalize (-1 : ℤ) ^ (j - 1) = P at hmod ⊢
      have hj3 : j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hj3 with h | h
      · have c1 : chi j = 1 := by simp [chi, h]
        obtain ⟨q, hq⟩ : ∃ q, j = 3 * q + 1 := ⟨j / 3, by omega⟩
        have e : (t : ℤ) * (j : ℤ) = 3 * ((t : ℤ) * (q : ℤ)) + t := by
          rw [hq]
          push_cast
          ring
        rw [e] at hmod
        rw [c1]
        omega
      · have c1 : chi j = -1 := by simp [chi, h]
        obtain ⟨q, hq⟩ : ∃ q, j = 3 * q + 2 := ⟨j / 3, by omega⟩
        have e : (t : ℤ) * (j : ℤ) = 3 * ((t : ℤ) * (q : ℤ)) + 2 * t := by
          rw [hq]
          push_cast
          ring
        rw [e] at hmod
        rw [c1]
        omega
    · push_cast
      ring

theorem gsum (x : ℕ) :
    ∑ j ∈ range x, g j = if x % 6 = 2 then -1 else if x % 6 = 5 then 1 else 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (-1 : ℤ) ^ x = if x % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd x with he | ho
      · rw [he.neg_one_pow, if_pos (Nat.even_iff.mp he)]
      · rw [ho.neg_one_pow, if_neg (by have := Nat.odd_iff.mp ho; omega)]
    unfold g
    rw [hpow]
    split_ifs <;> omega

theorem pow3_mod12 (n : ℕ) :
    (Odd n → 3 ^ n % 12 = 3) ∧ (Even n → 0 < n → 3 ^ n % 12 = 9) := by
  have key : ∀ k : ℕ, 3 ^ (2 * k + 1) % 12 = 3 ∧ 3 ^ (2 * k + 2) % 12 = 9 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have e1 : 3 ^ (2 * (k + 1) + 1) = 3 ^ (2 * k + 1) * 9 := by ring
      have e2 : 3 ^ (2 * (k + 1) + 2) = 3 ^ (2 * k + 2) * 9 := by ring
      rw [e1, e2]
      omega
  constructor
  · rintro ⟨k, rfl⟩
    exact (key k).1
  · rintro ⟨k, hk⟩ hn
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : n = 2 * m + 2 := by omega
    rw [e]
    exact (key m).2

end OMA.Helpers

open OMA.Helpers OMA.S_oeis_a320625 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a320625.main := by
  intro n hn
  have h12 := pow3_mod12 n
  have hmod : 3 ^ n % 12 = 3 ∨ 3 ^ n % 12 = 9 := by
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inr (h12.2 he hn)
    · exact Or.inl (h12.1 ho)
  obtain ⟨M, hM⟩ : ∃ M, 3 ^ n + 1 = 2 * M := ⟨(3 ^ n + 1) / 2, by omega⟩
  have hM1 : (3 ^ n - 1) / 2 + 1 = M := by omega
  have hM3 : M % 3 = 2 := by omega
  have hs : ((s ((3 ^ n - 1) / 2) : ℕ) : ℤ) = T M := by
    unfold s
    rw [hM1, T_eq, Nat.cast_sum]
  have hrow := T_row M (3 ^ n) hM.symm hM3
  have hterm : ∀ e ∈ range M, chi (M + e) * (((3 ^ n).choose (M + e) : ℕ) : ℤ)
      = 3 ^ n * (chi (M + e) * (((3 ^ n).choose (M + e) / 3 ^ n : ℕ) : ℤ)) := by
    intro e he
    have he' := Finset.mem_range.mp he
    exact (term_mod n (M + e) (by omega) (by omega)).2
  have hterm3 : (3 : ℤ) ∣ ∑ e ∈ range M,
      (chi (M + e) * (((3 ^ n).choose (M + e) / 3 ^ n : ℕ) : ℤ) + g (M + e)) := by
    apply Finset.dvd_sum
    intro e he
    have he' := Finset.mem_range.mp he
    exact Int.dvd_of_emod_eq_zero (term_mod n (M + e) (by omega) (by omega)).1
  rw [Finset.sum_add_distrib] at hterm3
  have hV : ∑ e ∈ range M, g (M + e)
      = (∑ j ∈ range (M + M), g j) - ∑ j ∈ range M, g j := by
    rw [Finset.sum_range_add]
    ring
  rw [hV, gsum, gsum] at hterm3
  have h2M : (M + M) % 6 = 4 := by omega
  have hTA : T M = 3 ^ n * (-∑ e ∈ range M,
      chi (M + e) * (((3 ^ n).choose (M + e) / 3 ^ n : ℕ) : ℤ)) := by
    rw [hrow, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  have han : ((a n : ℕ) : ℤ) = -∑ e ∈ range M,
      chi (M + e) * (((3 ^ n).choose (M + e) / 3 ^ n : ℕ) : ℤ) := by
    unfold a
    rw [Int.natCast_div, hs, hTA]
    push_cast
    exact Int.mul_ediv_cancel_left _ (by positivity)
  generalize (∑ e ∈ range M,
    chi (M + e) * (((3 ^ n).choose (M + e) / 3 ^ n : ℕ) : ℤ)) = B at hterm3 han
  constructor
  · intro ho
    have h3 := h12.1 ho
    have hM6 : M % 6 = 2 := by omega
    simp only [h2M, hM6] at hterm3
    norm_num at hterm3
    omega
  · intro he
    have h3 := h12.2 he hn
    have hM6 : M % 6 = 5 := by omega
    simp only [h2M, hM6] at hterm3
    norm_num at hterm3
    omega
