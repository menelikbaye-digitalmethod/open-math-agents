import OMAStatements.S_oeis_a068131
import Mathlib

-- Problem: A068131: triangular numbers with prescribed digit sum.
-- Upstream: formal-conjectures statements/oeis-a068131.lean:0 (declaration OMA.S_oeis_a068131.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
A disproof, at `t = 1`. A number with digit sum 1 is a power of 10, and `m * (m + 1) / 2 = 10 ^ k`
forces `m ≤ 4`: the coprime factors `m` and `m + 1` have product `2 ^ (k + 1) * 5 ^ k`, so one of
them is a multiple of `5 ^ k` and the other is at most `2 ^ (k + 1)`, which gives `k ≤ 1`. So only
finitely many triangular numbers have digit sum 1 (they are 1 and 10).
-/

namespace TriDigitProof

/-- A digit list with sum 0 has value 0, and one with sum 1 has value a power of 10. -/
lemma digit_list (l : List ℕ) :
    (l.sum = 0 → Nat.ofDigits 10 l = 0) ∧ (l.sum = 1 → ∃ k, Nat.ofDigits 10 l = 10 ^ k) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun h => by simp at h⟩
  | cons d l ih =>
    rw [List.sum_cons, Nat.ofDigits_cons]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hd : d = 0 := by omega
      have hl : l.sum = 0 := by omega
      rw [ih.1 hl, hd]
    · have hcases : (d = 1 ∧ l.sum = 0) ∨ (d = 0 ∧ l.sum = 1) := by omega
      rcases hcases with ⟨hd, hl⟩ | ⟨hd, hl⟩
      · exact ⟨0, by rw [ih.1 hl, hd]; norm_num⟩
      · obtain ⟨k, hk⟩ := ih.2 hl
        exact ⟨k + 1, by rw [hk, hd, pow_succ]; ring⟩

lemma pow_of_sum_one (N : ℕ) (h : (Nat.digits 10 N).sum = 1) : ∃ k, N = 10 ^ k := by
  obtain ⟨k, hk⟩ := (digit_list (Nat.digits 10 N)).2 h
  exact ⟨k, by rw [← hk, Nat.ofDigits_digits]⟩

lemma two_lt_five (k : ℕ) (hk : 2 ≤ k) : 2 ^ (k + 1) + 1 < 5 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have h2 : 5 ^ (k + 1) = 5 * 5 ^ k := by ring
    omega

lemma bound (m k : ℕ) (h : m * (m + 1) / 2 = 10 ^ k) : m ≤ 4 := by
  have hprod : m * (m + 1) = 2 ^ (k + 1) * 5 ^ k := by
    have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
    rw [h] at h1
    rw [← h1, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
    ring
  have h5 : 0 < 5 ^ k := by positivity
  have h2 : 0 < 2 ^ (k + 1) := by positivity
  have hdvd : 5 ^ k ∣ m * (m + 1) := ⟨2 ^ (k + 1), by rw [hprod]; ring⟩
  have hle : 5 ^ k ≤ 2 ^ (k + 1) + 1 := by
    by_cases hm : 5 ∣ m
    · have hcop : Nat.Coprime (5 ^ k) (m + 1) :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 (by omega))
      obtain ⟨a, ha⟩ := hcop.dvd_of_dvd_mul_right hdvd
      have hmul : 5 ^ k * (a * (m + 1)) = 5 ^ k * 2 ^ (k + 1) := by
        rw [← mul_assoc, ← ha, hprod]; ring
      have hq : a * (m + 1) = 2 ^ (k + 1) := Nat.eq_of_mul_eq_mul_left h5 hmul
      have ha0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with rfl | h0
        · rw [zero_mul] at hq; omega
        · exact h0
      have h3 : m + 1 ≤ a * (m + 1) := Nat.le_mul_of_pos_left _ ha0
      have h4 : 5 ^ k ≤ 5 ^ k * a := Nat.le_mul_of_pos_right _ ha0
      omega
    · have hcop : Nat.Coprime (5 ^ k) m :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hm)
      obtain ⟨a, ha⟩ := hcop.dvd_of_dvd_mul_left hdvd
      have hmul : 5 ^ k * (m * a) = 5 ^ k * 2 ^ (k + 1) := by
        have h6 : 5 ^ k * (m * a) = m * (m + 1) := by rw [ha]; ring
        rw [h6, hprod]; ring
      have hq : m * a = 2 ^ (k + 1) := Nat.eq_of_mul_eq_mul_left h5 hmul
      have ha0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with rfl | h0
        · rw [mul_zero] at hq; omega
        · exact h0
      have h3 : m ≤ m * a := Nat.le_mul_of_pos_right _ ha0
      have h4 : 5 ^ k ≤ 5 ^ k * a := Nat.le_mul_of_pos_right _ ha0
      omega
  have hk : k ≤ 1 := by
    by_contra hk
    have := two_lt_five k (by omega)
    omega
  have h10 : 2 ^ (k + 1) * 5 ^ k ≤ 20 := by
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> norm_num
  by_contra hm
  have h5m : 5 ≤ m := by omega
  have : 5 * 6 ≤ m * (m + 1) := Nat.mul_le_mul h5m (by omega)
  omega

end TriDigitProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068131.main) := by
  intro H
  refine H 1 le_rfl ((Set.finite_Iic 4).subset ?_)
  intro m hm
  have hm' : (Nat.digits 10 (m * (m + 1) / 2)).sum = 1 := by simpa using hm
  obtain ⟨k, hk⟩ := TriDigitProof.pow_of_sum_one _ hm'
  exact TriDigitProof.bound m k hk
