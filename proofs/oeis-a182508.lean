import OMAStatements.S_oeis_a182508
import Mathlib

open OMA.S_oeis_a182508

private lemma a2 (n : ℕ) : a (n + 2) = (a n + a (n + 1) + (n + 2)) &&& (n + 2) := rfl

private lemma a_le : ∀ n, a n ≤ n
  | 0 | 1 => by simp [a]
  | n + 2 => by rw [a]; exact Nat.and_le_right

private lemma and_mod2 (x y : ℕ) : (x &&& y) % 2 = x % 2 &&& y % 2 := by
  simpa using @Nat.and_mod_two_pow x y 1

private lemma a_even : ∀ n, a (2 * n) % 2 = 0
  | 0 => by simp [a]
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, a, and_mod2, show (2 * n + 2) % 2 = 0 by omega, Nat.and_zero]

private lemma parity (n : ℕ) : a (4 * n + 1) % 2 = 1 ∧ a (4 * n + 3) % 2 = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h4 : a (4 * n + 4) % 2 = 0 := by simpa [show 2 * (2 * n + 2) = 4 * n + 4 by omega] using a_even (2 * n + 2)
    have h6 : a (4 * n + 6) % 2 = 0 := by simpa [show 2 * (2 * n + 3) = 4 * n + 6 by omega] using a_even (2 * n + 3)
    have h5 : a (4 * n + 5) % 2 = 1 := by
      rw [show 4 * n + 5 = (4 * n + 3) + 2 by omega, a, and_mod2]
      rw [show (a (4 * n + 3) + a (4 * n + 4) + (4 * n + 5)) % 2 = 1 by omega, show (4 * n + 5) % 2 = 1 by omega]; rfl
    refine ⟨by simpa [show 4 * (n + 1) + 1 = 4 * n + 5 by omega] using h5, ?_⟩
    rw [show 4 * (n + 1) + 3 = (4 * n + 5) + 2 by omega, a, and_mod2]
    rw [show (a (4 * n + 5) + a (4 * n + 6) + (4 * n + 7)) % 2 = 0 by omega, Nat.zero_and]

private lemma and_block (j x y c : ℕ) (hx : x < 2 ^ j) (hy : y < 2 ^ j) :
    (x + 2 ^ j * c) &&& (y + 2 ^ j) = (x &&& y) + 2 ^ j * (c % 2) := by
  have hP : 0 < 2 ^ j := by positivity
  have hA1 : (x + 2 ^ j * c) / 2 ^ j = c := by rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hx, zero_add]
  have hA2 : (x + 2 ^ j * c) % 2 ^ j = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hB1 : (y + 2 ^ j) / 2 ^ j = 1 := by simpa [Nat.div_eq_of_lt hy] using Nat.add_mul_div_left y 1 hP
  have hB2 : (y + 2 ^ j) % 2 ^ j = y := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have key := Nat.div_add_mod ((x + 2 ^ j * c) &&& (y + 2 ^ j)) (2 ^ j)
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, hA1, hA2, hB1, hB2, Nat.and_one_is_mod] at key
  linarith

private def f (e r : ℕ) : ℕ := if r = 0 then e else if r = 1 then 1 - e else 0

private lemma block (j : ℕ) (hj : 2 ≤ j) (e : ℕ) (he : e ≤ 1) (h0 : a (2 ^ j) = 2 ^ j * e) :
    ∀ m, 3 * m ≤ 2 ^ j → a (2 ^ j + m) = a m + 2 ^ j * f e (m % 3) := by
  have h4 : 4 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hj)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m with
    | 0 => simp [a, h0, f]
    | 1 =>
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
      have ht : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
      have ht1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ (t + 2) = Q + 1 := ⟨2 ^ (t + 2) - 1, by omega⟩
      have hQe : a Q % 2 = 0 := by simpa [show 4 * (2 ^ t - 1) + 3 = Q by omega] using (parity (2 ^ t - 1)).2
      have hQle := a_le Q
      have hQlt : a Q + 1 < 2 ^ (t + 2) := by
        have : a Q ≠ Q := by
          intro h
          have : Q % 2 = 1 := by omega
          omega
        omega
      rw [show 2 ^ (t + 2) + 1 = Q + 2 by omega, a2, show Q + 1 = 2 ^ (t + 2) by omega, h0,
          show a Q + 2 ^ (t + 2) * e + (Q + 2) = (a Q + 1) + 2 ^ (t + 2) * (e + 1) by
            rw [show Q + 2 = 2 ^ (t + 2) + 1 by omega]; ring,
          show Q + 2 = 1 + 2 ^ (t + 2) by omega, and_block (t + 2) _ _ _ hQlt (by omega),
          Nat.and_one_is_mod, show (a Q + 1) % 2 = 1 by omega]
      interval_cases e <;> simp [a, f]
    | m + 2 =>
      have ih0 := ih m (by omega) (by omega)
      have ih1 := ih (m + 1) (by omega) (by omega)
      have hx : a m + a (m + 1) + (m + 2) < 2 ^ j := by have := a_le m; have := a_le (m + 1); omega
      rw [show 2 ^ j + (m + 2) = (2 ^ j + m) + 2 by omega, a2, show 2 ^ j + m + 1 = 2 ^ j + (m + 1) by omega,
          ih0, ih1,
          show a m + 2 ^ j * f e (m % 3) + (a (m + 1) + 2 ^ j * f e ((m + 1) % 3)) + (2 ^ j + m + 2) =
            (a m + a (m + 1) + (m + 2)) + 2 ^ j * (f e (m % 3) + f e ((m + 1) % 3) + 1) by ring,
          show 2 ^ j + m + 2 = (m + 2) + 2 ^ j by omega, and_block j _ _ _ hx (by omega), ← a2]
      congr 2
      have hmod : m % 3 < 3 := Nat.mod_lt _ (by omega)
      rw [show (m + 1) % 3 = (m % 3 + 1) % 3 by omega, show (m + 2) % 3 = (m % 3 + 2) % 3 by omega]
      interval_cases m % 3 <;> interval_cases e <;> simp [f]

set_option maxRecDepth 100000 in
private lemma a_8 : a 8 = 0 := by decide

set_option maxRecDepth 100000 in
private lemma a_65 : a 65 = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a182508.main := by
  have inf_of (m : ℕ) (hm : 3 * m ≤ 256) (h3 : m % 3 = 2) : {n | a n = a m}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    have hp : 256 ≤ 2 ^ (N + 8) := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ N + 8))
    have hN : N < 2 ^ (N + 8) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨P, hP⟩ : ∃ P, 2 ^ (N + 8) = P + 2 := ⟨2 ^ (N + 8) - 2, by omega⟩
    have h0 : a (2 ^ (N + 8)) = 2 ^ (N + 8) * (Nat.testBit (a P + a (P + 1) + (P + 2)) (N + 8)).toNat := by
      rw [hP, a, ← hP, Nat.and_two_pow, mul_comm]
    refine ⟨2 ^ (N + 8) + m, ?_, by omega⟩
    show a (2 ^ (N + 8) + m) = a m
    rw [block (N + 8) (by omega) _ (Bool.toNat_le _) h0 m (by omega), h3]; simp [f]
  refine ⟨by simpa [a_8] using inf_of 8 (by omega) (by omega),
          by simpa [a_65] using inf_of 65 (by omega) (by omega), fun n k hk h => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have ht : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
  have ht1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have h3 : a n % 4 = 3 := by omega
  match n with
  | 0 | 1 => simp [a] at h3
  | m + 2 =>
    have h' : (a m + a (m + 1) + (m + 2)) % 4 &&& (m + 2) % 4 = 3 := by
      simpa [a2, show (2 ^ 2 : ℕ) = 4 by rfl] using (@Nat.and_mod_two_pow (a m + a (m + 1) + (m + 2)) (m + 2) 2).symm.trans h3
    have key : ∀ u < 4, ∀ v < 4, u &&& v = 3 → v = 3 := by decide
    have hv := key _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h'
    have := (parity ((m + 2) / 4)).2
    rw [show 4 * ((m + 2) / 4) + 3 = m + 2 by omega] at this
    omega
