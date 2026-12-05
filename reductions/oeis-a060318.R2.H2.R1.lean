import OMAReductions.R_oeis_a060318_R2
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq

/-!
A sum of distinct powers of three has no digit 2 in base three.
The first 28 digits of 2^n - 1 rule out every exponent from 9 through 8191.
For the tail, the first ten digits depend only on n modulo 39366. An admissible exponent
must pass this modular test, in addition to the original hypotheses.
-/

namespace OMA.R_oeis_a060318_R2_H2_R1

open Finset

private def clean : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => (n % 3 != 2) && clean k (n / 3)

private def shift (s : Finset ℕ) : Finset ℕ := (s.erase 0).image (· - 1)

private lemma sum_shift (s : Finset ℕ) :
    (∑ i ∈ s, 3 ^ i) = (if 0 ∈ s then 1 else 0) + 3 * ∑ i ∈ shift s, 3 ^ i := by
  have e : (∑ i ∈ s.erase 0, 3 ^ i) = 3 * ∑ i ∈ shift s, 3 ^ i := by
    unfold shift
    rw [Finset.mul_sum, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      have hp : 0 < i := Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
      calc
        (3 : ℕ) ^ i = 3 ^ ((i - 1) + 1) := by congr 1; omega
        _ = 3 * 3 ^ (i - 1) := pow_succ' 3 (i - 1)
    · intro i hi j hj he
      have hi' := (Finset.mem_erase.mp hi).1
      have hj' := (Finset.mem_erase.mp hj).1
      dsimp only at he
      omega
  by_cases h : 0 ∈ s
  · rw [← e, if_pos h]
    have ht := Finset.sum_erase_add s (fun i : ℕ => 3 ^ i) h
    simp only [pow_zero] at ht
    omega
  · rw [← e, if_neg h, Finset.erase_eq_of_notMem h, zero_add]

private lemma clean_sum (k : ℕ) (s : Finset ℕ) : clean k (∑ i ∈ s, 3 ^ i) = true := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [sum_shift s]
    let a : ℕ := if 0 ∈ s then 1 else 0
    let b : ℕ := ∑ i ∈ shift s, 3 ^ i
    have ha : a < 2 := by dsimp [a]; split <;> decide
    change clean (k+1) (a + 3 * b) = true
    have hm : (a + 3 * b) % 3 = a := by omega
    have hd : (a + 3 * b) / 3 = b := by omega
    have hn : a ≠ 2 := by omega
    simpa [clean, hm, hd, hn] using ih (shift s)

private lemma clean_mod (k n : ℕ) : clean k (n % 3 ^ k) = clean k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [clean, pow_succ']
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 _), Nat.mod_mul_right_div_self, ih]

private lemma pow_mod_sub_one (w n : ℕ) (hw : 0 < w) :
    (2 ^ n - 1) % (3 ^ w) = (2 ^ n % (3 ^ w)) - 1 := by
  let M := 3 ^ w
  let r := 2 ^ n % M
  have h3 : 3 ∣ M := by
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, w = t + 1 := ⟨w - 1, by omega⟩
    exact ⟨3^t, pow_succ' 3 t⟩
  have hr : 0 < r := by
    by_contra! hz
    have hm : M ∣ 2 ^ n := Nat.dvd_of_mod_eq_zero (by omega : r = 0)
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (h3.trans hm))
  have he : 2 ^ n - 1 = (r - 1) + M * (2 ^ n / M) := by
    have h := Nat.mod_add_div (2 ^ n) M
    change r + M * (2 ^ n / M) = 2 ^ n at h
    omega
  change (2 ^ n - 1) % M = r - 1
  rw [he, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ((Nat.sub_le r 1).trans_lt (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))))

private lemma passes (w n : ℕ) (hw : 0 < w) (s : Finset ℕ)
    (he : 2 ^ n = 1 + ∑ i ∈ s, 3 ^ i) : clean w (2 ^ n % (3 ^ w) - 1) = true := by
  rw [← pow_mod_sub_one w n hw, clean_mod]
  have hsum : 2 ^ n - 1 = ∑ i ∈ s, 3 ^ i := by omega
  rw [hsum]
  exact clean_sum w s

private def rejectRun (w : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | l+1, r => !(clean w (r - 1)) && rejectRun w l ((2 * r) % (3 ^ w))

private lemma step_remainder (w e : ℕ) :
    2 ^ (e + 1) % (3 ^ w) = (2 * (2 ^ e % (3 ^ w))) % (3 ^ w) := by
  rw [pow_succ']
  exact (Nat.mul_mod_mod 2 (2 ^ e) (3 ^ w)).symm

private lemma rejectRun_spec (w l e : ℕ) (h : rejectRun w l (2 ^ e % (3 ^ w)) = true) :
    ∀ j < l, clean w (2 ^ (e + j) % (3 ^ w) - 1) = false := by
  induction l generalizing e with
  | zero => omega
  | succ l ih =>
    simp only [rejectRun, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hx := h.2
      rw [← step_remainder] at hx
      have hj' := ih (e + 1) hx j (by omega)
      rwa [show e + 1 + j = e + (j + 1) by omega] at hj'

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private lemma checked :
    ∀ i : Fin 8, rejectRun 28 1024 (2 ^ (9 + 1024 * i.val) % 3 ^ 28) = true := by
  intro i
  fin_cases i <;> decide +kernel

private lemma beyond_search (s : Finset ℕ) (n : ℕ) (hn : 8 < n)
    (h : 2 ^ n = 1 + ∑ i ∈ s, 3 ^ i) : 8192 ≤ n := by
  by_contra! small
  let i : Fin 8 := ⟨(n - 9) / 1024, by omega⟩
  let j := (n - 9) % 1024
  have e : 9 + 1024 * i.val + j = n := by dsimp [i, j]; omega
  have no := rejectRun_spec 28 1024 (9 + 1024 * i.val) (checked i) j (by dsimp [j]; omega)
  rw [e] at no
  rw [passes 28 n (by decide) s h] at no
  contradiction

set_option maxRecDepth 18000 in
private lemma period : (2 : ℕ) ^ 39366 % 59049 = 1 := by decide +kernel

private lemma residue (n : ℕ) : (2 : ℕ) ^ n % 59049 = 2 ^ (n % 39366) % 59049 := by
  have hp : (2 : ℕ) ^ 39366 ≡ 1 [MOD 59049] := period
  have h := (Nat.ModEq.refl ((2 : ℕ) ^ (n % 39366))).mul (hp.pow (n / 39366))
  change (2 : ℕ) ^ n ≡ 2 ^ (n % 39366) [MOD 59049]
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using h

/-- Surviving even exponents after the finite range and the ten-digit test. -/
def H1 : Prop := ∀ (s : Finset ℕ) (n : ℕ), 5 ≤ s.card → s.card % 2 = 1 → 8192 ≤ n →
  n % 2 = 0 → clean 10 (2 ^ (n % 39366) % 59049 - 1) = true →
  2 ^ n ≠ 1 + ∑ i ∈ s, 3 ^ i

/-- Surviving odd exponents after the same test. -/
def H2 : Prop := ∀ (s : Finset ℕ) (n : ℕ), 5 ≤ s.card → s.card % 2 = 1 → 8192 ≤ n →
  n % 2 = 1 → clean 10 (2 ^ (n % 39366) % 59049 - 1) = true →
  2 ^ n ≠ 1 + ∑ i ∈ s, 3 ^ i

theorem main : H1 → H2 → OMA.R_oeis_a060318_R2.H2 := by
  intro he ho s n hs hodd hn h
  have hlarge := beyond_search s n hn h
  have pass := passes 10 n (by decide) s h
  change clean 10 (2 ^ n % 59049 - 1) = true at pass
  rw [residue] at pass
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · exact he s n hs hodd hlarge h0 pass h
  · exact ho s n hs hodd hlarge h1 pass h

end OMA.R_oeis_a060318_R2_H2_R1
