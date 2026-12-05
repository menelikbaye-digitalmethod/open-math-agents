import OMAReductions.R_OeisA110475_conjecture_R1
import Mathlib.Data.Nat.Log

/-!
An index with one written symbol can be a proper prime power or a
product of two primes. Multiplying a sum of two primes by any prime
therefore gives a represented index. The finite range is checked
by explicit sum witnesses and the original factorization definition.
-/

namespace OMA.R_OeisA110475_conjecture_R1_H1_R1

open OeisA110475

private theorem index_pow {p e : ℕ} (prime : p.Prime) (exponent : 2 ≤ e) :
    a (p ^ e) = 1 := by
  unfold a
  rw [prime.factorization_pow]
  simp [Finset.filter_singleton, show e ≠ 0 by omega, show 1 < e by omega]

private theorem index_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    a (p * q) = 1 := by
  by_cases eq : p = q
  · subst q
    simpa [pow_two] using index_pow hp (show 2 ≤ 2 by decide)
  unfold a
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization]
  let f : ℕ →₀ ℕ := Finsupp.single p 1 + Finsupp.single q 1
  change f.support.card - 1 + (f.support.filter fun i => 1 < f i).card = 1
  have atLeft : f p = 1 := by simp [f, eq]
  have atRight : f q = 1 := by simp [f, Ne.symm eq]
  have support : f.support = {p, q} := by
    ext i
    rw [Finsupp.mem_support_iff]
    by_cases h1 : i = p
    · subst i
      simp [atLeft]
    by_cases h2 : i = q
    · subst i
      simp [atRight]
    simp [f, h1, h2]
  have noCaret : (f.support.filter fun i => 1 < f i) = ∅ := by
    rw [support]
    simp [Finset.filter_insert, Finset.filter_singleton, atLeft, atRight]
  rw [noCaret, support]
  simp [eq]

private def admissible (n : ℕ) : Bool :=
  let p := n.minFac
  let e := Nat.log p n
  decide (1 < n) && (decide (n / p).Prime || decide (2 ≤ e ∧ p ^ e = n))

private theorem admissible_sound {n : ℕ} (h : admissible n = true) : a n = 1 := by
  obtain ⟨hn, reason⟩ := Bool.and_eq_true_iff.mp h
  have hp := Nat.minFac_prime (by have := of_decide_eq_true hn; omega : n ≠ 1)
  rcases Bool.or_eq_true_iff.mp reason with product | power
  · have eq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    rw [← eq]
    exact index_product hp (of_decide_eq_true product)
  · obtain ⟨exponent, eq⟩ := of_decide_eq_true power
    rw [← eq]
    exact index_pow hp exponent

private theorem from_common_prime {m p r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (eq : m = p * (r + s)) :
    ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y :=
  ⟨p * r, p * s, index_product hp hr, index_product hp hs, eq.trans (Nat.mul_add _ _ _)⟩

private def covering : List ℕ := [4, 15, 21, 10, 86, 25, 203, 16, 161, 6, 8, 26, 57]

private theorem covering_checked : covering.all admissible = true := by decide +kernel

private def checkPair (n idx : ℕ) : Bool :=
  match covering[idx]? with
  | none => false
  | some x => decide (x ≤ n) && admissible (n - x)

private theorem pair_sound {n idx : ℕ} (h : checkPair n idx = true) :
    ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ n = x + y := by
  unfold checkPair at h
  split at h
  · contradiction
  rename_i x eq
  have member : x ∈ covering := List.mem_iff_getElem?.mpr ⟨idx, eq⟩
  obtain ⟨le, right⟩ := Bool.and_eq_true_iff.mp h
  have hx : a x = 1 := admissible_sound (List.all_eq_true.mp covering_checked x member)
  exact ⟨x, n - x, hx, admissible_sound right,
    (Nat.add_sub_of_le (of_decide_eq_true le)).symm⟩

private def checkedAt (n idx : ℕ) : Bool :=
  decide (n = 0 ∨ n ∈ exceptionalSet) || checkPair n idx

private def Represents (m : ℕ) : Prop :=
  ∃ x y : ℕ, a x = 1 ∧ a y = 1 ∧ m = x + y

private def Covers (start len : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → n < start + len → 0 < n → n ∉ exceptionalSet → Represents n

private def checkChoices (start : ℕ) : List ℕ → Bool
  | [] => true
  | idx :: rest => checkedAt start idx && checkChoices (start + 1) rest

private theorem verify_choices (start : ℕ) (choices : List ℕ)
    (verified : checkChoices start choices = true) : Covers start choices.length := by
  induction choices generalizing start with
  | nil =>
      intro n lower upper
      simp at upper
      omega
  | cons idx rest ih =>
      intro n lower upper positive notExceptional
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp verified
      by_cases equal : n = start
      · subst n
        exact pair_sound (by simpa [checkedAt, positive.ne', notExceptional] using head)
      · exact ih (start + 1) tail n (by omega) (by simp at upper; omega) positive notExceptional

private theorem append_ranges {start first second : ℕ}
    (left : Covers start first) (right : Covers (start + first) second) :
    Covers start (first + second) := by
  intro n lower upper positive notExceptional
  by_cases within : n < start + first
  · exact left n lower within positive notExceptional
  · exact right n (by omega) (by omega) positive notExceptional

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_0_50 : Covers 0 50 :=
  verify_choices 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 3, 10, 0, 0, 0, 1, 7, 1, 1, 0, 0, 2, 9, 0, 0, 0, 3, 5, 5, 2, 0, 0, 0, 0, 1, 1, 0, 0, 3, 3, 2, 1, 1, 1] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_50_50 : Covers 50 50 :=
  verify_choices 50 [0, 5, 5, 0, 1, 0, 2, 5, 5, 0, 2, 0, 0, 5, 1, 3, 0, 2, 0, 0, 1, 5, 1, 0, 3, 3, 2, 1, 0, 1, 1, 0, 5, 2, 1, 0, 0, 3, 9, 0, 0, 0, 1, 7, 4, 0, 1, 0, 0, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_100_50 : Covers 100 50 :=
  verify_choices 100 [1, 1, 1, 2, 3, 3, 1, 2, 1, 1, 0, 4, 2, 4, 2, 0, 2, 9, 4, 0, 4, 1, 0, 0, 4, 0, 0, 0, 3, 0, 1, 3, 0, 0, 1, 3, 1, 0, 0, 2, 1, 4, 2, 1, 1, 0, 0, 0, 1, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_150_50 : Covers 150 50 :=
  verify_choices 150 [0, 3, 3, 3, 2, 2, 1, 1, 1, 0, 1, 1, 0, 0, 2, 0, 2, 2, 3, 3, 0, 3, 4, 0, 1, 7, 1, 4, 12, 2, 2, 0, 0, 5, 1, 7, 5, 0, 3, 0, 2, 0, 1, 1, 5, 3, 8, 3, 0, 2] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_200_50 : Covers 200 50 :=
  verify_choices 200 [1, 4, 1, 5, 2, 0, 0, 0, 2, 0, 0, 3, 3, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 2, 1, 1, 0, 3, 1, 1, 1, 2, 1, 6, 2, 0, 2, 0, 2, 5, 4, 3, 5, 0, 8, 6] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_250_50 : Covers 250 50 :=
  verify_choices 250 [1, 0, 1, 0, 6, 4, 2, 0, 0, 3, 0, 6, 1, 0, 1, 6, 0, 6, 1, 0, 2, 0, 3, 4, 1, 2, 8, 1, 0, 5, 1, 5, 0, 2, 3, 6, 2, 4, 2, 1, 5, 0, 4, 0, 6, 0, 6, 3, 6, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_300_50 : Covers 300 50 :=
  verify_choices 300 [4, 3, 0, 0, 1, 0, 0, 0, 2, 0, 1, 3, 2, 0, 1, 3, 1, 1, 0, 2, 1, 4, 2, 0, 1, 0, 2, 0, 5, 1, 0, 0, 6, 0, 1, 2, 1, 3, 0, 0, 2, 1, 1, 0, 1, 0, 5, 0, 2, 1] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_350_50 : Covers 350 50 :=
  verify_choices 350 [0, 3, 5, 3, 1, 2, 1, 7, 1, 0, 2, 1, 0, 8, 2, 0, 0, 2, 3, 0, 1, 3, 3, 1, 7, 0, 1, 1, 7, 2, 1, 0, 2, 2, 4, 0, 0, 3, 4, 4, 0, 3, 1, 7, 10, 0, 1, 0, 0, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_400_50 : Covers 400 50 :=
  verify_choices 400 [4, 1, 0, 2, 3, 3, 1, 0, 1, 1, 1, 0, 2, 1, 2, 0, 2, 0, 1, 0, 4, 0, 1, 3, 2, 3, 0, 3, 1, 4, 1, 0, 1, 7, 2, 8, 2, 1, 2, 8, 5, 0, 1, 2, 4, 10, 6, 3, 2, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_450_50 : Covers 450 50 :=
  verify_choices 450 [0, 0, 1, 7, 10, 0, 3, 0, 0, 6, 1, 1, 0, 3, 3, 6, 1, 2, 1, 1, 0, 5, 2, 0, 2, 0, 3, 0, 5, 2, 4, 1, 0, 3, 1, 0, 0, 2, 1, 0, 2, 3, 2, 0, 2, 3, 1, 0, 5, 2] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_500_50 : Covers 500 50 :=
  verify_choices 500 [1, 0, 2, 2, 1, 0, 0, 3, 1, 0, 2, 3, 1, 4, 2, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 3, 1, 1, 7, 1, 0, 0, 1, 0, 1, 2, 2, 0, 2, 0, 2, 0, 0, 3, 1, 3, 0, 0, 1, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_550_50 : Covers 550 50 :=
  verify_choices 550 [1, 5, 1, 1, 2, 0, 2, 0, 0, 2, 1, 3, 5, 0, 2, 6, 0, 4, 1, 0, 0, 4, 2, 10, 1, 2, 3, 0, 5, 4, 1, 1, 7, 0, 5, 0, 2, 0, 1, 3, 0, 3, 9, 0, 1, 0, 1, 4, 1, 3] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_600_50 : Covers 600 50 :=
  verify_choices 600 [2, 0, 2, 4, 1, 4, 1, 2, 5, 11, 2, 5, 1, 4, 5, 0, 5, 9, 0, 4, 6, 3, 5, 4, 3, 6, 0, 0, 4, 0, 0, 4, 2, 0, 8, 2, 3, 0, 0, 0, 1, 1, 7, 2, 1, 3, 2, 2, 1, 1] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_650_50 : Covers 650 50 :=
  verify_choices 650 [1, 4, 4, 0, 2, 2, 2, 6, 5, 0, 5, 6, 8, 8, 1, 3, 0, 4, 9, 4, 1, 0, 3, 0, 5, 0, 2, 1, 0, 3, 5, 3, 1, 0, 1, 0, 1, 5, 2, 0, 2, 0, 2, 0, 1, 2, 1, 3, 0, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_700_50 : Covers 700 50 :=
  verify_choices 700 [1, 0, 0, 0, 1, 3, 2, 0, 2, 1, 0, 0, 1, 1, 1, 2, 2, 0, 1, 2, 2, 0, 0, 3, 2, 0, 8, 0, 1, 6, 6, 3, 1, 0, 2, 0, 1, 7, 0, 2, 6, 0, 2, 5, 1, 6, 1, 3, 4, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_750_50 : Covers 750 50 :=
  verify_choices 750 [0, 9, 1, 0, 5, 2, 3, 0, 2, 0, 1, 1, 0, 3, 1, 3, 2, 0, 1, 6, 0, 0, 8, 1, 2, 0, 2, 3, 1, 2, 4, 1, 0, 0, 2, 0, 1, 2, 2, 0, 8, 3, 2, 0, 1, 0, 1, 0, 0, 2] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_800_50 : Covers 800 50 :=
  verify_choices 800 [1, 3, 2, 0, 1, 7, 0, 0, 1, 1, 2, 0, 2, 3, 1, 2, 5, 0, 1, 0, 2, 0, 0, 2, 2, 3, 6, 3, 1, 6, 1, 4, 1, 1, 2, 0, 2, 6, 2, 0, 5, 3, 0, 5, 4, 0, 0, 0, 3, 4] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_850_50 : Covers 850 50 :=
  verify_choices 850 [1, 3, 2, 0, 7, 0, 1, 1, 1, 2, 5, 3, 2, 2, 1, 4, 0, 4, 5, 0, 0, 4, 2, 0, 5, 0, 3, 1, 7, 3, 1, 1, 0, 0, 1, 4, 1, 2, 3, 3, 0, 5, 2, 0, 1, 7, 3, 0, 6, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_900_50 : Covers 900 50 :=
  verify_choices 900 [2, 1, 0, 0, 1, 0, 6, 2, 1, 0, 1, 3, 11, 1, 1, 3, 1, 0, 0, 2, 1, 0, 2, 3, 3, 0, 0, 0, 1, 1, 0, 3, 1, 3, 2, 2, 1, 0, 0, 5, 6, 1, 2, 0, 2, 9, 5, 0, 1, 1] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_950_50 : Covers 950 50 :=
  verify_choices 950 [7, 4, 4, 0, 1, 0, 6, 4, 1, 0, 2, 3, 0, 0, 1, 0, 1, 7, 3, 0, 1, 3, 2, 1, 1, 3, 1, 0, 0, 2, 1, 4, 2, 0, 3, 4, 0, 4, 1, 0, 5, 4, 3, 0, 1, 2, 6, 0, 5, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1000_50 : Covers 1000 50 :=
  verify_choices 1000 [1, 7, 0, 2, 1, 3, 2, 0, 1, 4, 0, 0, 4, 1, 2, 0, 2, 3, 1, 2, 4, 1, 0, 5, 2, 4, 1, 2, 0, 4, 8, 0, 2, 1, 3, 4, 5, 3, 6, 1, 7, 0, 1, 5, 4, 0, 0, 0, 2, 5] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1050_50 : Covers 1050 50 :=
  verify_choices 1050 [0, 0, 1, 3, 6, 10, 1, 1, 1, 0, 4, 0, 1, 0, 2, 3, 5, 2, 2, 3, 1, 0, 1, 7, 1, 4, 2, 0, 2, 4, 2, 0, 1, 0, 4, 0, 0, 3, 1, 3, 10, 3, 1, 4, 1, 7, 1, 1, 0, 11] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1100_50 : Covers 1100 50 :=
  verify_choices 1100 [2, 6, 2, 0, 3, 0, 5, 5, 6, 1, 4, 3, 8, 4, 1, 0, 1, 6, 0, 0, 2, 3, 2, 0, 3, 0, 1, 4, 4, 1, 0, 3, 2, 4, 1, 2, 1, 0, 12, 0, 2, 0, 0, 0, 5, 0, 0, 2, 1, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1150_50 : Covers 1150 50 :=
  verify_choices 1150 [1, 0, 1, 0, 1, 3, 1, 1, 0, 2, 1, 0, 1, 0, 1, 4, 2, 3, 2, 0, 2, 0, 1, 0, 1, 2, 6, 3, 0, 3, 1, 0, 1, 7, 1, 4, 2, 3, 2, 1, 0, 11, 1, 0, 5, 0, 3, 4, 2, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1200_50 : Covers 1200 50 :=
  verify_choices 1200 [4, 1, 0, 0, 1, 3, 0, 0, 3, 0, 1, 0, 2, 1, 1, 0, 2, 1, 0, 2, 1, 3, 1, 0, 2, 4, 1, 4, 2, 1, 0, 0, 2, 4, 1, 2, 3, 3, 0, 5, 2, 1, 0, 4, 3, 0, 6, 0, 2, 1] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1250_50 : Covers 1250 50 :=
  verify_choices 1250 [6, 0, 5, 1, 7, 2, 1, 0, 1, 0, 4, 0, 1, 3, 2, 0, 0, 0, 1, 7, 1, 0, 1, 3, 2, 0, 1, 0, 1, 7, 5, 3, 1, 2, 2, 4, 0, 5, 1, 0, 0, 4, 2, 4, 2, 3, 3, 0, 0, 8] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1300_50 : Covers 1300 50 :=
  verify_choices 1300 [1, 1, 6, 0, 3, 4, 2, 2, 1, 1, 0, 5, 4, 4, 1, 2, 3, 0, 5, 0, 2, 0, 0, 3, 4, 3, 0, 2, 1, 4, 1, 5, 1, 0, 2, 0, 2, 0, 2, 2, 5, 0, 5, 0, 1, 6, 1, 0, 1, 0] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1350_50 : Covers 1350 50 :=
  verify_choices 1350 [0, 0, 1, 0, 1, 0, 3, 3, 0, 0, 1, 0, 1, 7, 1, 3, 1, 0, 2, 1, 0, 4, 1, 0, 5, 0, 2, 6, 1, 3, 4, 1, 5, 0, 1, 4, 0, 0, 5, 0, 2, 0, 2, 0, 1, 0, 5, 0, 1, 3] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1400_50 : Covers 1400 50 :=
  verify_choices 1400 [1, 0, 1, 2, 1, 0, 0, 0, 1, 0, 2, 3, 1, 3, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 3, 1, 3, 3, 4, 1, 4, 1, 1, 7, 4, 2, 4, 2, 2, 4, 0, 0, 4, 6, 0, 6, 3, 3, 4] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1450_50 : Covers 1450 50 :=
  verify_choices 1450 [6, 3, 1, 1, 7, 4, 1, 4, 0, 2, 6, 0, 2, 5, 3, 0, 5, 3, 4, 0, 0, 3, 1, 0, 6, 2, 1, 0, 2, 3, 1, 0, 0, 3, 1, 6, 2, 2, 1, 4, 0, 4, 1, 1, 2, 11, 3, 4, 2, 2] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem covers_1500_1 : Covers 1500 1 :=
  verify_choices 1500 [8] (by decide +kernel)

private theorem covers_0_100 : Covers 0 100 := append_ranges covers_0_50 covers_50_50

private theorem covers_100_100 : Covers 100 100 := append_ranges covers_100_50 covers_150_50

private theorem covers_200_100 : Covers 200 100 := append_ranges covers_200_50 covers_250_50

private theorem covers_300_100 : Covers 300 100 := append_ranges covers_300_50 covers_350_50

private theorem covers_400_100 : Covers 400 100 := append_ranges covers_400_50 covers_450_50

private theorem covers_500_100 : Covers 500 100 := append_ranges covers_500_50 covers_550_50

private theorem covers_600_100 : Covers 600 100 := append_ranges covers_600_50 covers_650_50

private theorem covers_700_100 : Covers 700 100 := append_ranges covers_700_50 covers_750_50

private theorem covers_800_100 : Covers 800 100 := append_ranges covers_800_50 covers_850_50

private theorem covers_900_100 : Covers 900 100 := append_ranges covers_900_50 covers_950_50

private theorem covers_1000_100 : Covers 1000 100 := append_ranges covers_1000_50 covers_1050_50

private theorem covers_1100_100 : Covers 1100 100 := append_ranges covers_1100_50 covers_1150_50

private theorem covers_1200_100 : Covers 1200 100 := append_ranges covers_1200_50 covers_1250_50

private theorem covers_1300_100 : Covers 1300 100 := append_ranges covers_1300_50 covers_1350_50

private theorem covers_1400_100 : Covers 1400 100 := append_ranges covers_1400_50 covers_1450_50

private theorem covers_0_200 : Covers 0 200 := append_ranges covers_0_100 covers_100_100

private theorem covers_200_200 : Covers 200 200 := append_ranges covers_200_100 covers_300_100

private theorem covers_400_200 : Covers 400 200 := append_ranges covers_400_100 covers_500_100

private theorem covers_600_200 : Covers 600 200 := append_ranges covers_600_100 covers_700_100

private theorem covers_800_200 : Covers 800 200 := append_ranges covers_800_100 covers_900_100

private theorem covers_1000_200 : Covers 1000 200 := append_ranges covers_1000_100 covers_1100_100

private theorem covers_1200_200 : Covers 1200 200 := append_ranges covers_1200_100 covers_1300_100

private theorem covers_1400_101 : Covers 1400 101 := append_ranges covers_1400_100 covers_1500_1

private theorem covers_0_400 : Covers 0 400 := append_ranges covers_0_200 covers_200_200

private theorem covers_400_400 : Covers 400 400 := append_ranges covers_400_200 covers_600_200

private theorem covers_800_400 : Covers 800 400 := append_ranges covers_800_200 covers_1000_200

private theorem covers_1200_301 : Covers 1200 301 := append_ranges covers_1200_200 covers_1400_101

private theorem covers_0_800 : Covers 0 800 := append_ranges covers_0_400 covers_400_400

private theorem covers_800_701 : Covers 800 701 := append_ranges covers_800_400 covers_1200_301

private theorem covers_0_1501 : Covers 0 1501 := append_ranges covers_0_800 covers_800_701

private def CommonPrime (m : ℕ) : Prop :=
  ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ m = p * (r + s)

/-- The remaining even numbers with no common-prime representation. -/
def H1 : Prop := ∀ m : ℕ, 1500 < m → Even m → ¬ CommonPrime m → Represents m

/-- The remaining odd numbers with no common-prime representation. -/
def H2 : Prop := ∀ m : ℕ, 1500 < m → Odd m → ¬ CommonPrime m → Represents m

theorem main : H1 → H2 → OMA.R_OeisA110475_conjecture_R1.H1 := by
  intro coverEven coverOdd m positive notExceptional
  by_cases bounded : m ≤ 1500
  · exact covers_0_1501 m (by omega) (by omega) positive notExceptional
  by_cases common : CommonPrime m
  · obtain ⟨p, r, s, hp, hr, hs, eq⟩ := common
    exact from_common_prime hp hr hs eq
  rcases Nat.even_or_odd m with even | odd
  · exact coverEven m (by omega) even common
  · exact coverOdd m (by omega) odd common

end OMA.R_OeisA110475_conjecture_R1_H1_R1
