import OMAStatements.S_arxiv_1803_00324
import Mathlib

/-!
Proof for w = 2¹¹ · 11321 · 12583 · 13093 (the example of Remark 3.3), following the proof of
Theorem 3.1.1. Multiplicativity gives σ(w) = 4095 · 11322 · 12584 · 13094, so w is abundant
with Δ(w) = σ(w) − 2w = 43936. If a set of proper divisors summed to w, the remaining proper
divisors would sum to Δ(w). Every divisor of w up to 43936 is a power of two (these sum to at
most 4095) or one of p, 2p for p ∈ {p₁, p₂, p₃}, and no subset of those six numbers has sum in
[43936 − 4095, 43936]. For primitivity, w/2, w/p₁, w/p₂, w/p₃ are deficient, every proper
divisor of w divides one of them, and divisors of non-abundant numbers are not abundant.
-/

namespace OMA.Proof_arxiv_1803_00324

open Finset
open scoped Pointwise

theorem pr1 : Nat.Prime 11321 := by norm_num
theorem pr2 : Nat.Prime 12583 := by norm_num
theorem pr3 : Nat.Prime 13093 := by norm_num

theorem sum_mul_prime {a p : ℕ} (hp : p.Prime) (h : a.Coprime p) :
    ∑ d ∈ (a * p).divisors, d = (∑ d ∈ a.divisors, d) * (p + 1) := by
  rw [Nat.Coprime.sum_divisors_mul h, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  ring

theorem s210 : ∑ d ∈ (2 ^ 10).divisors, d = 2047 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]; decide

theorem s211 : ∑ d ∈ (2 ^ 11).divisors, d = 4095 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]; decide

/-- The number of the example. -/
def w : ℕ := 2 ^ 11 * 11321 * 12583 * 13093

theorem sw : ∑ d ∈ w.divisors, d = 4095 * 11322 * 12584 * 13094 := by
  unfold w
  rw [sum_mul_prime pr3 (by norm_num), sum_mul_prime pr2 (by norm_num),
    sum_mul_prime pr1 (by norm_num), s211]

theorem w_abundant : w.Abundant := by
  rw [Nat.abundant_iff_sum_divisors, sw]; unfold w; norm_num

theorem not_ab (N : ℕ) (s : ℕ) (hs : ∑ d ∈ N.divisors, d = s) (h : s ≤ 2 * N) :
    ¬ N.Abundant := by
  rw [Nat.abundant_iff_sum_divisors, hs]; omega

theorem na2 : ¬ (2 ^ 10 * 11321 * 12583 * 13093).Abundant := by
  apply not_ab _ (2047 * 11322 * 12584 * 13094) _ (by norm_num)
  rw [sum_mul_prime pr3 (by norm_num), sum_mul_prime pr2 (by norm_num),
    sum_mul_prime pr1 (by norm_num), s210]

theorem na3 : ¬ (2 ^ 11 * 12583 * 13093).Abundant := by
  apply not_ab _ (4095 * 12584 * 13094) _ (by norm_num)
  rw [sum_mul_prime pr3 (by norm_num), sum_mul_prime pr2 (by norm_num), s211]

theorem na4 : ¬ (2 ^ 11 * 11321 * 13093).Abundant := by
  apply not_ab _ (4095 * 11322 * 13094) _ (by norm_num)
  rw [sum_mul_prime pr3 (by norm_num), sum_mul_prime pr1 (by norm_num), s211]

theorem na5 : ¬ (2 ^ 11 * 11321 * 12583).Abundant := by
  apply not_ab _ (4095 * 11322 * 12584) _ (by norm_num)
  rw [sum_mul_prime pr2 (by norm_num), sum_mul_prime pr1 (by norm_num), s211]

theorem divisors_w : w.divisors =
    (2 ^ 11).divisors * ({1, 11321} : Finset ℕ) * {1, 12583} * {1, 13093} := by
  unfold w
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, pr1.divisors, pr2.divisors,
    pr3.divisors]

/-- The powers of two dividing `w`. -/
def P2 : Finset ℕ := (range 12).image (2 ^ ·)

/-- The six divisors `p`, `2p`. -/
def B : Finset ℕ := {11321, 12583, 13093, 22642, 25166, 26186}

theorem small_divisors : ∀ e ∈ w.divisors, e ≤ 43936 → e ∈ P2 ∨ e ∈ B := by
  rw [divisors_w, Nat.divisors_prime_pow Nat.prime_two]
  decide +kernel

theorem sum_P2 : ∑ e ∈ P2, e = 4095 := by decide

theorem no_subset : ∀ u ∈ B.powerset, ¬ (39841 ≤ ∑ e ∈ u, e ∧ ∑ e ∈ u, e ≤ 43936) := by
  decide

theorem w_not_pseudo : ¬ w.Pseudoperfect := by
  rintro ⟨-, s, hs, hsum⟩
  have hprop : ∑ i ∈ w.properDivisors, i = 4095 * 11322 * 12584 * 13094 - w := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := w)
    rw [sw] at this
    omega
  set t := w.properDivisors \ s with ht
  have hst : ∑ i ∈ t, i + ∑ i ∈ s, i = ∑ i ∈ w.properDivisors, i :=
    Finset.sum_sdiff hs
  have hwv : w = 3819777860196352 := by unfold w; norm_num
  have hT : ∑ i ∈ t, i = 43936 := by
    rw [hprop, hsum] at hst
    rw [hwv] at hst
    omega
  have hsub : ∀ e ∈ t, e ∈ P2 ∨ e ∈ B := by
    intro e he
    have he' : e ∈ w.properDivisors := (Finset.mem_sdiff.1 he).1
    apply small_divisors e (Nat.mem_divisors.2 ⟨(Nat.mem_properDivisors.1 he').1, by
      unfold w; norm_num⟩)
    rw [← hT]
    exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) he
  have hsplit := Finset.sum_filter_add_sum_filter_not t (· ∈ B) (fun i => i)
  have hv : ∑ i ∈ t.filter (· ∉ B), i ≤ 4095 := by
    rw [← sum_P2]
    apply Finset.sum_le_sum_of_subset
    intro e he
    rw [Finset.mem_filter] at he
    rcases hsub e he.1 with h | h
    · exact h
    · exact absurd h he.2
  have hu : t.filter (· ∈ B) ∈ B.powerset :=
    Finset.mem_powerset.2 (fun e he => (Finset.mem_filter.1 he).2)
  apply no_subset _ hu
  constructor <;> omega

theorem primeFactors_w : w.primeFactors = {2, 11321, 12583, 13093} := by
  unfold w
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, pr1.primeFactors,
    pr2.primeFactors, pr3.primeFactors]
  decide

theorem main_proof : ∃ w : ℕ, 3 < w.primeFactors.card ∧ w.Weird ∧
    ∀ d ∈ w.properDivisors, ¬ d.Weird := by
  refine ⟨w, by rw [primeFactors_w]; decide, ⟨w_abundant, w_not_pseudo⟩, ?_⟩
  intro d hd hweird
  obtain ⟨hdw, hdlt⟩ := Nat.mem_properDivisors.1 hd
  obtain ⟨c, hc⟩ := hdw
  have hwpos : 0 < w := by unfold w; norm_num
  have hc1 : c ≠ 1 := by rintro rfl; omega
  have hc0 : c ≠ 0 := by rintro rfl; omega
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
  obtain ⟨r, hr⟩ := hqc
  have hqw : q ∈ w.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hq, ⟨d * r, by rw [hc, hr]; ring⟩, hwpos.ne'⟩
  rw [primeFactors_w] at hqw
  have hdN : d ∣ w / q := ⟨r, by
    rw [hc, hr, show d * (q * r) = q * (d * r) by ring, Nat.mul_div_cancel_left _ hq.pos]⟩
  have hNne : w / q ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd hwpos ⟨d * r, by rw [hc, hr]; ring⟩) hq.pos
    omega
  apply (show ¬ (w / q).Abundant from ?_) (hweird.1.of_dvd hdN hNne)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqw
  rcases hqw with rfl | rfl | rfl | rfl
  · convert na2 using 2; unfold w; norm_num
  · convert na3 using 2; unfold w; norm_num
  · convert na4 using 2; unfold w; norm_num
  · convert na5 using 2; unfold w; norm_num

end OMA.Proof_arxiv_1803_00324

open OMA.Proof_arxiv_1803_00324 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00324.main := main_proof
