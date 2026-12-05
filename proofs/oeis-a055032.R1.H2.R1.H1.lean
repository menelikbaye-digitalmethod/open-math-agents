import OMAReductions.R_oeis_a055032_R1_H2_R1
import Mathlib

/-!
Giuga's characterization (one direction). If `n ≥ 2` divides `S(n) = 1 + ∑_{m=1}^{n-1} m^(n-1)`
and `p` is a prime factor of `n = p * k`, then modulo `p` the sum over `m < n` is
`k * ∑_{x : ZMod p} x^(n-1)`, and this power sum is `-1` when `p - 1 ∣ n - 1` and `0` otherwise
(`FiniteField.sum_pow_units`). Hence `p - 1 ∣ n - 1` and `k ≡ 1 (mod p)`, and the latter rules
out `p^2 ∣ n`, so `n` is squarefree.
-/

open Finset

namespace OMA.Giuga
/-- Power sum over `ZMod p`: `-1` if `p - 1 ∣ e`, else `0` (for `e ≥ 1`). -/
lemma zmod_pow_sum (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 1 ≤ e) :
    ∑ x : ZMod p, x ^ e = if p - 1 ∣ e then -1 else 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega), add_zero]
  have h1 := FiniteField.sum_pow_units (ZMod p) e
  rw [hcard] at h1
  rw [← h1]
  refine (Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p)) ?_ ?_ ?_ ?_).symm
  · intro x _; simp [Units.ne_zero]
  · intro a _ b _ h; exact Units.ext h
  · intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    exact ⟨Units.mk0 b hb0, Finset.mem_univ _, rfl⟩
  · intro x _; rfl

lemma sum_range_cast_pow (p : ℕ) [Fact p.Prime] (e : ℕ) :
    ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ e = ∑ x : ZMod p, x ^ e := by
  classical
  have hp := (Fact.out : p.Prime)
  refine Finset.sum_bij (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb h
    have := (ZMod.natCast_eq_natCast_iff' a b p).mp h
    rwa [Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] at this
  · intro b _
    refine ⟨b.val, mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  · intro _ _; rfl

lemma sum_range_mul (p : ℕ) [Fact p.Prime] (e k : ℕ) :
    ∑ m ∈ range (p * k), ((m : ℕ) : ZMod p) ^ e = (k : ZMod p) * ∑ x : ZMod p, x ^ e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, sum_range_add, ih, ← sum_range_cast_pow p e]
    push_cast
    simp [add_mul]

lemma main_lemma (n : ℕ) (hn : 2 ≤ n) (hd : n ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1)
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1) := by
  have := Fact.mk hp
  have hdp : p ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1 := hpn.trans hd
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hdp
  have hIcc : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by ext; simp; omega
  have hrange : ∑ m ∈ range n, ((m : ℕ) : ZMod p) ^ (n - 1) =
      ∑ m ∈ Finset.Icc 1 (n - 1), ((m : ℕ) : ZMod p) ^ (n - 1) := by
    rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hIcc]
    simp [zero_pow (show n - 1 ≠ 0 by omega)]
  obtain ⟨k, rfl⟩ := hpn
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hn
    · exact h
  push_cast at hz
  rw [← hrange, sum_range_mul, zmod_pow_sum p _ (by omega)] at hz
  have hpk : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
  rw [hpk]
  by_cases hdiv : p - 1 ∣ p * k - 1
  · rw [if_pos hdiv] at hz
    refine ⟨hdiv, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk]
    push_cast
    linear_combination -hz
  · rw [if_neg hdiv, mul_zero, zero_add] at hz
    exact absurd hz one_ne_zero

theorem giuga (n : ℕ) (hn : 2 ≤ n) (hd : n ∣ ∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1) :
    Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1) := by
  refine ⟨?_, fun p hp hpn => main_lemma n hn hd p hp hpn⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h2 := (main_lemma n hn hd p hp (dvd_trans (dvd_mul_right p p) hpp)).2
  obtain ⟨c, hc⟩ := hpp
  have hk : n / p = p * c := by
    rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [hk] at h2
  have hc0 : 1 ≤ p * c := by
    rcases Nat.eq_zero_or_pos (p * c) with h | h
    · rw [mul_assoc, h, mul_zero] at hc; omega
    · exact h
  have h3 : p ∣ p * c - (p * c - 1) := Nat.dvd_sub (dvd_mul_right p c) h2
  rw [show p * c - (p * c - 1) = 1 by omega] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

end OMA.Giuga

theorem OMA.solution : OMA.R_oeis_a055032_R1_H2_R1.H1 := by
  intro n hn hd
  exact OMA.Giuga.giuga n hn hd
