import OMAStatements.S_oeis_a241855
import Mathlib

/-!
# OEIS A241855: for a prime p and k >= 2, the sum 1 + p^2 + ... + p^(2(k-1)) is not a square

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. If the sum equals Y^2 then X = p^k satisfies the Pell equation X^2 - (p^2-1)Y^2 = 1, whose positive
solutions are exactly the pairs (x_m, y_m) with x_m + y_m*sqrt(p^2-1) = (p + sqrt(p^2-1))^m; so p^k
= x_m for some m >= 1, where x_0 = 1, x_1 = p, x_(m+1) = 2p*x_m - x_(m-1). (1) Modulo p the
recurrence gives x_m = +-1 for even m, so m is odd. (2) For odd m, x_m = sum_j C(m,2j) p^(m-2j)
(p^2-1)^j; the term with m-2j = 1 is m*p*(p^2-1)^((m-1)/2), of p-adic valuation 1 + v_p(m), and
every other term has m-2j = i >= 3 and valuation at least v_p(m) - v_p(i) + i > 1 + v_p(m) (for p =
2 simply valuation >= 3 > 1, with v_2(m) = 0). Hence k = v_p(x_m) = 1 + v_p(m), so m >= p^(k-1) >=
k. (3) x_m > p^m for m >= 2 (induction: x_(m+1) > (2p-1) x_m >= p x_m). If m >= 2 then p^k = x_m >
p^m >= p^k, impossible; so m = 1 and k = 1, contradicting k >= 2.
-/

open OMA.S_oeis_a241855

namespace OMA.A241855Proof

lemma xrec {a : ℕ} (ha : 1 < a) (n : ℕ) :
    (Pell.xn ha (n + 2) : ℤ) =
      2 * (a : ℤ) * Pell.xn ha (n + 1) - Pell.xn ha n := by
  have h : (Pell.xn ha (n + 2) : ℤ) + Pell.xn ha n =
      2 * (a : ℤ) * Pell.xn ha (n + 1) := by
    exact_mod_cast Pell.xn_succ_succ ha n
  linarith

lemma expansions {a : ℕ} (ha : 1 < a) (r : ℕ) :
    ∃ u v : ℤ,
      (Pell.xn ha (2 * r) : ℤ) = (-1) ^ r + (a : ℤ) ^ 2 * u ∧
      (Pell.xn ha (2 * r + 1) : ℤ) =
        (-1) ^ r * (2 * (r : ℤ) + 1) * a + (a : ℤ) ^ 3 * v := by
  induction r with
  | zero =>
    refine ⟨0, 0, ?_, ?_⟩ <;> simp
  | succ r ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    let U : ℤ := 2 * (-1) ^ r * (2 * (r : ℤ) + 1) + 2 * (a : ℤ) ^ 2 * v - u
    have he : (Pell.xn ha (2 * (r + 1)) : ℤ) =
        (-1) ^ (r + 1) + (a : ℤ) ^ 2 * U := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, xrec ha, hu, hv]
      dsimp [U]
      ring
    refine ⟨U, 2 * U - v, he, ?_⟩
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, xrec ha]
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, he, hv]
    push_cast
    ring

lemma odd_multiple_dvd {a : ℕ} (ha : 1 < a) (n r : ℕ) :
    Pell.xn ha n ∣ Pell.xn ha (n * (2 * r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Pell.xn_modEq_x2n_add ha n (n * (2 * r + 1))
    have hd : Pell.xn ha n ∣
        Pell.xn ha (2 * n + n * (2 * r + 1)) + Pell.xn ha (n * (2 * r + 1)) := by
      exact Nat.modEq_zero_iff_dvd.mp h
    have hd' := (Nat.dvd_add_iff_left ih).mpr hd
    convert hd' using 1
    congr 1
    ring

lemma sign_not_dvd {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ¬ (p : ℤ) ∣ (-1 : ℤ) ^ r := by
  intro h
  have h1 : (p : ℤ) ∣ (1 : ℤ) := dvd_trans h (isUnit_neg_one.pow r).dvd
  have h2 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
  have := Nat.le_of_dvd (by decide : 0 < 1) h2
  have := hp.two_le
  omega

lemma index_constraints {p k m : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hx : Pell.xn hp.one_lt m = p ^ k) : Odd m ∧ p ∣ m := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨r, hr⟩ := he
    have hm : m = 2 * r := by omega
    rw [hm] at hx
    obtain ⟨u, v, hu, hv⟩ := expansions hp.one_lt r
    have hd : (p : ℤ) ∣ (Pell.xn hp.one_lt (2 * r) : ℤ) := by
      rw [hx]
      exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
    have hd' : (p : ℤ) ∣ (p : ℤ) ^ 2 * u := by
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    have hs : (p : ℤ) ∣ (-1 : ℤ) ^ r := by
      have hh : (p : ℤ) ∣ (Pell.xn hp.one_lt (2 * r) : ℤ) - (p : ℤ) ^ 2 * u :=
        dvd_sub hd hd'
      simpa only [hu, add_sub_cancel_right] using hh
    exact (sign_not_dvd hp r hs).elim
  · refine ⟨ho, ?_⟩
    obtain ⟨r, hr⟩ := ho
    subst m
    obtain ⟨u, v, hu, hv⟩ := expansions hp.one_lt r
    have hd : (p : ℤ) ^ 2 ∣ (Pell.xn hp.one_lt (2 * r + 1) : ℤ) := by
      rw [hx]
      exact_mod_cast pow_dvd_pow p hk
    have hd' : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 3 * v :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 2 ≤ 3)) _
    have hs : (p : ℤ) ^ 2 ∣ (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) * p := by
      have hh : (p : ℤ) ^ 2 ∣
          (Pell.xn hp.one_lt (2 * r + 1) : ℤ) - (p : ℤ) ^ 3 * v := dvd_sub hd hd'
      simpa only [hv, add_sub_cancel_right] using hh
    have hc : (p : ℤ) ∣ (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) := by
      apply (mul_dvd_mul_iff_right hp0).mp
      simpa [pow_two] using hs
    have hm : (p : ℤ) ∣ 2 * (r : ℤ) + 1 := by
      rcases Int.isUnit_iff.mp (isUnit_neg_one.pow r) with h | h <;>
        simpa only [h, one_mul, neg_one_mul, dvd_neg] using hc
    exact_mod_cast hm

lemma prime_index_not_cube {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ¬ p ^ 3 ∣ Pell.xn hp.one_lt p := by
  intro hd
  obtain ⟨r, hr⟩ := ho
  obtain ⟨u, v, hu, hv⟩ := expansions hp.one_lt r
  have hi : (Pell.xn hp.one_lt p : ℤ) =
      (-1 : ℤ) ^ r * (p : ℤ) ^ 2 + (p : ℤ) ^ 3 * v := by
    have hrZ : 2 * (r : ℤ) + 1 = (p : ℤ) := by exact_mod_cast hr.symm
    rw [← hr, hrZ] at hv
    simpa only [pow_two, mul_assoc] using hv
  have hdZ : (p : ℤ) ^ 3 ∣ (Pell.xn hp.one_lt p : ℤ) := by exact_mod_cast hd
  have hs : (p : ℤ) ^ 3 ∣ (-1 : ℤ) ^ r * (p : ℤ) ^ 2 := by
    have hh : (p : ℤ) ^ 3 ∣ (Pell.xn hp.one_lt p : ℤ) - (p : ℤ) ^ 3 * v :=
      dvd_sub hdZ (dvd_mul_right ((p : ℤ) ^ 3) v)
    simpa only [hi, add_sub_cancel_right] using hh
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hc : (p : ℤ) ∣ (-1 : ℤ) ^ r := by
    apply (mul_dvd_mul_iff_right hp0).mp
    have hpow : (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 := by ring
    rw [hpow] at hs
    exact hs
  exact sign_not_dvd hp r hc

lemma prime_index_large {p : ℕ} (hp : p.Prime) :
    p ^ 2 < Pell.xn hp.one_lt p := by
  have h2 := Pell.xn_succ_succ hp.one_lt 0
  simp only [zero_add, Pell.xn_zero, Pell.xn_one] at h2
  have hm := (Pell.strictMono_x hp.one_lt).monotone hp.two_le
  have := hp.two_le
  nlinarith

lemma no_power {p k m : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hx : Pell.xn hp.one_lt m = p ^ k) : False := by
  obtain ⟨hm, hpm⟩ := index_constraints hp hk hx
  have hop : Odd p := hm.of_dvd_nat hpm
  obtain ⟨q, hq⟩ := hpm
  have hoq : Odd q := hm.of_dvd_nat (by rw [hq]; exact dvd_mul_left _ _)
  obtain ⟨r, hr⟩ := hoq
  have hd : Pell.xn hp.one_lt p ∣ p ^ k := by
    rw [← hx, hq, hr]
    exact odd_multiple_dvd hp.one_lt p r
  obtain ⟨e, he, hxe⟩ := (Nat.dvd_prime_pow hp).mp hd
  have he2 : e ≤ 2 := by
    by_contra h
    have he3 : 3 ≤ e := by omega
    apply prime_index_not_cube hp hop
    rw [hxe]
    exact pow_dvd_pow p he3
  have hle : p ^ e ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos he2
  have hgt := prime_index_large hp
  omega

lemma geometric_identity {p : ℕ} (hp : 1 < p) (k : ℕ) :
    (p * p - 1) * (∑ j ∈ Finset.range k, p ^ (2 * j)) + 1 = p ^ k * p ^ k := by
  have hpp : 1 ≤ p * p := by nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    have he : p ^ (2 * k) = p ^ k * p ^ k := by
      rw [mul_comm 2 k, pow_mul, pow_two]
    rw [Finset.sum_range_succ, he, pow_succ]
    calc
      _ = ((p * p - 1) * (∑ j ∈ Finset.range k, p ^ (2 * j)) + 1) +
          (p * p - 1) * (p ^ k * p ^ k) := by ring
      _ = (p * p - 1 + 1) * (p ^ k * p ^ k) := by rw [ih]; ring
      _ = _ := by rw [Nat.sub_add_cancel hpp]; ring

end OMA.A241855Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a241855.main := by
  intro p hp k hk hs
  obtain ⟨y, hy⟩ := hs
  have hg := OMA.A241855Proof.geometric_identity hp.one_lt k
  rw [hy] at hg
  have hPell : p ^ k * p ^ k - (p * p - 1) * y * y = 1 := by
    have hg' : p ^ k * p ^ k = (p * p - 1) * y * y + 1 := by
      simpa only [mul_assoc] using hg.symm
    omega
  obtain ⟨m, hm, _⟩ := Pell.eq_pell hp.one_lt (x := p ^ k) (y := y) hPell
  exact OMA.A241855Proof.no_power hp hk hm.symm
