import OMAStatements.S_oeis_a264752
import Mathlib

namespace A264752H

open Finset

lemma geom_factor (Z : ℤ) (n : ℕ) : Z ^ n - 1 = (Z - 1) * (∑ i ∈ range n, Z ^ i) := by
  rw [mul_comm, geom_sum_mul]

lemma geom_dvd (Z : ℤ) (n : ℕ) : (Z - 1) ∣ (∑ i ∈ range n, Z ^ i) - n := by
  have h : (∑ i ∈ range n, Z ^ i) - (n : ℤ) = ∑ i ∈ range n, (Z ^ i - 1 ^ i) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [h]
  exact Finset.dvd_sum (fun i _ => sub_dvd_pow_sub_pow Z 1 i)

lemma coprime_factor (Z : ℤ) (n : ℕ) (hn : n.Prime) (W : ℤ)
    (h : Z ^ n - 1 = W) (hW : ¬ (n : ℤ) ∣ W) :
    IsCoprime (Z - 1) (∑ i ∈ range n, Z ^ i) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have ha : ((Int.gcd (Z - 1) (∑ i ∈ range n, Z ^ i) : ℕ) : ℤ) ∣ Z - 1 := Int.gcd_dvd_left ..
  have hb : ((Int.gcd (Z - 1) (∑ i ∈ range n, Z ^ i) : ℕ) : ℤ) ∣ (∑ i ∈ range n, Z ^ i) :=
    Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (Z - 1) (∑ i ∈ range n, Z ^ i) : ℕ) : ℤ) ∣ (n : ℤ) := by
    have hc := geom_dvd Z n
    have e : (n : ℤ) = (∑ i ∈ range n, Z ^ i) - ((∑ i ∈ range n, Z ^ i) - n) := by ring
    rw [e]
    exact dvd_sub hb (dvd_trans ha hc)
  have h2 : Int.gcd (Z - 1) (∑ i ∈ range n, Z ^ i) ∣ n := Int.natCast_dvd_natCast.mp h1
  rcases (Nat.dvd_prime hn).mp h2 with h3 | h3
  · exact h3
  · exfalso
    apply hW
    rw [← h, geom_factor]
    have : (n : ℤ) ∣ Z - 1 := by rw [← h3]; exact ha
    exact dvd_mul_of_dvd_left this _

lemma pow_add_one_gt (B q : ℕ) (hB : 1 ≤ B) (hq : 2 ≤ q) : B ^ q + 1 < (B + 1) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => nlinarith
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    have h1 : 1 ≤ B ^ n := Nat.one_le_pow n B hB
    nlinarith [mul_lt_mul_of_pos_right ih (show 0 < B + 1 by omega)]

lemma ineq1 (b P Q : ℕ) (hb : 1 ≤ b) (hQP : Q < P) : (b ^ P + 1) ^ Q < (b ^ Q + 1) ^ P := by
  obtain ⟨k, rfl⟩ : ∃ k, P = Q + (k + 1) := ⟨P - Q - 1, by omega⟩
  have hw : 1 ≤ b ^ (k + 1) := Nat.one_le_pow _ _ hb
  have h1 : (b ^ (Q + (k + 1)) + 1) ^ Q ≤ (b ^ (k + 1) * (b ^ Q + 1)) ^ Q := by
    apply Nat.pow_le_pow_left
    rw [pow_add b Q (k + 1)]; nlinarith
  have h2 : (b ^ (k + 1) * (b ^ Q + 1)) ^ Q < (b ^ Q + 1) ^ (Q + (k + 1)) := by
    have e : (b ^ (k + 1)) ^ Q = (b ^ Q) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow, e, pow_add (b ^ Q + 1) Q (k + 1), mul_comm ((b ^ Q + 1) ^ Q)]
    exact mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))
      (by positivity)
  omega

lemma ineq2 (b P Q : ℕ) (hb : 2 ≤ b) (hQ : 1 ≤ Q) (hQP : Q < P) :
    (b ^ Q - 1) ^ P < (b ^ P - 1) ^ Q := by
  obtain ⟨k, rfl⟩ : ∃ k, P = Q + (k + 1) := ⟨P - Q - 1, by omega⟩
  have hu : 2 ≤ b ^ Q := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ Q := Nat.pow_le_pow_right (by omega) hQ
  have hw : 2 ≤ b ^ (k + 1) := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have e1 : b ^ (Q + (k + 1)) = b ^ Q * b ^ (k + 1) := pow_add _ _ _
  have e2 : (b ^ Q) ^ (k + 1) = (b ^ (k + 1)) ^ Q := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h1 : (b ^ Q - 1) ^ (Q + (k + 1)) < (b ^ Q - 1) ^ Q * (b ^ Q) ^ (k + 1) := by
    rw [pow_add (b ^ Q - 1) Q (k + 1)]
    apply mul_lt_mul_of_pos_left
    · exact Nat.pow_lt_pow_left (by omega) (by omega)
    · exact Nat.pow_pos (by omega)
  have h2 : (b ^ Q - 1) ^ Q * (b ^ Q) ^ (k + 1) ≤ (b ^ (Q + (k + 1)) - 1) ^ Q := by
    rw [e2, ← mul_pow]
    apply Nat.pow_le_pow_left
    rw [e1]
    have : (b ^ Q - 1) * b ^ (k + 1) = b ^ Q * b ^ (k + 1) - b ^ (k + 1) := by
      rw [Nat.sub_mul, one_mul]
    omega
  omega

theorem cassels_qx (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq3 : 3 ≤ q)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p - y ^ q = 1) : (q : ℤ) ∣ x := by
  by_contra hqx
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have e1 : (-y) ^ q - 1 = (-x) ^ p := by
    rw [hqo.neg_pow, hpo.neg_pow]; linarith
  have hW : ¬ (q : ℤ) ∣ (-x) ^ p := by
    intro hd; exact hqx (by have := hpq.dvd_of_dvd_pow hd; rwa [dvd_neg] at this)
  have hcop := coprime_factor (-y) q hq _ e1 hW
  have e2 : (-y - 1) * (∑ i ∈ range q, (-y) ^ i) = (-x) ^ p := by rw [← geom_factor]; exact e1
  obtain ⟨b, hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hpo e2
  have hyb : y = -(b ^ p + 1) := by linarith
  rw [hyb, hqo.neg_pow] at h
  rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
  · obtain ⟨c, rfl⟩ : ∃ c : ℕ, b = -(c : ℤ) := ⟨b.natAbs, by omega⟩
    have hbp : (-(c : ℤ)) ^ p = -((c : ℤ) ^ p) := hpo.neg_pow _
    rw [hbp] at h hyb
    have hc2 : 2 ≤ c := by
      by_contra hc
      have : c = 1 := by omega
      subst this; simp at hyb; exact hy hyb
    have hcp : 1 ≤ c ^ p := Nat.one_le_pow _ _ (by omega)
    have h' : x ^ p = ((c : ℤ) ^ p - 1) ^ q + 1 := by
      have e : (-((c : ℤ) ^ p) + 1) = -((c : ℤ) ^ p - 1) := by ring
      rw [e, hqo.neg_pow] at h; linarith
    have hxpos : 0 < x := by
      have : 0 < x ^ p := by
        rw [h']
        have : (0 : ℤ) ≤ (c : ℤ) ^ p - 1 := by
          have : (1 : ℤ) ≤ (c : ℤ) ^ p := by exact_mod_cast hcp
          linarith
        positivity
      exact hpo.pow_pos_iff.mp this
    lift x to ℕ using hxpos.le
    have hN : x ^ p = (c ^ p - 1) ^ q + 1 := by
      have : ((x ^ p : ℕ) : ℤ) = (((c ^ p - 1) ^ q + 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hcp]; exact h'
      exact_mod_cast this
    have hlt : x < c ^ q := by
      by_contra hcon
      push_neg at hcon
      have h1 : (c ^ q) ^ p ≤ x ^ p := Nat.pow_le_pow_left hcon p
      have h2 : (c ^ p - 1) ^ q + 1 < (c ^ p - 1 + 1) ^ q :=
        pow_add_one_gt _ _ (by
          have : 2 ≤ c ^ p := by
            calc 2 ≤ c := hc2
              _ = c ^ 1 := (pow_one c).symm
              _ ≤ c ^ p := Nat.pow_le_pow_right (by omega) hp.one_lt.le
          omega) (by omega)
      have e : c ^ p - 1 + 1 = c ^ p := by omega
      rw [e, ← pow_mul, mul_comm, pow_mul] at h2
      omega
    have hgt : c ^ q - 1 < x := by
      by_contra hcon
      push_neg at hcon
      have h1 : x ^ p ≤ (c ^ q - 1) ^ p := Nat.pow_le_pow_left hcon p
      have h2 := ineq2 c p q hc2 (by omega) hqp
      omega
    omega
  · subst hb0
    have h0 : x ^ p = 0 := by
      rw [zero_pow hp.ne_zero, zero_add, one_pow] at h; linarith
    exact hx ((pow_eq_zero_iff hp.ne_zero).mp h0)
  · lift b to ℕ using hb0.le
    have hbp1 : 1 ≤ b := by exact_mod_cast hb0
    have hxneg : x < 0 := by
      have : x ^ p < 0 := by
        have : (1 : ℤ) < ((b : ℤ) ^ p + 1) ^ q := by
          have : (2 : ℤ) ≤ (b : ℤ) ^ p + 1 := by
            have : (1 : ℤ) ≤ (b : ℤ) ^ p := by exact_mod_cast Nat.one_le_pow _ _ hbp1
            linarith
          calc (1 : ℤ) < 2 := by norm_num
            _ ≤ (b : ℤ) ^ p + 1 := this
            _ = ((b : ℤ) ^ p + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((b : ℤ) ^ p + 1) ^ q := pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      exact hpo.pow_neg_iff.mp this
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, x = -(u : ℤ) := ⟨x.natAbs, by omega⟩
    rw [hpo.neg_pow] at h
    have hN : u ^ p + 1 = (b ^ p + 1) ^ q := by
      have : ((u ^ p + 1 : ℕ) : ℤ) = (((b ^ p + 1) ^ q : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have hgt : b ^ q < u := by
      by_contra hcon
      push_neg at hcon
      have h1 : u ^ p ≤ (b ^ q) ^ p := Nat.pow_le_pow_left hcon p
      have h2 := pow_add_one_gt (b ^ p) q (Nat.one_le_pow _ _ hbp1) (by omega)
      rw [← pow_mul, mul_comm, pow_mul] at h2
      omega
    have hlt : u < b ^ q + 1 := by
      by_contra hcon
      push_neg at hcon
      have h1 : (b ^ q + 1) ^ p ≤ u ^ p := Nat.pow_le_pow_left hcon p
      have h2 := ineq1 b p q hbp1 hqp
      omega
    omega

lemma yn_mod_succ {c : ℕ} (a1 : 1 < c) (n : ℕ) :
    ((c : ℤ) + 1) ∣ (Pell.yn a1 n : ℤ) - (-1) ^ (n + 1) * n := by
  have key : ∀ n : ℕ, (((c : ℤ) + 1) ∣ (Pell.yn a1 n : ℤ) - (-1) ^ (n + 1) * n) ∧
      (((c : ℤ) + 1) ∣ (Pell.yn a1 (n + 1) : ℤ) - (-1) ^ (n + 1 + 1) * ((n + 1 : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero => constructor <;> simp [Pell.yn_zero, Pell.yn_one]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨t0, ht0⟩ := ih.1
      obtain ⟨t1, ht1⟩ := ih.2
      have hrec : (Pell.yn a1 (n + 1 + 1) : ℤ) + Pell.yn a1 n = 2 * c * Pell.yn a1 (n + 1) := by
        exact_mod_cast Pell.yn_succ_succ a1 n
      refine ⟨2 * Pell.yn a1 (n + 1) - 2 * t1 - t0, ?_⟩
      push_cast at ht1 ⊢
      linear_combination hrec - ht0 - 2 * ht1
  exact (key n).1

lemma pell_y_ne_pow {c : ℕ} (a1 : 1 < c) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    Pell.yn a1 n ≠ (c * c - 1) ^ k := by
  intro hn
  have hc1 : 1 ≤ c * c := by nlinarith
  have hDc : ((c * c - 1 : ℕ) : ℤ) = (c : ℤ) * c - 1 := by
    rw [Nat.cast_sub hc1]; push_cast; ring
  have hpell : ∀ j, (Pell.xn a1 j : ℤ) * Pell.xn a1 j
      - ((c * c - 1 : ℕ) : ℤ) * Pell.yn a1 j * Pell.yn a1 j = 1 := by
    intro j; exact Pell.pell_eqz a1 j
  have hxs : ∀ j, Pell.xn a1 (j + 1) = Pell.xn a1 j * c + (c * c - 1) * Pell.yn a1 j :=
    fun j => Pell.xn_succ a1 j
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h2 : Pell.yn a1 (2 * j) = 2 * Pell.xn a1 j * Pell.yn a1 j := by
      rw [two_mul, Pell.yn_add]; ring
    have hdvd : Pell.xn a1 j ∣ (c * c - 1) ^ k := by
      rw [← hn, h2]; exact ⟨2 * Pell.yn a1 j, by ring⟩
    have hcop : Nat.Coprime (Pell.xn a1 j) (c * c - 1) := by
      rw [← Nat.isCoprime_iff_coprime]
      refine ⟨Pell.xn a1 j, -((Pell.yn a1 j : ℤ) * Pell.yn a1 j), ?_⟩
      linear_combination hpell j
    have h1 : Pell.xn a1 j = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k hcop) hdvd
    have hj : j = 0 := by
      have : Pell.xn a1 j = Pell.xn a1 0 := by rw [h1, Pell.xn_zero]
      exact (Pell.strictMono_x a1).injective this
    subst hj
    have hpos : 0 < (c * c - 1) ^ k := by
      apply Nat.pow_pos; nlinarith
    rw [Nat.mul_zero, Pell.yn_zero] at hn
    omega
  · have hy : (Pell.yn a1 (2 * j + 1) : ℤ) = ((Pell.yn a1 (j + 1) : ℤ) - Pell.yn a1 j) *
        ((Pell.yn a1 (j + 1) : ℤ) + Pell.yn a1 j) := by
      have e : 2 * j + 1 = (j + 1) + j := by ring
      rw [e, Pell.yn_add, hxs, Pell.yn_succ]
      push_cast
      linear_combination (Pell.yn a1 j : ℤ) ^ 2 * hDc
    obtain ⟨t0, ht0⟩ := yn_mod_succ a1 j
    obtain ⟨t1, ht1⟩ := yn_mod_succ a1 (j + 1)
    have hs : ((-1 : ℤ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hcop : IsCoprime ((Pell.yn a1 (j + 1) : ℤ) + Pell.yn a1 j) (((c : ℤ) + 1) ^ k) := by
      apply IsCoprime.pow_right
      refine ⟨(-1) ^ j, -((-1) ^ j * (t0 + t1)), ?_⟩
      push_cast at ht0 ht1
      linear_combination (-1 : ℤ) ^ j * ht0 + (-1 : ℤ) ^ j * ht1 + hs
    have hprod : ((Pell.yn a1 (j + 1) : ℤ) - Pell.yn a1 j) * ((Pell.yn a1 (j + 1) : ℤ) + Pell.yn a1 j)
        = ((c : ℤ) - 1) ^ k * ((c : ℤ) + 1) ^ k := by
      rw [← hy, hn]; push_cast; rw [hDc, ← mul_pow]; congr 1; ring
    have hdvd : ((Pell.yn a1 (j + 1) : ℤ) + Pell.yn a1 j) ∣ ((c : ℤ) - 1) ^ k := by
      apply hcop.dvd_of_dvd_mul_right
      exact ⟨(Pell.yn a1 (j + 1) : ℤ) - Pell.yn a1 j, by rw [← hprod]; ring⟩
    have hc2 : (2 : ℤ) ≤ c := by exact_mod_cast a1
    have hA : (0 : ℤ) < ((c : ℤ) - 1) ^ k := by apply pow_pos; linarith
    have hAB : ((c : ℤ) - 1) ^ k < ((c : ℤ) + 1) ^ k :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    have hhA := Int.le_of_dvd hA hdvd
    have hy0 : (0 : ℤ) ≤ Pell.yn a1 j := by positivity
    have hy01 : (Pell.yn a1 j : ℤ) ≤ Pell.yn a1 (j + 1) := by
      exact_mod_cast (Pell.strictMono_y a1).monotone (Nat.le_succ j)
    nlinarith [mul_nonneg (sub_nonneg.mpr hhA) hA.le, mul_pos (sub_pos.mpr hAB) hA,
      mul_nonneg (show (0 : ℤ) ≤ 2 * Pell.yn a1 j by positivity)
        (show (0 : ℤ) ≤ Pell.yn a1 (j + 1) + Pell.yn a1 j by positivity),
      mul_nonneg (sub_nonneg.mpr hhA) (show (0 : ℤ) ≤ Pell.yn a1 (j + 1) + Pell.yn a1 j by positivity)]

theorem nagell (z M q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hM : 2 ≤ M)
    (h : z ^ 2 = M ^ q + 1) : q ∣ z := by
  by_contra hqz
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hz : ((z : ℤ)) ^ 2 = (M : ℤ) ^ q + 1 := by exact_mod_cast h
  have e1 : (-(M : ℤ)) ^ q - 1 = -((z : ℤ) ^ 2) := by
    rw [hqo.neg_pow]; linarith
  have hW : ¬ (q : ℤ) ∣ -((z : ℤ) ^ 2) := by
    rw [dvd_neg]; intro hd
    exact hqz (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hd))
  have hcop := coprime_factor (-(M : ℤ)) q hq _ e1 hW
  have e2 : ((M : ℤ) + 1) * (∑ i ∈ range q, (-(M : ℤ)) ^ i) = (z : ℤ) ^ 2 := by
    have := geom_factor (-(M : ℤ)) q; rw [e1] at this; linarith
  have hcop2 : IsCoprime ((M : ℤ) + 1) (∑ i ∈ range q, (-(M : ℤ)) ^ i) := by
    have e : -(M : ℤ) - 1 = -((M : ℤ) + 1) := by ring
    rw [e] at hcop; exact hcop.neg_left
  obtain ⟨c0, hc0⟩ := Int.sq_of_isCoprime hcop2 e2
  rcases hc0 with hc0 | hc0
  · have hc : M + 1 = c0.natAbs ^ 2 := by
      have : ((M + 1 : ℕ) : ℤ) = ((c0.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; linarith
      exact_mod_cast this
    set c := c0.natAbs with hcdef
    have a1 : 1 < c := by nlinarith
    obtain ⟨k, hk⟩ := hqo
    have hk1 : 1 ≤ k := by omega
    have hMc : M = c * c - 1 := by
      have : c * c = c ^ 2 := by ring
      omega
    have hpe : z * z - (c * c - 1) * M ^ k * M ^ k = 1 := by
      rw [← hMc]
      have : z * z = M * M ^ k * M ^ k + 1 := by
        rw [← sq, h, hk]; ring
      omega
    obtain ⟨n, -, hyn⟩ := Pell.eq_pell a1 (x := z) (y := M ^ k) hpe
    rw [hMc] at hyn
    exact pell_y_ne_pow a1 k hk1 n hyn.symm
  · have : (0 : ℤ) ≤ c0 ^ 2 := sq_nonneg c0
    have : (0 : ℤ) ≤ (M : ℤ) := by positivity
    linarith

end A264752H


namespace A264752H

open Finset

lemma geom_cong (q : ℕ) (hqo : Odd q) (w : ℤ) (hw : (q : ℤ) ∣ w) :
    (q : ℤ) * w ∣ (∑ i ∈ range q, (1 + w) ^ i) - q := by
  have h1 : (∑ i ∈ range q, ((1 + w) ^ i - 1 - i * w)) + w * ∑ i ∈ range q, (i : ℤ)
      = ∑ i ∈ range q, ((1 + w) ^ i - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have h2 : ∑ i ∈ range q, ((1 + w) ^ i - 1) = (∑ i ∈ range q, (1 + w) ^ i) - q := by
    rw [Finset.sum_sub_distrib]; simp
  rw [← h2, ← h1]
  apply dvd_add
  · apply Finset.dvd_sum; intro i _
    have h3 := sq_dvd_add_pow_sub_sub w 1 i
    have e : (1 + w) ^ i - 1 - i * w = (1 + w) ^ i - 1 ^ (i - 1) * w * i - 1 ^ i := by
      simp only [one_pow]; ring
    rw [e]
    have h4 : (q : ℤ) * w ∣ w ^ 2 := by
      rw [sq]; exact mul_dvd_mul_right hw w
    exact dvd_trans h4 h3
  · obtain ⟨k, hk⟩ := hqo
    have hs : (∑ i ∈ range q, (i : ℤ)) = q * k := by
      have h5 := Finset.sum_range_id_mul_two q
      have h6 : (∑ i ∈ range q, i) = q * k := by
        apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
        rw [h5, hk, Nat.add_sub_cancel]; ring
      have h7 := congrArg (Nat.cast : ℕ → ℤ) h6
      push_cast at h7
      exact h7
    rw [hs]; exact ⟨k, by ring⟩

lemma cassels_size (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq3 : 3 ≤ q)
    (x y : ℤ) (hx : x ≠ 0) (h : x ^ p - y ^ q = 1) (hqx : (q : ℤ) ∣ x) :
    (q : ℤ) ^ p - q ≤ |x| := by
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hfac : y ^ q + 1 = (y + 1) * (∑ i ∈ range q, (-y) ^ i) := by
    have := geom_factor (-y) q
    rw [hqo.neg_pow] at this; linear_combination -this
  have hxp : x ^ p = (y + 1) * (∑ i ∈ range q, (-y) ^ i) := by rw [← hfac]; linarith
  have hs0 : y + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hxp
    exact hx ((pow_eq_zero_iff hp.ne_zero).mp hxp)
  have hqs : (q : ℤ) ∣ y + 1 := by
    haveI := Fact.mk hq
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx0 : ((x : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mpr hqx
    have h1 : ((x ^ p - y ^ q : ℤ) : ZMod q) = 1 := by rw [h]; simp
    push_cast at h1
    rw [hx0, zero_pow hp.ne_zero, ZMod.pow_card] at h1
    push_cast
    linear_combination -h1
  have hG : (q : ℤ) * (y + 1) ∣ (∑ i ∈ range q, (-y) ^ i) - q := by
    have h1 := geom_cong q hqo (-(y + 1)) (by rwa [dvd_neg])
    have e : (1 + -(y + 1)) = -y := by ring
    rw [e, mul_neg, neg_dvd] at h1
    exact h1
  obtain ⟨t, ht⟩ := hG
  have hGq : (∑ i ∈ range q, (-y) ^ i) = q * (1 + (y + 1) * t) := by linear_combination ht
  have hxp2 : x ^ p = ((y + 1) * q) * (1 + (y + 1) * t) := by rw [hxp, hGq]; ring
  obtain ⟨s', hs'⟩ := hqs
  have hcopq : IsCoprime (q : ℤ) (1 + (y + 1) * t) := ⟨-(s' * t), 1, by rw [hs']; ring⟩
  have hcops : IsCoprime (y + 1) (1 + (y + 1) * t) := ⟨-t, 1, by ring⟩
  obtain ⟨x', hx'⟩ := hqx
  have hqp1 : (q : ℤ) ^ (p - 1) ∣ y + 1 := by
    have e : (q : ℤ) ^ (p - 1) * x' ^ p = (y + 1) * (1 + (y + 1) * t) := by
      have h1 : (q : ℤ) * ((q : ℤ) ^ (p - 1) * x' ^ p) = (q : ℤ) * ((y + 1) * (1 + (y + 1) * t)) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le, ← mul_pow, ← hx', hxp2]
        ring
      exact mul_left_cancel₀ hq0 h1
    exact (IsCoprime.pow_left hcopq).dvd_of_dvd_mul_right ⟨x' ^ p, e.symm⟩
  have hcop2 : IsCoprime ((y + 1) * q) (1 + (y + 1) * t) := IsCoprime.mul_left hcops hcopq
  obtain ⟨c, hc⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop2 hpo hxp2.symm
  have hcp1 : (q : ℤ) ^ (p - 1) ∣ c ^ p - 1 := by
    rw [← hc]
    have e : 1 + (y + 1) * t - 1 = (y + 1) * t := by ring
    rw [e]; exact dvd_mul_of_dvd_left hqp1 t
  have hc1 : (q : ℤ) ^ (p - 1) ∣ c - 1 := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = q ^ (p - 1) := ⟨_, rfl⟩
    have hN1 : 1 < N := by
      rw [hN]; exact Nat.one_lt_pow (by have := hp.two_le; omega) hq.one_lt
    haveI : NeZero N := ⟨by omega⟩
    have hNz : (N : ℤ) = (q : ℤ) ^ (p - 1) := by rw [hN]; push_cast; rfl
    have hcz : ((c : ZMod N)) ^ p = 1 := by
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ p - 1) N).mpr (by rw [hNz]; exact hcp1)
      push_cast at h1
      linear_combination h1
    have hu : IsUnit ((c : ZMod N)) := IsUnit.of_pow_eq_one hcz hp.ne_zero
    have htot : ((c : ZMod N)) ^ (Nat.totient N) = 1 := by
      have h1 := congrArg Units.val (ZMod.pow_totient hu.unit)
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h1
      exact h1
    have hcopφ : Nat.Coprime p (Nat.totient N) := by
      rw [hN, Nat.totient_prime_pow hq (by have := hp.two_le; omega)]
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.pow_right
        exact (Nat.coprime_primes hp hq).mpr (by omega)
      · rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have := Nat.le_of_dvd (by have := hq.two_le; omega) hd
        omega
    have h1 : ((c : ZMod N)) ^ (Nat.gcd p (Nat.totient N)) = 1 := pow_gcd_eq_one.mpr ⟨hcz, htot⟩
    rw [Nat.Coprime.gcd_eq_one hcopφ, pow_one] at h1
    have h2 : ((c - 1 : ℤ) : ZMod N) = 0 := by push_cast; rw [h1]; ring
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 1) N).mp h2
    rwa [hNz] at h3
  have hsabs : (q : ℤ) ^ (p - 1) ≤ |y + 1| :=
    Int.le_of_dvd (abs_pos.mpr hs0) ((dvd_abs _ _).mpr hqp1)
  have hc_ne : c ≠ 1 := by
    intro hc1'
    rw [hc1', one_pow] at hc
    have ht0 : t = 0 := by
      have h1 : (y + 1) * t = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact absurd h0 hs0
      · exact h0
    have hyq : y ^ q + 1 = (y + 1) * q := by rw [hfac, hGq, ht0]; ring
    have hq9 : (9 : ℤ) ≤ (q : ℤ) ^ (p - 1) := by
      have h1 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ (p - 1) :=
        pow_le_pow_right₀ (by linarith) (by have := hp.two_le; omega)
      have h2 : (3 : ℤ) ≤ q := by exact_mod_cast hq3
      nlinarith
    have hy1 : |y + 1| - |y| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (y + 1) y
      rw [show y + 1 - y = 1 by ring, abs_one] at this; exact this
    have hY8 : (8 : ℤ) ≤ |y| := by linarith
    have hyq2 : |y| ^ q - 1 ≤ |y ^ q + 1| := by
      have := abs_sub_abs_le_abs_sub (y ^ q) (y ^ q + 1)
      rw [show y ^ q - (y ^ q + 1) = -1 by ring, abs_neg, abs_one, abs_pow] at this
      linarith
    have hyq3 : |y ^ q + 1| = |y + 1| * q := by rw [hyq, abs_mul, abs_of_pos hqpos]
    have hq3R : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    have hB := one_add_mul_le_pow (show (-2 : ℤ) ≤ |y| - 1 by linarith) (q - 1)
    rw [show 1 + (|y| - 1) = |y| by ring, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hB
    have hYq : |y| ^ q = |y| * |y| ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hY0 : (0 : ℤ) ≤ |y| := abs_nonneg y
    nlinarith [mul_le_mul_of_nonneg_left hB hY0,
      mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ (q : ℤ) - 1 by linarith) hY0)
        (show (0 : ℤ) ≤ |y| - 8 by linarith),
      mul_nonneg (show (0 : ℤ) ≤ |y| - 8 by linarith) (show (0 : ℤ) ≤ 6 * q - 6 by linarith)]
  have hc1abs : (q : ℤ) ^ (p - 1) ≤ |c - 1| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hc_ne)) ((dvd_abs _ _).mpr hc1)
  have hcabs : (q : ℤ) ^ (p - 1) - 1 ≤ |c| := by
    have := abs_sub_abs_le_abs_sub (c - 1) c
    rw [show c - 1 - c = -1 by ring, abs_neg, abs_one] at this
    linarith
  have hxabs : ((q : ℤ) * |c|) ^ p ≤ |x| ^ p := by
    have e : |x| ^ p = |y + 1| * q * |c| ^ p := by
      rw [← abs_pow, hxp2, hc, abs_mul, abs_mul, abs_pow, abs_of_pos hqpos]
    rw [e, mul_pow]
    have e2 : (q : ℤ) ^ p = (q : ℤ) ^ (p - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    rw [e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hsabs hqpos.le
  have hxge : (q : ℤ) * |c| ≤ |x| := by
    by_contra hcon
    push_neg at hcon
    have := pow_lt_pow_left₀ hcon (abs_nonneg x) hp.ne_zero
    linarith
  calc (q : ℤ) ^ p - q = q * ((q : ℤ) ^ (p - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
    _ ≤ q * |c| := mul_le_mul_of_nonneg_left hcabs hqpos.le
    _ ≤ |x| := hxge

def NN (p q k : ℕ) : ℕ := ∏ j ∈ range k, (p - j * q)

lemma NN_not_dvd (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hk : ∀ j < k, j * q ≤ p) : ¬ q ∣ NN p q k := by
  intro hd
  unfold NN at hd
  obtain ⟨j, hj, hdj⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  have hjk := hk j (Finset.mem_range.mp hj)
  have hqp' : q ∣ p := by
    have h2 : q ∣ j * q := dvd_mul_left q j
    have h3 := Nat.dvd_add hdj h2
    rwa [Nat.sub_add_cancel hjk] at h3
  rcases (Nat.dvd_prime hp).mp hqp' with h | h
  · exact hq.one_lt.ne' h
  · omega

lemma NN_dvd (p q k : ℕ) (hq : q.Prime) (hk : ∀ j < k, j * q ≤ p) :
    k.factorial / q ^ (k.factorial.factorization q) ∣ NN p q k := by
  obtain ⟨M, hM⟩ : ∃ M, M = k.factorial / q ^ (k.factorial.factorization q) := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : M ≠ 0 := by rw [hM]; exact (Nat.ordCompl_pos q (Nat.factorial_ne_zero k)).ne'
  haveI : NeZero M := ⟨hM0⟩
  have hcop : Nat.Coprime q M := by
    rw [hM]
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr (Nat.not_dvd_ordCompl hq (Nat.factorial_ne_zero k))
  obtain ⟨qi, hqi⟩ : ∃ qi : ZMod M, (q : ZMod M) * qi = 1 := by
    refine ⟨(((ZMod.unitOfCoprime q hcop)⁻¹ : (ZMod M)ˣ) : ZMod M), ?_⟩
    have h1 : (((ZMod.unitOfCoprime q hcop) : (ZMod M)ˣ) : ZMod M) = q :=
      ZMod.coe_unitOfCoprime q hcop
    rw [← h1, Units.mul_inv]
  obtain ⟨n0, hn0def⟩ : ∃ n0 : ℕ, n0 = ((p : ZMod M) * qi).val + M * k := ⟨_, rfl⟩
  have hn0 : (n0 : ZMod M) = (p : ZMod M) * qi := by
    rw [hn0def]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  have hn0k : k ≤ n0 := by
    have : k ≤ M * k := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hM0)
    omega
  have hterm : ∀ j ∈ range k, (((p - j * q : ℕ)) : ZMod M) = (q : ZMod M) * ((n0 - j : ℕ) : ZMod M) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.cast_sub (hk j hj'), Nat.cast_sub (by omega : j ≤ n0), hn0]
    push_cast
    linear_combination -(p : ZMod M) * hqi
  have hprod : ((NN p q k : ℕ) : ZMod M) = (q : ZMod M) ^ k * ((n0.descFactorial k : ℕ) : ZMod M) := by
    unfold NN
    rw [Nat.cast_prod, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hdf : M ∣ n0.descFactorial k := by
    rw [hM]
    exact dvd_trans (Nat.ordCompl_dvd _ _) (Nat.factorial_dvd_descFactorial n0 k)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [hprod, (ZMod.natCast_eq_zero_iff _ _).mpr hdf, mul_zero]

lemma desc_smeval (α : ℝ) (k : ℕ) : (descPochhammer ℤ k).smeval α = ∏ j ∈ range k, (α - j) := by
  induction k with
  | zero => simp [descPochhammer_zero, Polynomial.smeval_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

lemma choose_eq (α : ℝ) (k : ℕ) : Ring.choose α k = (∏ j ∈ range k, (α - j)) / k.factorial := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose α k
  rw [desc_smeval, nsmul_eq_mul] at h
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

lemma choose_succ (α : ℝ) (k : ℕ) :
    Ring.choose α (k + 1) = Ring.choose α k * (α - k) / (k + 1) := by
  rw [choose_eq, choose_eq, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_mul_div, div_div, mul_comm ((k : ℝ) + 1)]

def dco (p q e k : ℕ) : ℕ :=
  q ^ (e - k - k.factorial.factorization q) * (NN p q k / (k.factorial / q ^ (k.factorial.factorization q)))

lemma coef_real (p q k e : ℕ) (hq : q.Prime) (hk : ∀ j < k, j * q ≤ p)
    (he : k + k.factorial.factorization q ≤ e) :
    ((dco p q e k : ℕ) : ℝ) = (q : ℝ) ^ e * Ring.choose ((p : ℝ) / q) k := by
  obtain ⟨v, hv⟩ : ∃ v, v = k.factorial.factorization q := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = k.factorial / q ^ v := ⟨_, rfl⟩
  have hf0 : f ≠ 0 := by rw [hf, hv]; exact (Nat.ordCompl_pos q (Nat.factorial_ne_zero k)).ne'
  have hfd : f ∣ NN p q k := by rw [hf, hv]; exact NN_dvd p q k hq hk
  have hkf : q ^ v * f = k.factorial := by rw [hf, hv]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hfR : (f : ℝ) ≠ 0 := by exact_mod_cast hf0
  have hNN : (NN p q k : ℝ) = ∏ j ∈ range k, ((p : ℝ) - j * q) := by
    unfold NN; rw [Nat.cast_prod]
    apply Finset.prod_congr rfl; intro j hj
    rw [Nat.cast_sub (hk j (Finset.mem_range.mp hj))]; push_cast; ring
  have hprod : ∏ j ∈ range k, ((p : ℝ) / q - j) = (NN p q k : ℝ) / (q : ℝ) ^ k := by
    have h1 : ∀ j ∈ range k, (p : ℝ) / q - j = ((p : ℝ) - j * q) / q := by
      intro j _; field_simp
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, hNN]
  have hkfR : (k.factorial : ℝ) = (q : ℝ) ^ v * f := by exact_mod_cast hkf.symm
  have heR : (q : ℝ) ^ e = (q : ℝ) ^ (e - k - v) * (q : ℝ) ^ k * (q : ℝ) ^ v := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hlhs : ((dco p q e k : ℕ) : ℝ) = (q : ℝ) ^ (e - k - v) * ((NN p q k : ℝ) / f) := by
    unfold dco
    rw [← hv, ← hf]
    push_cast [Nat.cast_div hfd hfR]
    ring
  rw [hlhs, choose_eq, hprod, hkfR, heR]
  field_simp

lemma choose_m_bound (α : ℝ) (m : ℕ) (h1 : (m : ℝ) - 1 < α) (h2 : α < m) :
    0 ≤ Ring.choose α m ∧ Ring.choose α m ≤ 1 := by
  rw [choose_eq]
  have hnn : ∀ j ∈ range m, (0 : ℝ) ≤ α - j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj'
    linarith
  have hle : ∏ j ∈ range m, (α - j) ≤ ∏ j ∈ range m, ((m : ℝ) - j) :=
    Finset.prod_le_prod hnn (fun j _ => by linarith)
  have hm : ∏ j ∈ range m, ((m : ℝ) - j) = m.factorial := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro j hj
    rw [Nat.cast_sub (Finset.mem_range.mp hj).le]
  have hpos : (0 : ℝ) < m.factorial := by positivity
  constructor
  · exact div_nonneg (Finset.prod_nonneg hnn) hpos.le
  · rw [div_le_one hpos]; linarith

lemma series_bound (α : ℝ) (m : ℕ) (s : ℝ) (hs : |s| ≤ 1 / 8) (h1 : (m : ℝ) - 1 < α)
    (h2 : α < m) (hm : 2 ≤ m) :
    |(1 + s) ^ α - ∑ k ∈ range (m + 1), Ring.choose α k * s ^ k| ≤ |s| ^ (m + 1) * (8 / 21) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : 0 ≤ α := by linarith
  have hS : HasSum (fun n => Ring.choose α n * s ^ n) ((1 + s) ^ α) := by
    have hmem : s ∈ Metric.eball (0 : ℝ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff, Real.norm_eq_abs]
      linarith
    have h3 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hmem
    have h4 : HasSum (fun n => s ^ n * Ring.choose α n) ((1 + s) ^ α) := by
      simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq] using h3
    convert h4 using 1
    funext n; ring
  have hT := (hasSum_nat_add_iff' (m + 1)).mpr hS
  have hcm := choose_m_bound α m h1 h2
  have hc1 : |Ring.choose α (m + 1)| ≤ 1 / 3 := by
    rw [choose_succ, abs_div, abs_mul, abs_of_nonneg hcm.1,
      abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1)]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have h4 : |α - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul hcm.2 h4 (abs_nonneg _) zero_le_one]
  have htail : ∀ n, |Ring.choose α (n + (m + 1))| ≤ |Ring.choose α (m + 1)| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by ring, choose_succ, abs_div, abs_mul]
      have hk : (0 : ℝ) < ((n + (m + 1) : ℕ) : ℝ) + 1 := by positivity
      rw [abs_of_pos hk]
      have h5 : |α - ((n + (m + 1) : ℕ) : ℝ)| ≤ ((n + (m + 1) : ℕ) : ℝ) + 1 := by
        rw [abs_le]; push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        constructor <;> linarith
      calc |Ring.choose α (n + (m + 1))| * |α - ((n + (m + 1) : ℕ) : ℝ)| / (((n + (m + 1) : ℕ) : ℝ) + 1)
          ≤ |Ring.choose α (n + (m + 1))| * (((n + (m + 1) : ℕ) : ℝ) + 1) / (((n + (m + 1) : ℕ) : ℝ) + 1) := by
            gcongr
        _ = |Ring.choose α (n + (m + 1))| := by rw [mul_div_assoc, div_self hk.ne', mul_one]
        _ ≤ _ := ih
  have hs1 : |s| < 1 := by linarith
  have hg : HasSum (fun n => |Ring.choose α (m + 1)| * |s| ^ (m + 1) * |s| ^ n)
      (|Ring.choose α (m + 1)| * |s| ^ (m + 1) * (1 - |s|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg s) hs1).mul_left _
  have hle := hT.norm_le_of_bounded hg (fun n => by
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_pow, pow_add, mul_comm (|s| ^ n), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg s) n)
    exact mul_le_mul_of_nonneg_right (htail n) (pow_nonneg (abs_nonneg s) _))
  rw [Real.norm_eq_abs] at hle
  have hinv : (1 - |s|)⁻¹ ≤ 8 / 7 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc _ ≤ |Ring.choose α (m + 1)| * |s| ^ (m + 1) * (1 - |s|)⁻¹ := hle
    _ ≤ (1 / 3) * |s| ^ (m + 1) * (8 / 7) := by gcongr
    _ = |s| ^ (m + 1) * (8 / 21) := by ring

end A264752H

namespace A264752H

open Finset

set_option maxHeartbeats 2000000 in
lemma analytic_main (p q m b Y D : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (d : ℕ → ℤ)
    (hq3 : 3 ≤ q) (hqp : q + 2 ≤ p) (hmq : (m - 1) * q < p) (hmq' : p < m * q) (hm : 2 ≤ m)
    (hb : 2 ≤ b) (hY : (Y : ℝ) ^ q = ((b : ℝ) ^ q + σ) ^ p - σ)
    (hd : ∀ k ≤ m, (d k : ℝ) = D * Ring.choose ((p : ℝ) / q) k) (hD : (D : ℝ) ≤ (b : ℝ) ^ q) :
    |(D : ℝ) * (b : ℝ) ^ (m * q - p) * Y
      - ∑ k ∈ range (m + 1), σ ^ k * (d k : ℝ) * (b : ℝ) ^ ((m - k) * q)| < 1 := by
  have hqR : (0 : ℝ) < q := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    linarith
  have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by linarith
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = (p : ℝ) / q := ⟨_, rfl⟩
  rw [← hαdef] at hd
  have hα1 : (m : ℝ) - 1 < α := by
    rw [hαdef, lt_div_iff₀ hqR]
    have h1 : (((m - 1) * q : ℕ) : ℝ) < p := by exact_mod_cast hmq
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h1
    linarith
  have hα2 : α < m := by
    rw [hαdef, div_lt_iff₀ hqR]; exact_mod_cast hmq'
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (b : ℝ) ^ q := ⟨_, rfl⟩
  rw [← hBdef] at hY hD
  have hB8 : 8 ≤ B := by
    have h1 : (2 : ℝ) ^ 3 ≤ (b : ℝ) ^ q :=
      calc (2 : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 := by gcongr
        _ ≤ (b : ℝ) ^ q := pow_le_pow_right₀ hb1 hq3
    rw [hBdef]; norm_num at h1; linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = B⁻¹ := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [htdef]; exact inv_pos.mpr (by linarith)
  have ht8 : t ≤ 1 / 8 := by rw [htdef, one_div]; exact inv_anti₀ (by norm_num) hB8
  have hBt : B * t = 1 := by rw [htdef]; exact mul_inv_cancel₀ (by linarith)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = σ * t := ⟨_, rfl⟩
  have hsabs : |s| = t := by
    rcases hσ with h | h <;> simp [hsdef, h, abs_of_pos htpos]
  have hs1 : 0 < 1 + s := by
    have := neg_abs_le s; rw [hsabs] at this; linarith
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (b : ℝ) ^ p * (1 + s) ^ α := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    rw [hWdef]; exact mul_pos (pow_pos (by linarith) p) (Real.rpow_pos_of_pos hs1 α)
  have hWq : W ^ q = (B + σ) ^ p := by
    rw [hWdef, mul_pow, ← Real.rpow_natCast ((1 + s) ^ α), ← Real.rpow_mul hs1.le]
    have h1 : α * (q : ℝ) = (p : ℝ) := by rw [hαdef]; field_simp
    rw [h1, Real.rpow_natCast]
    have e2 : B + σ = B * (1 + s) := by rw [hsdef]; linear_combination (-σ) * hBt
    rw [e2, mul_pow, hBdef, ← pow_mul, ← pow_mul, mul_comm p q]
  have hkey : ((b : ℝ) ^ 3) ^ q ≤ (B - 1) ^ p := by
    have h1 : (b : ℝ) ^ (q - 1) ≤ B - 1 := by
      have e : B = (b : ℝ) ^ (q - 1) * b := by
        rw [hBdef, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      rw [e]
      have : (1 : ℝ) ≤ (b : ℝ) ^ (q - 1) := one_le_pow₀ hb1
      nlinarith
    have h2 : ((b : ℝ) ^ 3) ^ q ≤ ((b : ℝ) ^ (q - 1)) ^ p := by
      rw [← pow_mul, ← pow_mul]
      apply pow_le_pow_right₀ hb1
      have h3 : 3 * q ≤ (q - 1) * (q + 2) := by
        obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
        rw [show r + 3 - 1 = r + 2 by omega]; nlinarith
      calc 3 * q ≤ (q - 1) * (q + 2) := h3
        _ ≤ (q - 1) * p := Nat.mul_le_mul_left _ hqp
    calc ((b : ℝ) ^ 3) ^ q ≤ ((b : ℝ) ^ (q - 1)) ^ p := h2
      _ ≤ (B - 1) ^ p := pow_le_pow_left₀ (by positivity) h1 p
  have hBs : B - 1 ≤ B + σ := by rcases hσ with h | h <;> rw [h] <;> linarith
  have hYge : ((b : ℝ) ^ 3) ^ q ≤ (Y : ℝ) ^ q := by
    rw [hY]
    rcases hσ with h | h
    · rw [h]
      have h1 : B ^ p + 1 ≤ (B + 1) ^ p := by
        have := pow_add_pow_le (by linarith : (0 : ℝ) ≤ B) zero_le_one (by omega : p ≠ 0)
        simpa using this
      have h2 : (B - 1) ^ p ≤ B ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      linarith
    · rw [h]
      have e : (B + -1) ^ p - -1 = (B - 1) ^ p + 1 := by ring
      rw [e]; linarith
  have hWge : ((b : ℝ) ^ 3) ^ q ≤ W ^ q := by
    rw [hWq]; exact hkey.trans (pow_le_pow_left₀ (by linarith) hBs p)
  have hY3 : (b : ℝ) ^ 3 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp hYge
  have hW3 : (b : ℝ) ^ 3 ≤ W :=
    (pow_le_pow_iff_left₀ (by positivity) hWpos.le (by omega)).mp hWge
  have hX : (0 : ℝ) < ((b : ℝ) ^ 3) ^ (q - 1) := by positivity
  have hYW : |(Y : ℝ) - W| * (q * ((b : ℝ) ^ 3) ^ (q - 1)) ≤ 1 := by
    have hgs := geom_sum₂_mul (Y : ℝ) W q
    have hS : (q : ℝ) * ((b : ℝ) ^ 3) ^ (q - 1) ≤ ∑ i ∈ range q, (Y : ℝ) ^ i * W ^ (q - 1 - i) := by
      have h1 : ∀ i ∈ range q, ((b : ℝ) ^ 3) ^ (q - 1) ≤ (Y : ℝ) ^ i * W ^ (q - 1 - i) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have e : ((b : ℝ) ^ 3) ^ (q - 1) = ((b : ℝ) ^ 3) ^ i * ((b : ℝ) ^ 3) ^ (q - 1 - i) := by
          rw [← pow_add]; congr 1; omega
        rw [e]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hY3 i)
          (pow_le_pow_left₀ (by positivity) hW3 _) (by positivity) (by positivity)
      have h2 := Finset.card_nsmul_le_sum (range q) _ _ h1
      simpa using h2
    have hdiff : (Y : ℝ) ^ q - W ^ q = -σ := by rw [hY, hWq]; ring
    have hSpos : 0 ≤ ∑ i ∈ range q, (Y : ℝ) ^ i * W ^ (q - 1 - i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (pow_nonneg hWpos.le _))
    have habs : (∑ i ∈ range q, (Y : ℝ) ^ i * W ^ (q - 1 - i)) * |(Y : ℝ) - W| = 1 := by
      rw [← abs_of_nonneg hSpos, ← abs_mul, hgs, hdiff]
      rcases hσ with h | h <;> simp [h]
    nlinarith [abs_nonneg ((Y : ℝ) - W)]
  have hser : |(1 + s) ^ α - ∑ k ∈ range (m + 1), Ring.choose α k * s ^ k| ≤ t ^ (m + 1) * (8 / 21) := by
    have h1 := series_bound α m s (by rw [hsabs]; exact ht8) hα1 hα2 hm
    rwa [hsabs] at h1
  have hsum : ∑ k ∈ range (m + 1), σ ^ k * (d k : ℝ) * (b : ℝ) ^ ((m - k) * q)
      = D * B ^ m * ∑ k ∈ range (m + 1), Ring.choose α k * s ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hd k hk']
    have e1 : (b : ℝ) ^ ((m - k) * q) = B ^ (m - k) := by
      rw [hBdef, ← pow_mul, mul_comm (m - k) q]
    have e2 : B ^ m * t ^ k = B ^ (m - k) := by
      have h1 : B ^ m = B ^ (m - k) * B ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
      rw [h1, mul_assoc, ← mul_pow, hBt, one_pow, mul_one]
    rw [e1, ← e2, hsdef, mul_pow]
    ring
  have hbm : (b : ℝ) ^ (m * q - p) * (b : ℝ) ^ p = B ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmq'.le, hBdef, ← pow_mul, mul_comm m q]
  have hE : (D : ℝ) * (b : ℝ) ^ (m * q - p) * Y
      - ∑ k ∈ range (m + 1), σ ^ k * (d k : ℝ) * (b : ℝ) ^ ((m - k) * q)
      = D * (b : ℝ) ^ (m * q - p) * (Y - W)
        + D * B ^ m * ((1 + s) ^ α - ∑ k ∈ range (m + 1), Ring.choose α k * s ^ k) := by
    rw [hsum]
    have h1 : (D : ℝ) * (b : ℝ) ^ (m * q - p) * W = D * B ^ m * (1 + s) ^ α := by
      rw [hWdef, ← hbm]; ring
    linear_combination h1
  have hexp : (b : ℝ) ^ (m * q - p) * B ≤ ((b : ℝ) ^ 3) ^ (q - 1) := by
    rw [hBdef, ← pow_add, ← pow_mul]
    apply pow_le_pow_right₀ hb1
    have h1 : m * q < p + q := by
      have h2 := hmq
      rw [Nat.sub_mul, one_mul] at h2
      omega
    omega
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hb'0 : (0 : ℝ) ≤ (b : ℝ) ^ (m * q - p) := by positivity
  have hterm1 : (b : ℝ) ^ (m * q - p) * |(Y : ℝ) - W| ≤ t / q := by
    have h1 : ((b : ℝ) ^ 3) ^ (q - 1) * |(Y : ℝ) - W| ≤ 1 / q := by
      rw [le_div_iff₀ hqR]; linarith
    calc (b : ℝ) ^ (m * q - p) * |(Y : ℝ) - W|
        = t * ((b : ℝ) ^ (m * q - p) * B) * |(Y : ℝ) - W| := by
          linear_combination -((b : ℝ) ^ (m * q - p) * |(Y : ℝ) - W|) * hBt
      _ ≤ t * ((b : ℝ) ^ 3) ^ (q - 1) * |(Y : ℝ) - W| := by gcongr
      _ = t * (((b : ℝ) ^ 3) ^ (q - 1) * |(Y : ℝ) - W|) := by ring
      _ ≤ t * (1 / q) := by gcongr
      _ = t / q := by ring
  have hBm0 : (0 : ℝ) ≤ B ^ m := pow_nonneg (by linarith) m
  have hBmt : B ^ m * t ^ (m + 1) = t := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, hBt, one_pow, one_mul]
  have hE1 : |(D : ℝ) * (b : ℝ) ^ (m * q - p) * ((Y : ℝ) - W)| ≤ D * (t / q) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hD0, abs_of_nonneg hb'0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hterm1 hD0
  have hE2 : |(D : ℝ) * B ^ m * ((1 + s) ^ α - ∑ k ∈ range (m + 1), Ring.choose α k * s ^ k)|
      ≤ D * (t * (8 / 21)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hD0, abs_of_nonneg hBm0, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD0
    calc B ^ m * |(1 + s) ^ α - ∑ k ∈ range (m + 1), Ring.choose α k * s ^ k|
        ≤ B ^ m * (t ^ (m + 1) * (8 / 21)) := by gcongr
      _ = t * (8 / 21) := by rw [← mul_assoc, hBmt]
  have hDt : (D : ℝ) * t ≤ 1 := by rw [← hBt]; exact mul_le_mul_of_nonneg_right hD htpos.le
  have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have htq : t / q ≤ t / 3 := div_le_div_of_nonneg_left htpos.le (by norm_num) hq3R
  have htq' := mul_le_mul_of_nonneg_left htq hD0
  rw [hE]
  obtain ⟨h1l, h1r⟩ := abs_le.mp hE1
  obtain ⟨h2l, h2r⟩ := abs_le.mp hE2
  rw [abs_lt]
  constructor <;> linarith

end A264752H

namespace A264752H

open Finset

lemma neg_one_pow_par (m q p : ℕ) (hqo : Odd q) (hpo : Odd p) (h : p ≤ m * q) :
    ((-1 : ℝ)) ^ (m * q - p) = -(-1) ^ m := by
  have h1 : ((-1 : ℝ)) ^ (m * q - p) * (-1) ^ p = (-1) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel h, mul_comm m q, pow_mul, hqo.neg_one_pow]
  rw [hpo.neg_one_pow] at h1
  linarith

lemma neg_one_pow_par2 (m q k : ℕ) (hqo : Odd q) (hk : k ≤ m) :
    ((-1 : ℝ)) ^ ((m - k) * q) = (-1) ^ m * (-1) ^ k := by
  rw [mul_comm (m - k) q, pow_mul, hqo.neg_one_pow]
  have h1 : ((-1 : ℝ)) ^ (m - k) * (-1) ^ k = (-1) ^ m := by rw [← pow_add, Nat.sub_add_cancel hk]
  have h2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc ((-1 : ℝ)) ^ (m - k) = (-1) ^ (m - k) * ((-1) ^ k) ^ 2 := by rw [h2, mul_one]
    _ = (-1) ^ m * (-1) ^ k := by rw [← h1]; ring

set_option maxHeartbeats 4000000 in
theorem cassels_py (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq3 : 3 ≤ q)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p - y ^ q = 1) : (p : ℤ) ∣ y := by
  by_contra hpy
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hqp2 : q + 2 ≤ p := by
    obtain ⟨a, ha⟩ := hpo; obtain ⟨b, hb⟩ := hqo; omega
  have hqx := cassels_qx p q hp hq hqp hq3 x y hx hy h
  have hsize := cassels_size p q hp hq hqp hq3 x y hx h hqx
  have e1 : x ^ p - 1 = y ^ q := by linarith
  have hW : ¬ (p : ℤ) ∣ y ^ q := fun hd => hpy ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
  have hcop := coprime_factor x p hp _ e1 hW
  have e2 : (x - 1) * (∑ i ∈ range p, x ^ i) = y ^ q := by rw [← geom_factor]; exact e1
  obtain ⟨a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hqo e2
  have hqndvd : ¬ q ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · exact hq.one_lt.ne' h1
    · omega
  obtain ⟨dq, hdq⟩ : ∃ dq, dq = p / q := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = dq + 1 := ⟨_, rfl⟩
  have hmod : q * dq + p % q = p := by rw [hdq]; exact Nat.div_add_mod p q
  have hmodne : p % q ≠ 0 := fun h0 => hqndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmodlt := Nat.mod_lt p hq.pos
  have hmq : (m - 1) * q < p := by
    rw [show m - 1 = dq by omega, mul_comm]; omega
  have hmq' : p < m * q := by
    rw [hmdef, add_mul, one_mul, mul_comm]; omega
  have hm2 : 2 ≤ m := by
    have : 1 ≤ dq := by rw [hdq]; exact Nat.div_pos hqp.le hq.pos
    omega
  have hjq : ∀ k ≤ m, ∀ j < k, j * q ≤ p := by
    intro k hk j hj
    have h1 : j ≤ dq := by omega
    calc j * q ≤ dq * q := Nat.mul_le_mul_right q h1
      _ = q * dq := mul_comm _ _
      _ ≤ p := by omega
  obtain ⟨v, hvdef⟩ : ∃ v, v = m.factorial.factorization q := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e, e = m + v := ⟨_, rfl⟩
  have hv2 : 2 * v ≤ m := by
    obtain ⟨t, ht⟩ : ∃ t, t = m / (q - 1) := ⟨_, rfl⟩
    have h1 : v ≤ t := by rw [hvdef, ht]; exact Nat.factorization_factorial_le_div_pred hq m
    have h2 : t * (q - 1) ≤ m := by rw [ht]; exact Nat.div_mul_le_self m (q - 1)
    have h3 : 2 * t ≤ t * (q - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have he : e ≤ p - 1 := by
    have h1 : 3 * m ≤ m * q := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hq3
    have h2 : m * q < p + q := by
      have h3 := hmq; rw [Nat.sub_mul, one_mul] at h3; omega
    omega
  have hvk : ∀ k ≤ m, k.factorial.factorization q ≤ v := by
    intro k hk
    rw [hvdef]
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero m)).mpr
      (Nat.factorial_dvd_factorial hk) q
  have hdq : ∀ k < m, (q : ℤ) ∣ (dco p q e k : ℤ) := by
    intro k hk
    have h1 := hvk k hk.le
    have h2 : e - k - k.factorial.factorization q ≠ 0 := by omega
    unfold dco
    push_cast
    exact Dvd.dvd.mul_right (dvd_pow_self (q : ℤ) h2) _
  have hdm : ¬ (q : ℤ) ∣ (dco p q e m : ℤ) := by
    unfold dco
    rw [show e - m - m.factorial.factorization q = 0 by rw [← hvdef]; omega, pow_zero, one_mul]
    intro hd
    have hd' := Int.natCast_dvd_natCast.mp hd
    apply NN_not_dvd p q m hp hq hqp (hjq m le_rfl)
    rw [← Nat.mul_div_cancel' (NN_dvd p q m hq (hjq m le_rfl))]
    exact Dvd.dvd.mul_left hd' _
  obtain ⟨N, hNdef⟩ : ∃ N : ℤ, N = (q : ℤ) ^ e * a ^ (m * q - p) * y
      - ∑ k ∈ range (m + 1), (dco p q e k : ℤ) * a ^ ((m - k) * q) := ⟨_, rfl⟩
  have hNq : ¬ (q : ℤ) ∣ N := by
    intro hN
    apply hdm
    have he1 : e ≠ 0 := by omega
    have h1 : (q : ℤ) ∣ (q : ℤ) ^ e * a ^ (m * q - p) * y
        - ∑ k ∈ range m, (dco p q e k : ℤ) * a ^ ((m - k) * q) := by
      apply dvd_sub
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self _ he1) _) _
      · exact Finset.dvd_sum (fun k hk => Dvd.dvd.mul_right (hdq k (Finset.mem_range.mp hk)) _)
    have h2 : N = ((q : ℤ) ^ e * a ^ (m * q - p) * y
        - ∑ k ∈ range m, (dco p q e k : ℤ) * a ^ ((m - k) * q)) - (dco p q e m : ℤ) := by
      rw [hNdef, Finset.sum_range_succ, Nat.sub_self, zero_mul, pow_zero, mul_one]; ring
    rw [h2] at hN
    have h3 := dvd_sub h1 hN
    simpa using h3
  -- size facts
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hqe : (q : ℤ) ^ e ≤ (q : ℤ) ^ (p - 1) := pow_le_pow_right₀ hq1 he
  have hqp1 : (q : ℤ) ^ (p - 1) ≤ (q : ℤ) ^ p - q - 1 := by
    have h1 : (q : ℤ) ^ p = (q : ℤ) ^ (p - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    have h2 : (q : ℤ) ≤ (q : ℤ) ^ (p - 1) := by
      calc (q : ℤ) = (q : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℤ) ^ (p - 1) := pow_le_pow_right₀ hq1 (by omega)
    have h3 : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    rw [h1]; nlinarith
  have hx1 : |x| - 1 ≤ |x - 1| := by
    have := abs_sub_abs_le_abs_sub x 1; rw [abs_one] at this; exact this
  have habs : |x - 1| = |a| ^ q := by rw [ha, abs_pow]
  have hDa : (q : ℤ) ^ e ≤ |a| ^ q := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℕ, a = b ∨ a = -b := ⟨a.natAbs, Int.natAbs_eq a⟩
  have hba : |a| = (b : ℤ) := by rcases hb with rfl | rfl <;> simp
  rw [hba] at hDa
  have hDbR : ((q ^ e : ℕ) : ℝ) ≤ (b : ℝ) ^ q := by exact_mod_cast hDa
  have hb2 : 2 ≤ b := by
    by_contra hb'
    push_neg at hb'
    have h1 : (b : ℤ) ^ q ≤ 1 := by
      have h4 : (b : ℤ) ≤ 1 := by exact_mod_cast (by omega : b ≤ 1)
      calc (b : ℤ) ^ q ≤ 1 ^ q := pow_le_pow_left₀ (by positivity) h4 q
        _ = 1 := one_pow q
    have h2 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ e := pow_le_pow_right₀ hq1 (by omega)
    have h3 : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    nlinarith
  have hd : ∀ k ≤ m, (((dco p q e k : ℤ)) : ℝ) = ((q ^ e : ℕ) : ℝ) * Ring.choose ((p : ℝ) / q) k := by
    intro k hk
    rw [Int.cast_natCast, coef_real p q k e hq (hjq k hk) (by have := hvk k hk; omega)]
    push_cast; ring
  have hNlt : |(N : ℝ)| < 1 := by
    rcases hb with rfl | rfl
    · -- positive case
      have hx' : x = (b : ℤ) ^ q + 1 := by linarith
      have hypos : 0 < y := by
        have h1 : 0 < y ^ q := by
          rw [← e1, hx']
          have h2 : (1 : ℤ) ≤ (b : ℤ) ^ q := by
            have : (1 : ℤ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
            exact one_le_pow₀ this
          have h3 : (2 : ℤ) ^ 1 ≤ ((b : ℤ) ^ q + 1) ^ p :=
            calc (2 : ℤ) ^ 1 ≤ ((b : ℤ) ^ q + 1) ^ 1 := by linarith
              _ ≤ ((b : ℤ) ^ q + 1) ^ p := pow_le_pow_right₀ (by linarith) hp.one_lt.le
          linarith
        exact hqo.pow_pos_iff.mp h1
      obtain ⟨Y, rfl⟩ : ∃ Y : ℕ, y = Y := ⟨y.natAbs, by omega⟩
      have hYz : (Y : ℤ) ^ q = ((b : ℤ) ^ q + 1) ^ p - 1 := by rw [← hx']; linarith
      have hY : (Y : ℝ) ^ q = ((b : ℝ) ^ q + 1) ^ p - 1 := by exact_mod_cast hYz
      have hAN := analytic_main p q m b Y (q ^ e) 1 (Or.inl rfl) (fun k => (dco p q e k : ℤ))
        hq3 hqp2 hmq hmq' hm2 hb2 hY hd hDbR
      simp only [one_pow, one_mul, Int.cast_natCast, Nat.cast_pow] at hAN
      have hNR : (N : ℝ) = (q : ℝ) ^ e * (b : ℝ) ^ (m * q - p) * (Y : ℝ)
          - ∑ k ∈ range (m + 1), ((dco p q e k : ℕ) : ℝ) * (b : ℝ) ^ ((m - k) * q) := by
        rw [hNdef]; norm_cast
      rw [hNR]; exact hAN
    · -- negative case
      have hx' : x = 1 - (b : ℤ) ^ q := by rw [hqo.neg_pow] at ha; linarith
      have hyneg : y < 0 := by
        have h1 : y ^ q < 0 := by
          rw [← e1, hx']
          have h2 : (1 : ℤ) ≤ (b : ℤ) ^ q - 1 := by
            have h4 : (2 : ℤ) ≤ b := by exact_mod_cast hb2
            have h5 : (2 : ℤ) ^ 1 ≤ (b : ℤ) ^ q :=
              calc (2 : ℤ) ^ 1 ≤ (b : ℤ) ^ 1 := by linarith
                _ ≤ (b : ℤ) ^ q := pow_le_pow_right₀ (by linarith) (by omega)
            linarith
          have e3 : (1 - (b : ℤ) ^ q) ^ p = -(((b : ℤ) ^ q - 1) ^ p) := by
            rw [show (1 - (b : ℤ) ^ q) = -((b : ℤ) ^ q - 1) by ring, hpo.neg_pow]
          rw [e3]
          have : (0 : ℤ) ≤ ((b : ℤ) ^ q - 1) ^ p := by positivity
          linarith
        exact hqo.pow_neg_iff.mp h1
      obtain ⟨Y, rfl⟩ : ∃ Y : ℕ, y = -(Y : ℤ) := ⟨y.natAbs, by omega⟩
      have hYz : (Y : ℤ) ^ q = ((b : ℤ) ^ q - 1) ^ p + 1 := by
        have e3 : (1 - (b : ℤ) ^ q) ^ p = -(((b : ℤ) ^ q - 1) ^ p) := by
          rw [show (1 - (b : ℤ) ^ q) = -((b : ℤ) ^ q - 1) by ring, hpo.neg_pow]
        rw [hx', hqo.neg_pow, e3] at h
        linarith
      have hY : (Y : ℝ) ^ q = ((b : ℝ) ^ q + (-1)) ^ p - (-1) := by
        have h1 : (Y : ℝ) ^ q = ((b : ℝ) ^ q - 1) ^ p + 1 := by exact_mod_cast hYz
        rw [h1]; ring
      have hAN := analytic_main p q m b Y (q ^ e) (-1) (Or.inr rfl) (fun k => (dco p q e k : ℤ))
        hq3 hqp2 hmq hmq' hm2 hb2 hY hd hDbR
      simp only [Int.cast_natCast, Nat.cast_pow] at hAN
      have hNR : (N : ℝ) = (q : ℝ) ^ e * (-(b : ℝ)) ^ (m * q - p) * (-(Y : ℝ))
          - ∑ k ∈ range (m + 1), ((dco p q e k : ℕ) : ℝ) * (-(b : ℝ)) ^ ((m - k) * q) := by
        rw [hNdef]; norm_cast
      have hs : ∑ k ∈ range (m + 1), ((dco p q e k : ℕ) : ℝ) * (-(b : ℝ)) ^ ((m - k) * q)
          = (-1) ^ m * ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((dco p q e k : ℕ) : ℝ) * (b : ℝ) ^ ((m - k) * q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [neg_pow, neg_one_pow_par2 m q k hqo hk']
        ring
      have hNR2 : (N : ℝ) = (-1) ^ m * ((q : ℝ) ^ e * (b : ℝ) ^ (m * q - p) * (Y : ℝ)
          - ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((dco p q e k : ℕ) : ℝ) * (b : ℝ) ^ ((m - k) * q)) := by
        rw [hNR, hs, neg_pow (b : ℝ) (m * q - p), neg_one_pow_par m q p hqo hpo hmq'.le]
        ring
      rw [hNR2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hAN
  have hN0 : N = 0 := by
    have h1 : |N| < 1 := by exact_mod_cast hNlt
    rw [abs_lt] at h1; omega
  exact hNq (hN0 ▸ dvd_zero _)

end A264752H

namespace A264752H

open Finset

/-- If `M^q - 1 = x^f` with `f` odd, then `q ∣ M^q - 1`. -/
lemma q_dvd_lo (M q x f : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hM : 2 ≤ M) (hf : 2 ≤ f)
    (hfo : Odd f) (h : M ^ q - 1 = x ^ f) : q ∣ M ^ q - 1 := by
  have hpf : (Nat.minFac f).Prime := Nat.minFac_prime (by omega)
  set p := Nat.minFac f with hpdef
  have hpd : p ∣ f := Nat.minFac_dvd f
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpd; exact (Nat.not_even_iff_odd.mpr hfo) (even_iff_two_dvd.mpr hpd)
  have hp3 : 3 ≤ p := by have := hpf.two_le; omega
  obtain ⟨c, hc⟩ := hpd
  set X := x ^ c with hXdef
  have hX : M ^ q - 1 = X ^ p := by rw [h, hc, pow_mul', hXdef]
  have hMq : 4 ≤ M ^ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
      _ ≤ M ^ q := Nat.pow_le_pow_right (by omega) (by omega)
  have hX1 : 1 ≤ X := by
    by_contra h0; push_neg at h0
    have : X = 0 := by omega
    rw [this, zero_pow (by omega)] at hX; omega
  have hz : (M : ℤ) ^ q - (X : ℤ) ^ p = 1 := by
    have : ((M ^ q - 1 : ℕ) : ℤ) = ((X ^ p : ℕ) : ℤ) := by rw [hX]
    push_cast [Nat.cast_sub (by omega : 1 ≤ M ^ q)] at this
    linarith
  rw [hX]
  refine Nat.dvd_trans ?_ (dvd_pow_self X (by omega))
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have := cassels_py q p hq hpf hlt hp3 (M : ℤ) (X : ℤ) (by positivity) (by positivity) hz
    exact Int.natCast_dvd_natCast.mp this
  · exfalso
    rw [heq] at hz
    have hXM : X < M := by
      by_contra hc'; push_neg at hc'
      have : (M : ℤ) ^ q ≤ (X : ℤ) ^ q := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc') q
      linarith
    have h1 := pow_add_one_gt X q hX1 (by omega)
    have h2 : (X + 1) ^ q ≤ M ^ q := Nat.pow_le_pow_left (by omega) q
    have h3 : ((X ^ q + 1 : ℕ) : ℤ) = (M : ℤ) ^ q := by push_cast; linarith
    have h4 : X ^ q + 1 = M ^ q := by exact_mod_cast h3
    omega
  · have hpo : Odd p := hpf.odd_of_ne_two hp2
    have hqo : Odd q := hq.odd_of_ne_two (by omega)
    have hz' : (-(X : ℤ)) ^ p - (-(M : ℤ)) ^ q = 1 := by
      rw [hpo.neg_pow, hqo.neg_pow]; linarith
    have := cassels_qx p q hpf hq hgt hq3 (-(X : ℤ)) (-(M : ℤ)) (by
      have : (0 : ℤ) < X := by exact_mod_cast hX1
      linarith) (by
      have : (2 : ℤ) ≤ M := by exact_mod_cast hM
      linarith) hz'
    rw [dvd_neg] at this
    exact Int.natCast_dvd_natCast.mp this

/-- If `M^q + 1 = y^g`, then `q ∣ M^q + 1`. -/
lemma q_dvd_hi (M q y g : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hM : 2 ≤ M) (hg : 2 ≤ g)
    (h : M ^ q + 1 = y ^ g) : q ∣ M ^ q + 1 := by
  rcases Nat.even_or_odd g with hge | hgo
  · obtain ⟨c, hc⟩ := hge
    have hZ : (y ^ c) ^ 2 = M ^ q + 1 := by rw [h, hc, ← pow_mul]; ring_nf
    have := nagell (y ^ c) M q hq hq3 hM hZ
    rw [← hZ]
    exact Nat.dvd_trans this (dvd_pow_self _ (by norm_num))
  · have hrf : (Nat.minFac g).Prime := Nat.minFac_prime (by omega)
    set r := Nat.minFac g with hrdef
    have hrd : r ∣ g := Nat.minFac_dvd g
    have hr2 : r ≠ 2 := by
      intro h2; rw [h2] at hrd; exact (Nat.not_even_iff_odd.mpr hgo) (even_iff_two_dvd.mpr hrd)
    have hr3 : 3 ≤ r := by have := hrf.two_le; omega
    obtain ⟨c, hc⟩ := hrd
    set Y := y ^ c with hYdef
    have hY : M ^ q + 1 = Y ^ r := by rw [h, hc, pow_mul', hYdef]
    have hz : (Y : ℤ) ^ r - (M : ℤ) ^ q = 1 := by
      have : ((M ^ q + 1 : ℕ) : ℤ) = ((Y ^ r : ℕ) : ℤ) := by rw [hY]
      push_cast at this
      linarith
    have hY1 : 1 ≤ Y := by
      by_contra h0; push_neg at h0
      have : Y = 0 := by omega
      rw [this, zero_pow (by omega)] at hY; omega
    rw [hY]
    refine Nat.dvd_trans ?_ (dvd_pow_self Y (by omega))
    have hro : Odd r := hrf.odd_of_ne_two hr2
    have hqo : Odd q := hq.odd_of_ne_two (by omega)
    rcases lt_trichotomy r q with hlt | heq | hgt
    · have hz' : (-(M : ℤ)) ^ q - (-(Y : ℤ)) ^ r = 1 := by
        rw [hro.neg_pow, hqo.neg_pow]; linarith
      have := cassels_py q r hq hrf hlt hr3 (-(M : ℤ)) (-(Y : ℤ)) (by
        have : (2 : ℤ) ≤ M := by exact_mod_cast hM
        linarith) (by
        have : (0 : ℤ) < Y := by exact_mod_cast hY1
        linarith) hz'
      rw [dvd_neg] at this
      exact Int.natCast_dvd_natCast.mp this
    · exfalso
      rw [heq] at hY
      have hMY : M < Y := by
        by_contra hc'; push_neg at hc'
        have : Y ^ q ≤ M ^ q := Nat.pow_le_pow_left hc' q
        omega
      have h1 := pow_add_one_gt M q (by omega) (by omega)
      have h2 : (M + 1) ^ q ≤ Y ^ q := Nat.pow_le_pow_left (by omega) q
      omega
    · have := cassels_qx r q hrf hq hgt hq3 (Y : ℤ) (M : ℤ) (by positivity) (by positivity) hz
      exact Int.natCast_dvd_natCast.mp this

lemma sq_mod_four (z : ℕ) : z ^ 2 % 4 ≠ 3 := by
  have e : z ^ 2 % 4 = (z % 4) ^ 2 % 4 := Nat.pow_mod z 2 4
  obtain ⟨r, hr⟩ : ∃ r, r = z % 4 := ⟨_, rfl⟩
  have h : r < 4 := by rw [hr]; exact Nat.mod_lt z (by norm_num)
  rw [← hr] at e
  interval_cases r <;> simp at e <;> omega

lemma not_square_lo (P x f : ℕ) (h4 : P % 4 = 0) (hP : 1 ≤ P) (hf : 2 ≤ f) (h : P - 1 = x ^ f) :
    Odd f := by
  rcases Nat.even_or_odd f with ⟨c, hc⟩ | ho
  · exfalso
    have h1 : P - 1 = (x ^ c) ^ 2 := by rw [h, hc, ← pow_mul]; ring_nf
    have h2 := sq_mod_four (x ^ c)
    rw [← h1] at h2
    omega
  · exact ho

/-- Squares: `s^2 - 1` (with `s` even, `s ≥ 4`) is neither prime nor a perfect power. -/
lemma square_case (s : ℕ) (hs : 4 ≤ s) (hse : Even s)
    (hlo : (s ^ 2 - 1).Prime ∨ ∃ x f : ℕ, 2 ≤ f ∧ s ^ 2 - 1 = x ^ f) : False := by
  have hfac : s ^ 2 - 1 = (s - 1) * (s + 1) := by
    have : 1 ≤ s := by omega
    zify [Nat.one_le_pow 2 s (by omega), this]; ring
  rcases hlo with hpr | ⟨x, f, hf, hx⟩
  · have hd : s - 1 ∣ s ^ 2 - 1 := by rw [hfac]; exact dvd_mul_right _ _
    rcases hpr.eq_one_or_self_of_dvd _ hd with h1 | h1
    · omega
    · rw [hfac] at h1
      have : (s - 1) * 1 < (s - 1) * (s + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  · have h4 : (s ^ 2) % 4 = 0 := by
      obtain ⟨r, hr⟩ := hse
      rw [hr]; ring_nf; omega
    have hfo := not_square_lo (s ^ 2) x f h4 (by nlinarith) hf hx
    obtain ⟨r, hr⟩ := hse
    have hcop : IsCoprime ((s : ℤ) - 1) ((s : ℤ) + 1) :=
      ⟨(r : ℤ), 1 - (r : ℤ), by rw [hr]; push_cast; ring⟩
    have hz : ((s : ℤ) - 1) * ((s : ℤ) + 1) = (x : ℤ) ^ f := by
      have : (((s - 1) * (s + 1) : ℕ) : ℤ) = ((x ^ f : ℕ) : ℤ) := by rw [← hfac, hx]
      push_cast [Nat.cast_sub (by omega : 1 ≤ s)] at this
      exact this
    obtain ⟨u, hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hfo hz
    obtain ⟨w, hw⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hfo hz
    have hs4 : (4 : ℤ) ≤ s := by exact_mod_cast hs
    have hupos : 0 < u := by
      have : 0 < u ^ f := by rw [← hu]; linarith
      exact hfo.pow_pos_iff.mp this
    have hwpos : 0 < w := by
      have : 0 < w ^ f := by rw [← hw]; linarith
      exact hfo.pow_pos_iff.mp this
    have huw : u < w := by
      by_contra hc; push_neg at hc
      have : w ^ f ≤ u ^ f := pow_le_pow_left₀ hwpos.le hc f
      linarith
    have hgs := geom_sum₂_mul w u f
    have hdiff : w ^ f - u ^ f = 2 := by rw [← hw, ← hu]; ring
    have hS : (f : ℤ) ≤ ∑ i ∈ range f, w ^ i * u ^ (f - 1 - i) := by
      have h1 : ∀ i ∈ range f, (1 : ℤ) ≤ w ^ i * u ^ (f - 1 - i) := by
        intro i _
        have h2 : (1 : ℤ) ≤ w ^ i := one_le_pow₀ (by linarith)
        have h3 : (1 : ℤ) ≤ u ^ (f - 1 - i) := one_le_pow₀ (by linarith)
        nlinarith
      have h4 := Finset.card_nsmul_le_sum (range f) _ _ h1
      simpa using h4
    have hf3 : (3 : ℤ) ≤ f := by
      obtain ⟨c, hc⟩ := hfo
      have : 3 ≤ f := by omega
      exact_mod_cast this
    rw [hdiff] at hgs
    have hwu : (1 : ℤ) ≤ w - u := by linarith
    have hS0 : (0 : ℤ) ≤ ∑ i ∈ range f, w ^ i * u ^ (f - 1 - i) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hwu hS0]

lemma good_mod4 (n : ℕ) (h4 : n % 4 = 2) (h2 : 2 < n) : OMA.S_oeis_a264752.IsGood n := by
  refine ⟨by omega, ?_, ?_⟩
  · intro hp
    have h2d : 2 ∣ n := by omega
    rcases (Nat.dvd_prime hp).mp h2d with h | h <;> omega
  · rintro ⟨m, e, he, rfl⟩
    have h2m : 2 ∣ m := by
      have : 2 ∣ m ^ e := by omega
      exact Nat.prime_two.dvd_of_dvd_pow this
    obtain ⟨c, rfl⟩ := h2m
    have : 4 ∣ (2 * c) ^ e := by
      rw [show e = 2 + (e - 2) by omega, pow_add]
      exact Dvd.dvd.mul_right ⟨c ^ 2, by ring⟩ _
    omega

lemma bad_cases (n : ℕ) (hn : 1 < n) (h : ¬ OMA.S_oeis_a264752.IsGood n) :
    n.Prime ∨ ∃ m e : ℕ, 2 ≤ e ∧ n = m ^ e := by
  unfold OMA.S_oeis_a264752.IsGood at h
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨hn, hc.1, ?_⟩
  rintro ⟨m, e, he, hme⟩
  exact hc.2 m e he hme

theorem core (P : ℕ) (hP : 12 ≤ P) (h4 : P % 4 = 0) (hpow : ∃ m e : ℕ, 2 ≤ e ∧ P = m ^ e)
    (hlo : (P - 1).Prime ∨ ∃ x f : ℕ, 2 ≤ f ∧ P - 1 = x ^ f)
    (hhi : (P + 1).Prime ∨ ∃ y g : ℕ, 2 ≤ g ∧ P + 1 = y ^ g) : False := by
  obtain ⟨m, e, he, hPm⟩ := hpow
  rcases Nat.even_or_odd e with ⟨c, hc⟩ | heo
  · -- P is a square
    have hsq : P = (m ^ c) ^ 2 := by rw [hPm, hc, ← pow_mul]; ring_nf
    set s := m ^ c with hsdef
    have hs4 : 4 ≤ s := by
      by_contra h0; push_neg at h0
      have : s ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hse : Even s := by
      have h2 : 2 ∣ s ^ 2 := by omega
      exact even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h2)
    rw [hsq] at hlo
    exact square_case s hs4 hse hlo
  · have hqf : (Nat.minFac e).Prime := Nat.minFac_prime (by omega)
    set q := Nat.minFac e with hqdef
    have hqd : q ∣ e := Nat.minFac_dvd e
    have hq2 : q ≠ 2 := by
      intro h2; rw [h2] at hqd; exact (Nat.not_even_iff_odd.mpr heo) (even_iff_two_dvd.mpr hqd)
    have hq3 : 3 ≤ q := by have := hqf.two_le; omega
    have hqo : Odd q := hqf.odd_of_ne_two hq2
    obtain ⟨c, hc⟩ := hqd
    set M := m ^ c with hMdef
    have hPM : P = M ^ q := by rw [hPm, hc, pow_mul', hMdef]
    have hM2 : 2 ≤ M := by
      by_contra h0; push_neg at h0
      have : M ^ q ≤ 1 ^ q := Nat.pow_le_pow_left (by omega) q
      rw [one_pow] at this; omega
    -- the upper neighbour
    have hhi' : ∃ y g : ℕ, 2 ≤ g ∧ M ^ q + 1 = y ^ g := by
      rcases hhi with hpr | ⟨y, g, hg, hy⟩
      · exfalso
        have hd : M + 1 ∣ M ^ q + 1 := by
          have := hqo.nat_add_dvd_pow_add_pow M 1
          rwa [one_pow] at this
        rw [hPM] at hpr
        rcases hpr.eq_one_or_self_of_dvd _ hd with h1 | h1
        · omega
        · have : M ^ 2 ≤ M ^ q := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
      · exact ⟨y, g, hg, by rw [← hPM]; exact hy⟩
    obtain ⟨y, g, hg, hy⟩ := hhi'
    have hdhi := q_dvd_hi M q y g hqf hq3 hM2 hg hy
    rcases hlo with hpr | ⟨x, f, hf, hx⟩
    · -- P - 1 prime: then M = 2
      have hd : M - 1 ∣ M ^ q - 1 := by
        have := Nat.sub_dvd_pow_sub_pow M 1 q
        rwa [one_pow] at this
      rw [hPM] at hpr
      rcases hpr.eq_one_or_self_of_dvd _ hd with h1 | h1
      · have hM : M = 2 := by omega
        rw [hM] at hdhi hPM
        haveI := Fact.mk hqf
        have h3 : ((2 ^ q + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdhi
        push_cast at h3
        rw [ZMod.pow_card] at h3
        have h5 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h3
        have h6 := (ZMod.natCast_eq_zero_iff _ _).mp h5
        have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hqf Nat.prime_three).mp h6
        rw [hq3'] at hPM
        norm_num at hPM
        omega
      · have : M ^ 2 ≤ M ^ q := Nat.pow_le_pow_right (by omega) (by omega)
        have : M < M ^ 2 := by nlinarith
        omega
    · have hfo := not_square_lo P x f h4 (by omega) hf hx
      rw [hPM] at hx
      have hdlo := q_dvd_lo M q x f hqf hq3 hM2 hf hfo hx
      have h3 : M ^ q + 1 = (M ^ q - 1) + 2 := by
        have : 1 ≤ M ^ q := Nat.one_le_pow _ _ (by omega)
        omega
      rw [h3] at hdhi
      have h2 := (Nat.dvd_add_right hdlo).mp hdhi
      have := Nat.le_of_dvd (by norm_num) h2
      omega

theorem window (k : ℕ) (hk : 11 ≤ k) :
    OMA.S_oeis_a264752.IsGood k ∨ OMA.S_oeis_a264752.IsGood (k + 1) ∨
      OMA.S_oeis_a264752.IsGood (k + 2) := by
  by_contra hall
  push_neg at hall
  obtain ⟨h0, h1, h2⟩ := hall
  have hk4 : k % 4 = 3 := by
    have := Nat.mod_lt k (show 0 < 4 by norm_num)
    by_contra hc
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 := by omega
    rcases this with h | h | h
    · exact h2 (good_mod4 _ (by omega) (by omega))
    · exact h1 (good_mod4 _ (by omega) (by omega))
    · exact h0 (good_mod4 _ (by omega) (by omega))
  have hpow : ∃ m e : ℕ, 2 ≤ e ∧ k + 1 = m ^ e := by
    rcases bad_cases (k + 1) (by omega) h1 with hp | hp
    · exfalso
      have h2d : 2 ∣ k + 1 := by omega
      rcases (Nat.dvd_prime hp).mp h2d with h | h <;> omega
    · exact hp
  have hlo := bad_cases k (by omega) h0
  have hhi := bad_cases (k + 2) (by omega) h2
  exact core (k + 1) (by omega) (by omega) hpow (by simpa using hlo) (by simpa using hhi)

lemma good_ge (n : ℕ) (h : OMA.S_oeis_a264752.IsGood n) : 10 ≤ n ∨ n = 6 := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hc
  push_neg at hc
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases n
  · exact h2 Nat.prime_two
  · exact h2 Nat.prime_three
  · exact h3 ⟨2, 2, le_refl _, by norm_num⟩
  · exact h2 Nat.prime_five
  · exact hc2 rfl
  · exact h2 (by norm_num)
  · exact h3 ⟨2, 3, by norm_num, by norm_num⟩
  · exact h3 ⟨3, 2, le_refl _, by norm_num⟩

lemma good_infinite : (Set.ofPred OMA.S_oeis_a264752.IsGood).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  exact ⟨4 * n + 6, good_mod4 _ (by omega) (by omega), by omega⟩

end A264752H

theorem OMA.solution : type_of% @OMA.S_oeis_a264752.main := by
  intro n hn
  have hinf := A264752H.good_infinite
  unfold OMA.S_oeis_a264752.a OMA.S_oeis_a264752.b
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hj : 1 ≤ j := by omega
  have hg : OMA.S_oeis_a264752.IsGood (Nat.nth OMA.S_oeis_a264752.IsGood j) :=
    Nat.nth_mem_of_infinite hinf j
  have h0 : OMA.S_oeis_a264752.IsGood (Nat.nth OMA.S_oeis_a264752.IsGood 0) :=
    Nat.nth_mem_of_infinite hinf 0
  have hlt0 : Nat.nth OMA.S_oeis_a264752.IsGood 0 < Nat.nth OMA.S_oeis_a264752.IsGood j :=
    Nat.nth_strictMono hinf (by omega)
  have hg10 : 10 ≤ Nat.nth OMA.S_oeis_a264752.IsGood j := by
    rcases A264752H.good_ge _ hg with h | h
    · exact h
    · rcases A264752H.good_ge _ h0 with h' | h' <;> omega
  have hlt1 : Nat.nth OMA.S_oeis_a264752.IsGood j < Nat.nth OMA.S_oeis_a264752.IsGood (j + 1) :=
    Nat.nth_strictMono hinf (by omega)
  obtain ⟨w, hw1, hw2, hw⟩ : ∃ w, Nat.nth OMA.S_oeis_a264752.IsGood j < w ∧
      w ≤ Nat.nth OMA.S_oeis_a264752.IsGood j + 3 ∧ OMA.S_oeis_a264752.IsGood w := by
    rcases A264752H.window (Nat.nth OMA.S_oeis_a264752.IsGood j + 1) (by omega) with h | h | h
    · exact ⟨_, by omega, by omega, h⟩
    · exact ⟨_, by omega, by omega, h⟩
    · exact ⟨_, by omega, by omega, h⟩
  have hle : Nat.nth OMA.S_oeis_a264752.IsGood (j + 1) ≤ w := by
    by_contra hc
    push_neg at hc
    have := Nat.le_nth_of_lt_nth_succ hc hw
    omega
  omega
