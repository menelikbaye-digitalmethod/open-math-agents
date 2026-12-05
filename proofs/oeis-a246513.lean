import OMAStatements.S_oeis_a246513

namespace OEISA246513Proof

open Finset

private def bZ (k : ℕ) : ℤ := (OMA.S_oeis_a246513.b k : ℤ)

private def b0 (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ))

private lemma choose_mul_succ_eq (n r : ℕ) :
    (r + 1) * (n + 1).choose (r + 1) = (n + 1) * n.choose r := by
  have h1 : (n + 1).choose (r + 1) = n.choose r + n.choose (r + 1) :=
    Nat.choose_succ_succ n r
  have h2 : n.choose (r + 1) * (r + 1) = n.choose r * (n - r) :=
    Nat.choose_succ_right_eq n r
  by_cases hr : r ≤ n
  · zify [hr] at h2 ⊢
    rw [h1]
    push_cast
    linarith
  · have ha : n.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hb : (n + 1).choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [ha, hb]

private lemma central_binom_succ (r : ℕ) :
    (r + 1) * (2 * (r + 1)).choose (r + 1) = 2 * (2 * r + 1) * (2 * r).choose r := by
  have h1 : (r + 1) * (2 * r + 1 + 1).choose (r + 1) = (2 * r + 2) * (2 * r + 1).choose r := by
    simpa [Nat.add_assoc] using choose_mul_succ_eq (2 * r + 1) r
  have h2 : (r + 1) * (2 * r + 1).choose (r + 1) = (2 * r + 1) * (2 * r).choose r :=
    choose_mul_succ_eq (2 * r) r
  have h3 : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
    rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1)]
    congr 1; omega
  have h4 : (r + 1) * ((r + 1) * (2 * (r + 1)).choose (r + 1)) =
      (r + 1) * (2 * (2 * r + 1) * (2 * r).choose r) := by
    calc (r + 1) * ((r + 1) * (2 * (r + 1)).choose (r + 1))
        = (r + 1) * ((r + 1) * (2 * r + 1 + 1).choose (r + 1)) := by
            rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
      _ = (r + 1) * ((2 * r + 2) * (2 * r + 1).choose r) := by rw [h1]
      _ = (2 * r + 2) * ((r + 1) * (2 * r + 1).choose (r + 1)) := by rw [← h3]; ring
      _ = (2 * r + 2) * ((2 * r + 1) * (2 * r).choose r) := by rw [h2]
      _ = (r + 1) * (2 * (2 * r + 1) * (2 * r).choose r) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h4

private lemma two_dvd_central_binom (m : ℕ) : 2 ∣ (2 * (m + 1)).choose (m + 1) := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, Nat.choose_succ_succ]
  have hs : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  rw [hs, ← two_mul]
  exact dvd_mul_right 2 _

private lemma b0_mod_two (k : ℕ) : ∃ m : ℤ, b0 k = 2 * m + 1 := by
  rw [b0, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.mul_zero, Nat.cast_one, one_pow, mul_one]
  have hdvd : (2 : ℤ) ∣ ∑ j ∈ Finset.range k,
      ((k.choose (j + 1) : ℤ) ^ 2 * ((2 * (j + 1)).choose (j + 1) : ℤ)) := by
    refine Finset.dvd_sum fun j _ => ?_
    refine dvd_mul_of_dvd_right ?_ _
    exact Int.natCast_dvd_natCast.mpr (two_dvd_central_binom j)
  rcases hdvd with ⟨m, hm⟩
  exact ⟨m, by linarith⟩

private lemma choose_rel_int (k m : ℕ) :
    ((m : ℤ) + 1) * (k.choose (m + 1) : ℤ) = ((k : ℤ) - (m : ℤ)) * (k.choose m : ℤ) := by
  by_cases hm : m ≤ k
  · have h := Nat.choose_succ_right_eq k m
    zify [hm] at h ⊢
    linarith
  · have h1 : k.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : k.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private lemma choose_pred_rel_int {k j : ℕ} (hk : 1 ≤ k) :
    (k : ℤ) * ((k - 1).choose j : ℤ) = ((k : ℤ) - (j : ℤ)) * (k.choose j : ℤ) := by
  obtain ⟨k0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  cases j with
  | zero => simp
  | succ m =>
    have hpas : ((k0 + 1).choose (m + 1) : ℤ) = (k0.choose m : ℤ) + (k0.choose (m + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ k0 m
    have hrel := choose_rel_int k0 m
    rw [hpas]
    push_cast
    linarith

private def D_term (k j : ℕ) : ℤ :=
  (k.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) * (3 * (j : ℤ) - 2 * (k : ℤ))

private def G_term (k j : ℕ) : ℤ :=
  -(j : ℤ) * ((k.choose (j - 1) : ℤ) ^ 2) * ((2 * j).choose j : ℤ)

private lemma D_step (k j : ℕ) : D_term (k + 1) j - D_term k j = G_term k (j + 1) - G_term k j := by
  cases j with
  | zero =>
    simp [D_term, G_term]
    ring
  | succ m =>
    simp only [D_term, G_term, Nat.succ_sub_one]
    have hcb : ((m + 2 : ℕ) : ℤ) * ((2 * (m + 2)).choose (m + 2) : ℤ) =
        2 * (2 * (m : ℤ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℤ) := by
      have := central_binom_succ (m + 1)
      exact_mod_cast (by simpa [Nat.mul_add, Nat.add_assoc] using this :
        (m + 2) * (2 * (m + 2)).choose (m + 2) = 2 * (2 * m + 3) * (2 * (m + 1)).choose (m + 1))
    have hpas : ((k + 1).choose (m + 1) : ℤ) = (k.choose m : ℤ) + (k.choose (m + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ k m
    have hrel := choose_rel_int k m
    set u : ℤ := (k.choose m : ℤ)
    set v : ℤ := (k.choose (m + 1) : ℤ)
    set c : ℤ := ((2 * (m + 1)).choose (m + 1) : ℤ)
    rw [hpas]
    have hg : -((m + 1 + 1 : ℕ) : ℤ) * v ^ 2 * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℤ) =
        -(2 * (2 * (m : ℤ) + 3) * c) * v ^ 2 := by
      have : ((m + 1 + 1 : ℕ) : ℤ) * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℤ) =
          2 * (2 * (m : ℤ) + 3) * c := by
        simpa [Nat.add_assoc] using hcb
      linear_combination -v ^ 2 * this
    rw [hg]
    push_cast
    have hrel' : ((m : ℤ) + 1) * v - ((k : ℤ) - m) * u = 0 := by linarith
    linear_combination 2 * c * (u + 2 * v) * hrel'

private lemma sum_D_zero (k : ℕ) : ∑ j ∈ Finset.range (k + 1), D_term k j = 0 := by
  induction k with
  | zero => simp [D_term]
  | succ k ih =>
    have h1 : ∑ j ∈ Finset.range (k + 2), D_term (k + 1) j -
        ∑ j ∈ Finset.range (k + 2), D_term k j =
        ∑ j ∈ Finset.range (k + 2), (G_term k (j + 1) - G_term k j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => D_step k j
    rw [Finset.sum_range_sub (G_term k) (k + 2)] at h1
    have hg0 : G_term k 0 = 0 := by simp [G_term]
    have hgk : G_term k (k + 2) = 0 := by
      simp [G_term]
    have hdk : D_term k (k + 1) = 0 := by
      simp [D_term]
    have hsplit : ∑ j ∈ Finset.range (k + 2), D_term k j =
        ∑ j ∈ Finset.range (k + 1), D_term k j + D_term k (k + 1) :=
      Finset.sum_range_succ (D_term k) (k + 1)
    rw [hsplit, hdk, add_zero, ih] at h1
    linarith [hg0, hgk]

private lemma three_mul_bZ_eq (k : ℕ) : 3 * bZ k = (4 * (k : ℤ) + 3) * b0 k := by
  have hD := sum_D_zero k
  have hsub : 3 * bZ k - (4 * (k : ℤ) + 3) * b0 k = 2 * ∑ j ∈ Finset.range (k + 1), D_term k j := by
    simp only [bZ, OMA.S_oeis_a246513.b, b0, D_term]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

private def L_term (k j : ℕ) : ℤ :=
  ((k : ℤ) + 1) ^ 2 * ((k + 1).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) -
    (10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 3) * (k.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) +
    9 * (k : ℤ) ^ 2 * ((k - 1).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)

private def G0_term (k j : ℕ) : ℤ :=
  (k.choose (j - 1) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) * (j : ℤ) *
    (3 * (j : ℤ) - 4 * (k : ℤ) - 4)

private lemma L_step {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    L_term k j = G0_term k (j + 1) - G0_term k j := by
  cases j with
  | zero =>
    simp [L_term, G0_term]
    ring
  | succ m =>
    simp only [L_term, G0_term, Nat.succ_sub_one]
    have hcb : ((m + 2 : ℕ) : ℤ) * ((2 * (m + 2)).choose (m + 2) : ℤ) =
        2 * (2 * (m : ℤ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℤ) := by
      have := central_binom_succ (m + 1)
      exact_mod_cast (by simpa [Nat.mul_add, Nat.add_assoc] using this :
        (m + 2) * (2 * (m + 2)).choose (m + 2) = 2 * (2 * m + 3) * (2 * (m + 1)).choose (m + 1))
    have hpas : ((k + 1).choose (m + 1) : ℤ) = (k.choose m : ℤ) + (k.choose (m + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ k m
    have hpred : (k : ℤ) * ((k - 1).choose (m + 1) : ℤ) =
        ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) * (k.choose (m + 1) : ℤ) :=
      choose_pred_rel_int hk
    have hrel := choose_rel_int k m
    set u : ℤ := (k.choose m : ℤ)
    set v : ℤ := (k.choose (m + 1) : ℤ)
    set c : ℤ := ((2 * (m + 1)).choose (m + 1) : ℤ)
    have hpred2 : 9 * (k : ℤ) ^ 2 * ((k - 1).choose (m + 1) : ℤ) ^ 2 * c =
        9 * ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) ^ 2 * v ^ 2 * c := by
      calc 9 * (k : ℤ) ^ 2 * ((k - 1).choose (m + 1) : ℤ) ^ 2 * c
          = 9 * ((k : ℤ) * ((k - 1).choose (m + 1) : ℤ)) ^ 2 * c := by ring
        _ = 9 * (((k : ℤ) - ((m + 1 : ℕ) : ℤ)) * v) ^ 2 * c := by rw [hpred]
        _ = 9 * ((k : ℤ) - ((m + 1 : ℕ) : ℤ)) ^ 2 * v ^ 2 * c := by ring
    have hg : v ^ 2 * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℤ) * ((m + 1 + 1 : ℕ) : ℤ) *
          (3 * ((m + 1 + 1 : ℕ) : ℤ) - 4 * (k : ℤ) - 4) =
        v ^ 2 * (2 * (2 * (m : ℤ) + 3) * c) *
          (3 * ((m + 1 + 1 : ℕ) : ℤ) - 4 * (k : ℤ) - 4) := by
      have : ((m + 1 + 1 : ℕ) : ℤ) * ((2 * (m + 1 + 1)).choose (m + 1 + 1) : ℤ) =
          2 * (2 * (m : ℤ) + 3) * c := by
        simpa [Nat.add_assoc] using hcb
      linear_combination v ^ 2 * (3 * ((m + 1 + 1 : ℕ) : ℤ) - 4 * (k : ℤ) - 4) * this
    rw [hpas, hpred2, hg]
    push_cast
    have hrel' : ((m : ℤ) + 1) * v - ((k : ℤ) - m) * u = 0 := by linarith
    linear_combination c * ((3 * (m : ℤ) - k + 2) * u - (3 * (m : ℤ) + 2 * k + 5) * v) * hrel'

private lemma b0_rec {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℤ) + 1) ^ 2 * b0 (k + 1) - (10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 3) * b0 k +
      9 * (k : ℤ) ^ 2 * b0 (k - 1) = 0 := by
  have hsum : ∑ j ∈ Finset.range (k + 2), L_term k j =
      ∑ j ∈ Finset.range (k + 2), (G0_term k (j + 1) - G0_term k j) :=
    Finset.sum_congr rfl fun j _ => L_step hk j
  rw [Finset.sum_range_sub (G0_term k) (k + 2)] at hsum
  have hg0 : G0_term k 0 = 0 := by simp [G0_term]
  have hgk : G0_term k (k + 2) = 0 := by
    simp [G0_term]
  rw [hg0, hgk, sub_zero] at hsum
  have h1 : ∑ j ∈ Finset.range (k + 2), ((k.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)) = b0 k := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]
    simp [b0]
  have h2 : ∑ j ∈ Finset.range (k + 2), (((k - 1).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)) =
      b0 (k - 1) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k + 1)]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]
    have hk1 : k - 1 + 1 = k := by omega
    simp [b0, hk1]
  have hL : ∑ j ∈ Finset.range (k + 2), L_term k j =
      ((k : ℤ) + 1) ^ 2 * b0 (k + 1) - (10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 3) * b0 k +
        9 * (k : ℤ) ^ 2 * b0 (k - 1) := by
    simp only [L_term, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ j ∈ Finset.range (k + 2),
        ((k : ℤ) + 1) ^ 2 * ((k + 1).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) =
        ((k : ℤ) + 1) ^ 2 * b0 (k + 1) := by
      rw [b0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hb : ∑ j ∈ Finset.range (k + 2),
        (10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 3) * (k.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) =
        (10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 3) * b0 k := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hc : ∑ j ∈ Finset.range (k + 2),
        9 * (k : ℤ) ^ 2 * ((k - 1).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) =
        9 * (k : ℤ) ^ 2 * b0 (k - 1) := by
      rw [← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [ha, hb, hc]
  linarith

private def Q6 (n : ℕ) : ℤ :=
  (5 - 2 * (n : ℤ)) * b0 n + (18 * (n : ℤ) - 27) * b0 (n - 1)

private lemma Q6_one : Q6 1 = 0 := by
  simp [Q6, b0, Finset.sum_range_succ]

private lemma Q6_step {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℤ) + 1) ^ 2 * Q6 (k + 1) - (k : ℤ) ^ 2 * Q6 k = 6 * (4 * (k : ℤ) * bZ k) := by
  have hrec := b0_rec hk
  have hb := three_mul_bZ_eq k
  simp only [Q6, Nat.add_sub_cancel]
  push_cast
  linear_combination (3 - 2 * (k : ℤ)) * hrec - 8 * (k : ℤ) * hb

private lemma sum_eq_Q6 {n : ℕ} (hn : 1 ≤ n) :
    6 * (4 * ∑ k ∈ Finset.range n, (k : ℤ) * bZ k) = (n : ℤ) ^ 2 * Q6 n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [Q6_one]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have ih' := ih hm1
      rw [Finset.sum_range_succ]
      have hstep := Q6_step hm1
      push_cast
      linarith

section FranelPoly

private abbrev R := Polynomial ℤ
private abbrev S := Polynomial R

private noncomputable def x : R := Polynomial.X
private noncomputable def Y : S := Polynomial.X

private lemma coeff_C_mul_Y_add_C_pow (a b : R) (n m : ℕ) :
    ((Polynomial.C b * Y + Polynomial.C a) ^ n).coeff m =
      if m ≤ n then (n.choose m : R) * b ^ m * a ^ (n - m) else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((Polynomial.C b * Y) ^ i * Polynomial.C a ^ (n - i) * (n.choose i : S)).coeff m =
        if m = i then (n.choose i : R) * b ^ i * a ^ (n - i) else 0 := by
    intro i _
    have heq : (Polynomial.C b * Y) ^ i * Polynomial.C a ^ (n - i) * (n.choose i : S) =
        Polynomial.C ((n.choose i : R) * b ^ i * a ^ (n - i)) * Y ^ i := by
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [heq, Y, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hm : m ≤ n <;> simp [hm]

private lemma coeff_one_add_x_pow (n m : ℕ) :
    ((1 + x) ^ n).coeff m = if m ≤ n then (n.choose m : ℤ) else 0 := by
  have h1 : (1 + x) ^ n = (Polynomial.C (1 : ℤ) * x + Polynomial.C 1) ^ n := by
    simp only [map_one, one_mul, add_comm]
  rw [h1, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((Polynomial.C (1 : ℤ) * x) ^ i * Polynomial.C (1 : ℤ) ^ (n - i) * (n.choose i : R)).coeff m =
        if m = i then (n.choose i : ℤ) else 0 := by
    intro i _
    have heq : (Polynomial.C (1 : ℤ) * x) ^ i * Polynomial.C (1 : ℤ) ^ (n - i) * (n.choose i : R) =
        Polynomial.C (n.choose i : ℤ) * x ^ i := by
      simp only [map_one, one_mul, one_pow, mul_one, ← map_natCast Polynomial.C (n.choose i)]
      ring
    rw [heq, x, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hm : m ≤ n <;> simp [hm]

private lemma coeff_one_add_x_pow_mul_x_pow (n d k : ℕ) (hd : d ≤ k) :
    ((1 + x) ^ n * x ^ d).coeff k = if k - d ≤ n then (n.choose (k - d) : ℤ) else 0 := by
  rw [x, Polynomial.coeff_mul_X_pow', if_pos hd, ← x, coeff_one_add_x_pow]

private lemma b0_eq_sum_franel (k : ℕ) :
    b0 k = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℤ) * ∑ m ∈ Finset.range (i + 1), (i.choose m : ℤ) ^ 3 := by
  let P : S := Polynomial.C (1 + x) * Y + Polynomial.C 1
  let Q : S := Polynomial.C x * Y + Polynomial.C (1 + x)
  let A : S := Polynomial.C x * Y
  let B : S := Polynomial.C (1 + x) * (1 + Y) * (1 + Polynomial.C x * Y)
  have hPQ : P * Q = B + A := by
    dsimp [P, Q, A, B]
    simp only [map_add, map_one]
    ring
  have hpow : P ^ k * Q ^ k = (B + A) ^ k := by
    rw [← mul_pow, hPQ]
  have hLHS : ((P ^ k * Q ^ k).coeff k).coeff k = b0 k := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P ^ k).coeff a * (Q ^ k).coeff b) k,
      Polynomial.finsetSum_coeff, b0]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hP : (P ^ k).coeff j = (k.choose j : R) * (1 + x) ^ j := by
      dsimp [P]
      rw [coeff_C_mul_Y_add_C_pow, if_pos hj_le]
      simp
    have hQ : (Q ^ k).coeff (k - j) =
        (k.choose (k - j) : R) * x ^ (k - j) * (1 + x) ^ (k - (k - j)) := by
      dsimp [Q]
      rw [coeff_C_mul_Y_add_C_pow, if_pos (Nat.sub_le k j)]
    rw [hP, hQ, Nat.choose_symm hj_le, Nat.sub_sub_self hj_le]
    have hmul : ((k.choose j : R) * (1 + x) ^ j *
          ((k.choose j : R) * x ^ (k - j) * (1 + x) ^ j)).coeff k =
        (k.choose j : ℤ) ^ 2 * ((1 + x) ^ (2 * j) * x ^ (k - j)).coeff k := by
      have heq : (k.choose j : R) * (1 + x) ^ j * ((k.choose j : R) * x ^ (k - j) * (1 + x) ^ j) =
          Polynomial.C ((k.choose j : ℤ) ^ 2) * ((1 + x) ^ (2 * j) * x ^ (k - j)) := by
        simp only [map_pow, map_natCast]
        ring
      rw [heq, Polynomial.coeff_C_mul]
    rw [hmul, coeff_one_add_x_pow_mul_x_pow (2 * j) (k - j) k (Nat.sub_le k j)]
    rw [Nat.sub_sub_self hj_le, if_pos (by omega : j ≤ 2 * j)]
  have hRHS : (((B + A) ^ k).coeff k).coeff k =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℤ) * ∑ m ∈ Finset.range (i + 1), (i.choose m : ℤ) ^ 3 := by
    rw [add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have heq : B ^ i * A ^ (k - i) * (k.choose i : S) =
        Polynomial.C ((k.choose i : R) * (1 + x) ^ i * x ^ (k - i)) *
          ((1 + Y) ^ i * (1 + Polynomial.C x * Y) ^ i) * Y ^ (k - i) := by
      dsimp [A, B]
      simp only [mul_pow, map_mul, map_pow, map_natCast]
      ring
    rw [heq, Y, Polynomial.coeff_mul_X_pow', if_pos (Nat.sub_le k i), Nat.sub_sub_self hi_le]
    rw [← Y, Polynomial.coeff_C_mul]
    have hinner : ((1 + Y) ^ i * (1 + Polynomial.C x * Y) ^ i).coeff i =
        ∑ m ∈ Finset.range (i + 1), (i.choose m : R) ^ 2 * x ^ m := by
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => ((1 + Y) ^ i).coeff a * ((1 + Polynomial.C x * Y) ^ i).coeff b) i]
      have hsym : ∑ m ∈ Finset.range (i + 1),
            ((1 + Y) ^ i).coeff m * ((1 + Polynomial.C x * Y) ^ i).coeff (i - m) =
          ∑ m ∈ Finset.range (i + 1),
            ((1 + Y) ^ i).coeff (i - m) * ((1 + Polynomial.C x * Y) ^ i).coeff m := by
        rw [← Finset.sum_range_reflect (fun m => ((1 + Y) ^ i).coeff (i - m) *
          ((1 + Polynomial.C x * Y) ^ i).coeff m) (i + 1)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [Nat.add_sub_cancel, Nat.sub_sub_self hm_le]
      rw [hsym]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hY1 : ((1 + Y) ^ i).coeff (i - m) = (i.choose m : R) := by
        have h1Y : (1 + Y) ^ i = (Polynomial.C 1 * Y + Polynomial.C 1) ^ i := by
          simp only [map_one, one_mul, add_comm]
        rw [h1Y, coeff_C_mul_Y_add_C_pow, if_pos (Nat.sub_le i m), Nat.choose_symm hm_le]
        simp
      have hY2 : ((1 + Polynomial.C x * Y) ^ i).coeff m = (i.choose m : R) * x ^ m := by
        have h1xY : (1 + Polynomial.C x * Y) ^ i = (Polynomial.C x * Y + Polynomial.C 1) ^ i := by
          simp only [map_one, add_comm]
        rw [h1xY, coeff_C_mul_Y_add_C_pow, if_pos hm_le]
        simp
      rw [hY1, hY2]
      ring
    rw [hinner, Finset.mul_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hprod : ((k.choose i : R) * (1 + x) ^ i * x ^ (k - i) *
          ((i.choose m : R) ^ 2 * x ^ m)).coeff k =
        (k.choose i : ℤ) * (i.choose m : ℤ) ^ 2 * ((1 + x) ^ i * x ^ (k - i + m)).coeff k := by
      have hp : (k.choose i : R) * (1 + x) ^ i * x ^ (k - i) *
            ((i.choose m : R) ^ 2 * x ^ m) =
          Polynomial.C ((k.choose i : ℤ) * (i.choose m : ℤ) ^ 2) *
            ((1 + x) ^ i * x ^ (k - i + m)) := by
        simp only [map_mul, map_pow, map_natCast]
        ring
      rw [hp, Polynomial.coeff_C_mul]
    rw [hprod, coeff_one_add_x_pow_mul_x_pow i (k - i + m) k (by omega)]
    rw [if_pos (by omega : k - (k - i + m) ≤ i)]
    have hsub : k - (k - i + m) = i - m := by omega
    rw [hsub, Nat.choose_symm hm_le]
    ring
  rw [← hLHS, hpow, hRHS]

end FranelPoly

private lemma three_dvd_b0 {k : ℕ} (hk : 1 ≤ k) : (3 : ℤ) ∣ b0 k := by
  change ((3 : ℕ) : ℤ) ∣ b0 k
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [b0_eq_sum_franel k]
  push_cast
  have hcube : ∀ z : ZMod 3, z ^ 3 = z := by decide
  have hinner : ∀ i : ℕ, ∑ m ∈ Finset.range (i + 1), ((i.choose m : ZMod 3) ^ 3) = (2 : ZMod 3) ^ i := by
    intro i
    simp_rw [hcube]
    have hbin := add_pow (1 : ZMod 3) (1 : ZMod 3) i
    simpa [one_pow, mul_one, one_add_one_eq_two] using hbin.symm
  simp_rw [hinner]
  have hbin2 := add_pow (2 : ZMod 3) (1 : ZMod 3) k
  have hsum2 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ZMod 3) * (2 : ZMod 3) ^ i =
      ((2 : ZMod 3) + 1) ^ k := by
    rw [hbin2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hsum2]
  have h3 : (2 : ZMod 3) + 1 = 0 := by decide
  rw [h3, zero_pow (by omega : k ≠ 0)]

private lemma six_dvd_Q6 {n : ℕ} (hn : 1 ≤ n) : (6 : ℤ) ∣ Q6 n := by
  have h2 : (2 : ℤ) ∣ Q6 n := by
    rcases b0_mod_two n with ⟨a, ha⟩
    rcases b0_mod_two (n - 1) with ⟨c, hc⟩
    refine ⟨(5 - 2 * (n : ℤ)) * a + (18 * (n : ℤ) - 27) * c + 8 * (n : ℤ) - 11, ?_⟩
    dsimp [Q6]
    rw [ha, hc]
    ring
  have h3 : (3 : ℤ) ∣ Q6 n := by
    rcases three_dvd_b0 hn with ⟨t, ht⟩
    refine ⟨(5 - 2 * (n : ℤ)) * t + (6 * (n : ℤ) - 9) * b0 (n - 1), ?_⟩
    dsimp [Q6]
    rw [ht]
    ring
  omega

end OEISA246513Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a246513.main := by
  intro n hn
  have hsum := OEISA246513Proof.sum_eq_Q6 hn
  rcases OEISA246513Proof.six_dvd_Q6 hn with ⟨q, hq⟩
  have hdivZ : (n : ℤ) ^ 2 ∣ 4 * ∑ k ∈ Finset.range n, (k : ℤ) * OEISA246513Proof.bZ k := by
    refine ⟨q, ?_⟩
    rw [hq] at hsum
    linarith
  have hcast : ((n ^ 2 : ℕ) : ℤ) ∣ ((4 * ∑ k ∈ Finset.range n, k * OMA.S_oeis_a246513.b k : ℕ) : ℤ) := by
    simpa [OEISA246513Proof.bZ] using hdivZ
  exact Int.natCast_dvd_natCast.mp hcast
