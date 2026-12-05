import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of Jacobi cube identity mod 2 for PartitionParity reduction H1. -/

open Finset
open scoped Classical

private def qBinom {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k

private lemma qBinom_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) {n k : ℕ} (h : n < k) :
    qBinom q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hk1 : n < k + 1 := by omega
      have hk2 : n < k := by omega
      simp [qBinom, ih hk1, ih hk2]

private lemma qBinom_self {R : Type*} [CommRing R] (q : R) (n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    have h0 : qBinom q n (n + 1) = 0 := qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)
    simp [qBinom, h0, ih]

private lemma qBinom_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qBinom q n 0 = 1 := by
  cases n <;> rfl

private def qProd {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

private lemma qProd_zero {R : Type*} [CommRing R] (q : R) : qProd q 0 = 1 := by simp [qProd]

private lemma qProd_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qProd q (n + 1) = qProd q n * (1 - q ^ (n + 1)) := by
  simp [qProd, Finset.prod_range_succ]

private lemma qBinom_mul_qProd {R : Type*} [CommRing R] (q : R) {n k : ℕ} (h : k ≤ n) :
    qProd q k * qProd q (n - k) * qBinom q n k = qProd q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qProd_zero, qBinom]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qProd_zero, qBinom]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [qBinom_self, qProd_zero]
      · have hkle : k ≤ n := by omega
        have hk1le : k + 1 ≤ n := by omega
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := ih hk1le
        have ih2 := ih hkle
        have hq1 : qProd q (k + 1) = qProd q k * (1 - q ^ (k + 1)) := qProd_succ q k
        have hq2 : qProd q (n - k) = qProd q (n - (k + 1)) * (1 - q ^ (n - k)) := by
          conv_lhs => rw [hnk, qProd_succ]
          have hpow : n - (k + 1) + 1 = n - k := by omega
          rw [hpow]
        have hqb : qBinom q (n + 1) (k + 1) =
            qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k := rfl
        have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        rw [hsub, hqb, mul_add]
        have hterm1 : qProd q (k + 1) * qProd q (n - k) * qBinom q n (k + 1) =
            qProd q n * (1 - q ^ (n - k)) := by
          rw [hq2]
          calc
            qProd q (k + 1) * (qProd q (n - (k + 1)) * (1 - q ^ (n - k))) * qBinom q n (k + 1)
                = (qProd q (k + 1) * qProd q (n - (k + 1)) * qBinom q n (k + 1)) *
                    (1 - q ^ (n - k)) := by ring
            _ = qProd q n * (1 - q ^ (n - k)) := by rw [ih1]
        have hterm2 : qProd q (k + 1) * qProd q (n - k) * (q ^ (n - k) * qBinom q n k) =
            qProd q n * (q ^ (n - k) * (1 - q ^ (k + 1))) := by
          rw [hq1]
          calc
            qProd q k * (1 - q ^ (k + 1)) * qProd q (n - k) * (q ^ (n - k) * qBinom q n k)
                = (qProd q k * qProd q (n - k) * qBinom q n k) *
                    (q ^ (n - k) * (1 - q ^ (k + 1))) := by ring
            _ = qProd q n * (q ^ (n - k) * (1 - q ^ (k + 1))) := by rw [ih2]
        rw [hterm1, hterm2]
        calc
          qProd q n * (1 - q ^ (n - k)) + qProd q n * (q ^ (n - k) * (1 - q ^ (k + 1)))
              = qProd q n * (1 - q ^ (n - k + (k + 1))) := by
                rw [pow_add]
                ring
          _ = qProd q (n + 1) := by
                have hexp : n - k + (k + 1) = n + 1 := by omega
                rw [hexp, qProd_succ]

private lemma choose_two_mul_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    simp only [Nat.add_sub_cancel]
    have hmul : 2 * (n + n.choose 2) = 2 * n + 2 * n.choose 2 := by ring
    rw [hmul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_two_mul_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h := choose_two_mul_two n
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at h
    have hz : (2 * (m + 1).choose 2 : ℤ) = ((m + 1) * m : ℤ) := by exact_mod_cast h
    push_cast at hz ⊢
    linarith

private lemma sum_range_id_eq_choose_two (n : ℕ) :
    ∑ i ∈ Finset.range n, i = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      show Nat.succ 1 = 2 from rfl, add_comm]

private lemma qBinom_theorem {R : Type*} [CommRing R] (q : R) (N : ℕ) (a : R) :
    (∏ k ∈ Finset.range N, (Polynomial.C a - Polynomial.C (q ^ k) * Polynomial.X)) =
      ∑ r ∈ Finset.range (N + 1),
        Polynomial.C ((-1 : R) ^ r * q ^ (r.choose 2) * qBinom q N r * a ^ (N - r)) *
          Polynomial.X ^ r := by
  induction N with
  | zero =>
    simp [qBinom]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    let c : ℕ → R := fun r =>
      (-1 : R) ^ r * q ^ (r.choose 2) * qBinom q N r * a ^ (N - r)
    let d : ℕ → R := fun r =>
      (-1 : R) ^ r * q ^ (r.choose 2) * qBinom q (N + 1) r * a ^ (N + 1 - r)
    change (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r) * Polynomial.X ^ r) *
        (Polynomial.C a - Polynomial.C (q ^ N) * Polynomial.X) =
      ∑ r ∈ Finset.range (N + 2), Polynomial.C (d r) * Polynomial.X ^ r
    have hsplit :
        (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r) * Polynomial.X ^ r) *
          (Polynomial.C a - Polynomial.C (q ^ N) * Polynomial.X) =
        (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r * a) * Polynomial.X ^ r) -
        (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r * q ^ N) * Polynomial.X ^ (r + 1)) := by
      rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
      refine congrArg₂ Sub.sub ?_ ?_
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_assoc, mul_comm (Polynomial.X ^ r), ← mul_assoc, ← map_mul]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc]
        have hswap : Polynomial.C (c r) * Polynomial.X ^ r * Polynomial.C (q ^ N) =
            Polynomial.C (c r * q ^ N) * Polynomial.X ^ r := by
          rw [mul_assoc, mul_comm (Polynomial.X ^ r), ← mul_assoc, ← map_mul]
        rw [hswap, mul_assoc, ← pow_succ]
    rw [hsplit]
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    have h1 : (∑ r ∈ Finset.range (N + 1), if m = r then c r * a else 0) =
        if m < N + 1 then c m * a else 0 := by
      by_cases hm : m < N + 1
      · rw [if_pos hm, Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [Ne.symm hrm]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm))
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro r hr
        have hmr : m ≠ r := by
          intro heq
          subst heq
          exact hm (Finset.mem_range.mp hr)
        simp [hmr]
    have h2 : (∑ r ∈ Finset.range (N + 1), if m = r + 1 then c r * q ^ N else 0) =
        if 1 ≤ m ∧ m - 1 < N + 1 then c (m - 1) * q ^ N else 0 := by
      by_cases hm : 1 ≤ m ∧ m - 1 < N + 1
      · rw [if_pos hm, Finset.sum_eq_single (m - 1)]
        · have hmeq : m = m - 1 + 1 := by omega
          rw [if_pos hmeq]
        · intro r _ hrm
          have hne : m ≠ r + 1 := by omega
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm.2))
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro r hr
        have hne : m ≠ r + 1 := by
          intro heq
          apply hm
          refine ⟨by omega, ?_⟩
          have hrlt := Finset.mem_range.mp hr
          omega
        simp [hne]
    have h3 : (∑ r ∈ Finset.range (N + 2), if m = r then d r else 0) =
        if m < N + 2 then d m else 0 := by
      by_cases hm : m < N + 2
      · rw [if_pos hm, Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [Ne.symm hrm]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm))
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro r hr
        have hmr : m ≠ r := by
          intro heq
          subst heq
          exact hm (Finset.mem_range.mp hr)
        simp [hmr]
    rw [h1, h2, h3]
    cases m with
    | zero =>
      simp [c, d, qBinom_zero_right, pow_succ]
    | succ k =>
      by_cases hkN : k < N
      · have h1m : k + 1 < N + 1 := by omega
        have h2m : 1 ≤ k + 1 ∧ k + 1 - 1 < N + 1 := ⟨by omega, by omega⟩
        have h3m : k + 1 < N + 2 := by omega
        rw [if_pos h1m, if_pos h2m, if_pos h3m]
        simp only [Nat.add_sub_cancel, c, d]
        have hch : (k + 1).choose 2 = k.choose 2 + k := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]
        have hpowX : k.choose 2 + N = (k + 1).choose 2 + (N - k) := by omega
        have hpowA : N - (k + 1) + 1 = N - k := by omega
        have hpowA2 : N + 1 - (k + 1) = N - k := by omega
        rw [hpowA2]
        have hqb : qBinom q (N + 1) (k + 1) =
            qBinom q N (k + 1) + q ^ (N - k) * qBinom q N k := rfl
        rw [hqb]
        calc
          (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N (k + 1) * a ^ (N - (k + 1)) * a -
              (-1 : R) ^ k * q ^ k.choose 2 * qBinom q N k * a ^ (N - k) * q ^ N
              = (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N (k + 1) *
                  a ^ (N - (k + 1) + 1) -
                (-1 : R) ^ k * q ^ (k.choose 2 + N) * qBinom q N k * a ^ (N - k) := by
                rw [pow_succ _ (N - (k + 1)), pow_add]
                ring
          _ = (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N (k + 1) * a ^ (N - k) +
                (-1 : R) ^ (k + 1) * (q ^ (k + 1).choose 2 * q ^ (N - k)) * qBinom q N k *
                  a ^ (N - k) := by
                rw [hpowA, hpowX, pow_add q, pow_succ (-1 : R) k]
                ring
          _ = _ := by ring
      · by_cases hkEq : k = N
        · subst hkEq
          rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
          simp only [Nat.add_sub_cancel, c, d, qBinom_self, Nat.sub_self, pow_zero, mul_one, zero_sub]
          have hch : (k + 1).choose 2 = k.choose 2 + k := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]
          rw [hch, pow_add q, pow_succ (-1 : R) k]
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

private def tri (r M : ℕ) : ℕ :=
  if M ≤ r then (r - M + 1).choose 2 else (M - r).choose 2

private def baseExp (M : ℕ) : ℕ :=
  (M - 1) + (M - 1).choose 2 + M * (M - 1)

private lemma exp_identity {M r : ℕ} (hM : 1 ≤ M) (hr : r ≤ 2 * M) :
    r.choose 2 + (M - 1) * (2 * M - r) = baseExp M + tri r M := by
  have h2 : (2 * (r.choose 2 + (M - 1) * (2 * M - r)) : ℤ) = (2 * (baseExp M + tri r M) : ℤ) := by
    dsimp [baseExp, tri]
    by_cases hMr : M ≤ r
    · rw [if_pos hMr]
      have h1 := choose_two_mul_two_int r
      have h2' := choose_two_mul_two_int (M - 1)
      have h3 := choose_two_mul_two_int (r - M + 1)
      push_cast [hM, hr, hMr] at h1 h2' h3 ⊢
      linarith
    · rw [if_neg hMr]
      have h1 := choose_two_mul_two_int r
      have h2' := choose_two_mul_two_int (M - 1)
      have h3 := choose_two_mul_two_int (M - r)
      push_cast [hM, hr, (show r ≤ M by omega)] at h1 h2' h3 ⊢
      linarith
  have hnat : 2 * (r.choose 2 + (M - 1) * (2 * M - r)) = 2 * (baseExp M + tri r M) := by
    exact_mod_cast h2
  omega

private lemma jacobi_poly_identity {R : Type*} [CommRing R] [IsDomain R] (q : R) (hq : q ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) :
    qProd q M * qProd q (M - 1) =
      ∑ r ∈ Finset.range (2 * M + 1),
        (r : R) * (-1 : R) ^ (r + M) * q ^ (tri r M) * qBinom q (2 * M) r := by
  have hthm := qBinom_theorem q (2 * M) (q ^ (M - 1))
  have hderiv := congrArg (fun P : Polynomial R => Polynomial.eval 1 (Polynomial.derivative P)) hthm
  have h2M : 2 * M = (M - 1) + 1 + M := by omega
  let f : ℕ → Polynomial R := fun k =>
    Polynomial.C (q ^ (M - 1)) - Polynomial.C (q ^ k) * Polynomial.X
  have hL_split : (∏ k ∈ Finset.range (2 * M), f k) =
      (∏ k ∈ Finset.range (M - 1), f k) * (Polynomial.C (q ^ (M - 1)) * (1 - Polynomial.X)) *
        (∏ j ∈ Finset.range M, f (M + j)) := by
    conv_lhs => rw [h2M, Finset.prod_range_add, Finset.prod_range_succ]
    have hmid : f (M - 1) = Polynomial.C (q ^ (M - 1)) * (1 - Polynomial.X) := by
      dsimp [f]
      rw [mul_sub, mul_one]
    have htail : (∏ x ∈ Finset.range M, f (M - 1 + 1 + x)) = ∏ j ∈ Finset.range M, f (M + j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hidx : M - 1 + 1 + j = M + j := by omega
      rw [hidx]
    rw [hmid, htail]
  let G : Polynomial R :=
    (∏ k ∈ Finset.range (M - 1), f k) * (∏ j ∈ Finset.range M, f (M + j)) *
      Polynomial.C (q ^ (M - 1))
  have hL_eq : (∏ k ∈ Finset.range (2 * M), f k) = G * (1 - Polynomial.X) := by
    rw [hL_split]
    dsimp [G]
    ring
  have hL_eval : Polynomial.eval 1 (Polynomial.derivative (∏ k ∈ Finset.range (2 * M), f k)) =
      - G.eval 1 := by
    rw [hL_eq, Polynomial.derivative_mul]
    have h1mx : Polynomial.derivative (1 - Polynomial.X : Polynomial R) = -1 := by
      simp
    rw [h1mx]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg, sub_self, mul_zero, zero_add]
    ring
  have hf1_eval : ∀ k : ℕ, (f k).eval 1 = q ^ (M - 1) - q ^ k := by
    intro k
    dsimp [f]
    simp
  have hL1 : (∏ k ∈ Finset.range (M - 1), f k).eval 1 =
      (-1 : R) ^ (M - 1) * q ^ ((M - 1).choose 2) * qProd q (M - 1) := by
    rw [Polynomial.eval_prod]
    calc
      ∏ k ∈ Finset.range (M - 1), (f k).eval 1
          = ∏ k ∈ Finset.range (M - 1), (q ^ (M - 1) - q ^ k) := by
            refine Finset.prod_congr rfl fun k _ => hf1_eval k
      _ = ∏ k ∈ Finset.range (M - 1),
            ((-1 : R) * q ^ k * (1 - q ^ (M - 1 - k))) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hklt := Finset.mem_range.mp hk
            have hadd : k + (M - 1 - k) = M - 1 := by omega
            calc
              q ^ (M - 1) - q ^ k
                  = q ^ k * q ^ (M - 1 - k) - q ^ k := by
                    rw [← pow_add, hadd]
              _ = (-1 : R) * q ^ k * (1 - q ^ (M - 1 - k)) := by ring
      _ = (∏ _k ∈ Finset.range (M - 1), (-1 : R)) *
            (∏ k ∈ Finset.range (M - 1), q ^ k) *
            (∏ k ∈ Finset.range (M - 1), (1 - q ^ (M - 1 - k))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (-1 : R) ^ (M - 1) * q ^ ((M - 1).choose 2) * qProd q (M - 1) := by
            rw [Finset.prod_const, Finset.card_range]
            rw [Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]
            have hrefl : (∏ k ∈ Finset.range (M - 1), (1 - q ^ (M - 1 - k))) = qProd q (M - 1) := by
              have hcon : (∏ k ∈ Finset.range (M - 1), (1 - q ^ (M - 1 - k))) =
                  ∏ k ∈ Finset.range (M - 1), (1 - q ^ ((M - 1 - 1 - k) + 1)) := by
                refine Finset.prod_congr rfl fun k hk => ?_
                have hklt := Finset.mem_range.mp hk
                have heq : M - 1 - k = M - 1 - 1 - k + 1 := by omega
                rw [heq]
              rw [hcon]
              exact Finset.prod_range_reflect (fun j => (1 : R) - q ^ (j + 1)) (M - 1)
            rw [hrefl]
  have hL2 : (∏ j ∈ Finset.range M, f (M + j)).eval 1 =
      q ^ (M * (M - 1)) * qProd q M := by
    rw [Polynomial.eval_prod]
    calc
      ∏ j ∈ Finset.range M, (f (M + j)).eval 1
          = ∏ j ∈ Finset.range M, (q ^ (M - 1) - q ^ (M + j)) := by
            refine Finset.prod_congr rfl fun j _ => hf1_eval (M + j)
      _ = ∏ j ∈ Finset.range M, (q ^ (M - 1) * (1 - q ^ (j + 1))) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            have hMj : M + j = (M - 1) + (j + 1) := by omega
            rw [hMj, pow_add]
            ring
      _ = (∏ _j ∈ Finset.range M, q ^ (M - 1)) * qProd q M := by
            rw [Finset.prod_mul_distrib]
            rfl
      _ = q ^ (M * (M - 1)) * qProd q M := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm (M - 1) M]
  have hG_eval : - G.eval 1 =
      (-1 : R) ^ M * q ^ (baseExp M) * (qProd q M * qProd q (M - 1)) := by
    dsimp [G]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hL1, hL2]
    have hsign : -((-1 : R) ^ (M - 1)) = (-1 : R) ^ M := by
      have hM1 : M = (M - 1) + 1 := by omega
      conv_rhs => rw [hM1, pow_succ]
      ring
    have hexp : baseExp M = (M - 1).choose 2 + M * (M - 1) + (M - 1) := by
      dsimp [baseExp]
      ring
    rw [hexp, pow_add, pow_add]
    calc
      -((-1 : R) ^ (M - 1) * q ^ (M - 1).choose 2 * qProd q (M - 1) *
          (q ^ (M * (M - 1)) * qProd q M) * q ^ (M - 1))
          = -((-1 : R) ^ (M - 1)) *
              (q ^ (M - 1).choose 2 * q ^ (M * (M - 1)) * q ^ (M - 1)) *
              (qProd q M * qProd q (M - 1)) := by ring
      _ = (-1 : R) ^ M *
              (q ^ (M - 1).choose 2 * q ^ (M * (M - 1)) * q ^ (M - 1)) *
              (qProd q M * qProd q (M - 1)) := by rw [hsign]
  have hR_eval : Polynomial.eval 1 (Polynomial.derivative (∑ r ∈ Finset.range (2 * M + 1),
        Polynomial.C ((-1 : R) ^ r * q ^ (r.choose 2) * qBinom q (2 * M) r *
          (q ^ (M - 1)) ^ (2 * M - r)) * Polynomial.X ^ r)) =
      q ^ (baseExp M) * ∑ r ∈ Finset.range (2 * M + 1),
        (r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r := by
    rw [map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    have hexp := exp_identity hM hrle
    rw [← pow_mul]
    calc
      (-1 : R) ^ r * q ^ r.choose 2 * qBinom q (2 * M) r * q ^ ((M - 1) * (2 * M - r)) * (r : R)
          = (r : R) * (-1 : R) ^ r * q ^ (r.choose 2 + (M - 1) * (2 * M - r)) *
              qBinom q (2 * M) r := by
            rw [pow_add]
            ring
      _ = (r : R) * (-1 : R) ^ r * q ^ (baseExp M + tri r M) * qBinom q (2 * M) r := by rw [hexp]
      _ = q ^ (baseExp M) * ((r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r) := by
            rw [pow_add]
            ring
  change Polynomial.eval 1 (Polynomial.derivative (∏ k ∈ Finset.range (2 * M), f k)) = _ at hderiv
  rw [hL_eval, hG_eval, hR_eval] at hderiv
  have hqne : q ^ (baseExp M) ≠ 0 := pow_ne_zero _ hq
  have hcancel : (-1 : R) ^ M * (qProd q M * qProd q (M - 1)) =
      ∑ r ∈ Finset.range (2 * M + 1),
        (r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r := by
    apply mul_left_cancel₀ hqne
    calc
      q ^ (baseExp M) * ((-1 : R) ^ M * (qProd q M * qProd q (M - 1)))
          = (-1 : R) ^ M * q ^ (baseExp M) * (qProd q M * qProd q (M - 1)) := by ring
      _ = _ := hderiv
  have hmul := congrArg (fun p : R => (-1 : R) ^ M * p) hcancel
  have hsign2 : (-1 : R) ^ M * (-1 : R) ^ M = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    qProd q M * qProd q (M - 1)
        = (-1 : R) ^ M * ((-1 : R) ^ M * (qProd q M * qProd q (M - 1))) := by
          rw [← mul_assoc, hsign2, one_mul]
    _ = (-1 : R) ^ M * ∑ r ∈ Finset.range (2 * M + 1),
          (r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r := hmul
    _ = ∑ r ∈ Finset.range (2 * M + 1),
          (r : R) * (-1 : R) ^ (r + M) * q ^ (tri r M) * qBinom q (2 * M) r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add]
          ring

private def AgreesBelow (D : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ k < D, PowerSeries.coeff k f = PowerSeries.coeff k g

private lemma agreesBelow_refl (D : ℕ) (f : PowerSeries ℤ) : AgreesBelow D f f :=
  fun _ _ => rfl

private lemma agreesBelow_symm {D : ℕ} {f g : PowerSeries ℤ} (h : AgreesBelow D f g) :
    AgreesBelow D g f :=
  fun k hk => (h k hk).symm

private lemma agreesBelow_trans {D : ℕ} {f g h : PowerSeries ℤ}
    (h1 : AgreesBelow D f g) (h2 : AgreesBelow D g h) : AgreesBelow D f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma agreesBelow_sum {ι : Type*} {s : Finset ι} {D : ℕ} {f g : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, AgreesBelow D (f i) (g i)) :
    AgreesBelow D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi k hk

private lemma agreesBelow_mul {D : ℕ} {f1 f2 g1 g2 : PowerSeries ℤ}
    (h1 : AgreesBelow D f1 g1) (h2 : AgreesBelow D f2 g2) :
    AgreesBelow D (f1 * f2) (g1 * g2) := by
  intro k hk
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpadd : p.1 + p.2 = k := mem_antidiagonal.mp hp
  have hp1 : p.1 < D := by omega
  have hp2 : p.2 < D := by omega
  rw [h1 p.1 hp1, h2 p.2 hp2]

private lemma agreesBelow_cancel_left {D : ℕ} {a f g : PowerSeries ℤ}
    (ha : PowerSeries.coeff 0 a = 1) (h : AgreesBelow D (a * f) (a * g)) :
    AgreesBelow D f g := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff := h k hk
    simp only [PowerSeries.coeff_mul] at hcoeff
    have h0mem : (0, k) ∈ antidiagonal k := mem_antidiagonal.mpr (zero_add k)
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem] at hcoeff
    have hrest : ∑ x ∈ (antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 a * PowerSeries.coeff x.2 f =
        ∑ x ∈ (antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 a * PowerSeries.coeff x.2 g := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxne : x ≠ (0, k) := (Finset.mem_erase.mp hx).1
      have hxadd : x.1 + x.2 = k := mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hx2lt : x.2 < k := by
        by_contra hge
        have hx2eq : x.2 = k := by omega
        have hx1eq : x.1 = 0 := by omega
        exact hxne (Prod.ext hx1eq hx2eq)
      rw [ih x.2 hx2lt (by omega)]
    rw [hrest, ha, one_mul, one_mul] at hcoeff
    exact add_right_cancel hcoeff

private lemma agreesBelow_one_sub_X_pow {D m : ℕ} (h : D ≤ m) :
    AgreesBelow D (1 - PowerSeries.X ^ m : PowerSeries ℤ) 1 := by
  intro k hk
  rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]

private lemma agreesBelow_X_pow_mul_zero {D n : ℕ} (h : D ≤ n) (f : PowerSeries ℤ) :
    AgreesBelow D (f * PowerSeries.X ^ n) 0 := by
  intro k hk
  rw [mul_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]

private lemma coeff_zero_qProd (n : ℕ) :
    PowerSeries.coeff 0 (qProd (PowerSeries.X : PowerSeries ℤ) n) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  dsimp [qProd]
  simp only [map_prod, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [zero_pow (Nat.succ_ne_zero i), sub_zero]

private lemma agreesBelow_prod_one {D : ℕ} {t : Finset ℕ} {f : ℕ → PowerSeries ℤ}
    (h : ∀ i ∈ t, AgreesBelow D (f i) 1) :
    AgreesBelow D (∏ i ∈ t, f i) 1 := by
  induction t using Finset.induction_on with
  | empty => simpa using agreesBelow_refl D 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [mul_one] using agreesBelow_mul ha1 hs1

private lemma agreesBelow_qProd_pentagonal {D M : ℕ} (h : D ≤ M) :
    AgreesBelow D (qProd (PowerSeries.X : PowerSeries ℤ) M) (PowerSeries.pentagonalSeries ℤ) := by
  intro k hk
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ k
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s : Finset ℕ := s₀ ∪ Finset.range M
  have h1 : (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)).coeff k =
      (PowerSeries.pentagonalSeries ℤ).coeff k := hs₀ s Finset.subset_union_left
  have hs_split : s = Finset.range M ∪ (s \ Finset.range M) := by
    ext i
    simp only [s, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have htail : AgreesBelow D
      (∏ n ∈ s \ Finset.range M, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)) 1 := by
    refine agreesBelow_prod_one fun i hi => ?_
    have hi_not : i ∉ Finset.range M := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range, not_lt] at hi_not
    exact agreesBelow_one_sub_X_pow (by omega)
  have hprod : AgreesBelow D (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ))
      (qProd (PowerSeries.X : PowerSeries ℤ) M) := by
    change AgreesBelow D (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ))
      (∏ i ∈ Finset.range M, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ))
    rw [hs_split, Finset.prod_union disjoint_sdiff_self_right]
    simpa only [mul_one] using agreesBelow_mul (agreesBelow_refl D _) htail
  exact (hprod k hk).symm.trans h1

private lemma qProd_mul_qBinom_agreesBelow_one {D M r : ℕ}
    (hD : D ≤ M) (hr1 : D ≤ r) (hr2 : D ≤ 2 * M - r) (hr : r ≤ 2 * M) :
    AgreesBelow D (qProd (PowerSeries.X : PowerSeries ℤ) M *
      qBinom (PowerSeries.X : PowerSeries ℤ) (2 * M) r) 1 := by
  let Xps : PowerSeries ℤ := PowerSeries.X
  let a : PowerSeries ℤ := qProd Xps r * qProd Xps (2 * M - r)
  have ha0 : PowerSeries.coeff 0 a = 1 := by
    dsimp [a, Xps]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_qProd, coeff_zero_qProd, mul_one]
  refine agreesBelow_cancel_left ha0 ?_
  have hmul : a * (qProd Xps M * qBinom Xps (2 * M) r) = qProd Xps M * qProd Xps (2 * M) := by
    dsimp [a]
    have hqb := qBinom_mul_qProd Xps hr
    calc
      qProd Xps r * qProd Xps (2 * M - r) * (qProd Xps M * qBinom Xps (2 * M) r)
          = qProd Xps M * (qProd Xps r * qProd Xps (2 * M - r) * qBinom Xps (2 * M) r) := by ring
      _ = qProd Xps M * qProd Xps (2 * M) := by rw [hqb]
  rw [hmul, mul_one]
  have hL : AgreesBelow D (qProd Xps M * qProd Xps (2 * M))
      (PowerSeries.pentagonalSeries ℤ * PowerSeries.pentagonalSeries ℤ) :=
    agreesBelow_mul (agreesBelow_qProd_pentagonal hD) (agreesBelow_qProd_pentagonal (by omega))
  have hR : AgreesBelow D a (PowerSeries.pentagonalSeries ℤ * PowerSeries.pentagonalSeries ℤ) :=
    agreesBelow_mul (agreesBelow_qProd_pentagonal hr1) (agreesBelow_qProd_pentagonal hr2)
  exact agreesBelow_trans hL (agreesBelow_symm hR)

private lemma mul_succ_injective : Function.Injective (fun r : ℕ => r * (r + 1)) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

private lemma pentagonalSeries_cube_coeff_int (degree : ℕ) :
    PowerSeries.coeff degree (PowerSeries.pentagonalSeries ℤ ^ 3) =
      if h : ∃ root : ℕ, 2 * degree = root * (root + 1) then
        ((2 * Classical.choose h + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ Classical.choose h
      else 0 := by
  let D : ℕ := degree + 1
  let M : ℕ := 2 * D
  let Xps : PowerSeries ℤ := PowerSeries.X
  have hM : 1 ≤ M := by omega
  have hDM1 : D ≤ M - 1 := by omega
  have hpoly := congrArg (fun p : PowerSeries ℤ => qProd Xps M * p)
    (jacobi_poly_identity Xps PowerSeries.X_ne_zero hM)
  have hLHS : AgreesBelow D (qProd Xps M * (qProd Xps M * qProd Xps (M - 1)))
      (PowerSeries.pentagonalSeries ℤ ^ 3) := by
    rw [pow_three]
    exact agreesBelow_mul (agreesBelow_qProd_pentagonal (by omega))
      (agreesBelow_mul (agreesBelow_qProd_pentagonal (by omega)) (agreesBelow_qProd_pentagonal hDM1))
  have hRHS_eq : qProd Xps M * (∑ r ∈ Finset.range (2 * M + 1),
        (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M) *
          qBinom Xps (2 * M) r) =
      ∑ r ∈ Finset.range (2 * M + 1),
        ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
          (qProd Xps M * qBinom Xps (2 * M) r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hRHS : AgreesBelow D
      (∑ r ∈ Finset.range (2 * M + 1),
        ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
          (qProd Xps M * qBinom Xps (2 * M) r))
      (∑ r ∈ Finset.range (2 * M + 1),
        (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) := by
    refine agreesBelow_sum fun r hr => ?_
    have hrle : r ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases htri : D ≤ tri r M
    · have ha : AgreesBelow D
          (((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
            (qProd Xps M * qBinom Xps (2 * M) r)) 0 := by
        have hrew : ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
              (qProd Xps M * qBinom Xps (2 * M) r) =
            ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) *
              (qProd Xps M * qBinom Xps (2 * M) r)) * Xps ^ (tri r M) := by ring
        rw [hrew]
        exact agreesBelow_X_pow_mul_zero htri _
      have hb : AgreesBelow D
          ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) 0 :=
        agreesBelow_X_pow_mul_zero htri _
      exact agreesBelow_trans ha (agreesBelow_symm hb)
    · have htrilt : tri r M < D := Nat.lt_of_not_ge htri
      have hr1 : D ≤ r := by
        by_contra hlt
        have hrD : r < D := Nat.lt_of_not_ge hlt
        have hrm : ¬ M ≤ r := by omega
        have htri_eq : tri r M = (M - r).choose 2 := by rw [tri, if_neg hrm]
        have hch := choose_two_mul_two (M - r)
        have h1 : D + 1 ≤ M - r := by omega
        have h2 : D ≤ M - r - 1 := by omega
        have h3 : 1 ≤ D := by omega
        have hge : 2 * D ≤ (M - r) * (M - r - 1) := by nlinarith
        linarith [htri_eq, hch, hge, htrilt]
      have hr2 : D ≤ 2 * M - r := by
        by_contra hlt
        have h2mrD : 2 * M - r < D := Nat.lt_of_not_ge hlt
        have hrm : M ≤ r := by omega
        have htri_eq : tri r M = (r - M + 1).choose 2 := by rw [tri, if_pos hrm]
        have hch := choose_two_mul_two (r - M + 1)
        simp only [Nat.add_sub_cancel] at hch
        have h1 : D + 1 ≤ r - M := by omega
        have h2 : 1 ≤ D := by omega
        have hge : 2 * D ≤ (r - M + 1) * (r - M) := by nlinarith
        linarith [htri_eq, hch, hge, htrilt]
      simpa only [mul_one] using agreesBelow_mul (agreesBelow_refl D _)
        (qProd_mul_qBinom_agreesBelow_one (by omega) hr1 hr2 hrle)
  have hall : AgreesBelow D (PowerSeries.pentagonalSeries ℤ ^ 3)
      (∑ r ∈ Finset.range (2 * M + 1),
        (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) := by
    have hL' : AgreesBelow D (PowerSeries.pentagonalSeries ℤ ^ 3)
        (qProd Xps M * (qProd Xps M * qProd Xps (M - 1))) :=
      agreesBelow_symm hLHS
    rw [hpoly, hRHS_eq] at hL'
    exact agreesBelow_trans hL' hRHS
  have hdeg := hall degree (Nat.lt_succ_self degree)
  rw [hdeg]
  let term : ℕ → PowerSeries ℤ := fun r =>
    (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)
  change PowerSeries.coeff degree (∑ r ∈ Finset.range (2 * M + 1), term r) = _
  rw [Finset.sum_range_succ, map_add]
  have hlast : PowerSeries.coeff degree (term (2 * M)) = 0 := by
    dsimp [term]
    have htri2M : D ≤ tri (2 * M) M := by
      have htri_eq : tri (2 * M) M = (M + 1).choose 2 := by
        rw [tri, if_pos (by omega)]
        have hsub : 2 * M - M + 1 = M + 1 := by omega
        rw [hsub]
      have hch := choose_two_mul_two (M + 1)
      simp only [Nat.add_sub_cancel] at hch
      have hge : 2 * D ≤ (M + 1) * M := by dsimp [M, D]; nlinarith
      linarith [htri_eq, hch, hge]
    exact agreesBelow_X_pow_mul_zero htri2M ((2 * M : ℕ) * (-1 : PowerSeries ℤ) ^ (2 * M + M))
      degree (Nat.lt_succ_self degree)
  rw [hlast, add_zero]
  have h2M_add : 2 * M = M + M := by omega
  rw [h2M_add, Finset.sum_range_add]
  have hrefl : (∑ j ∈ Finset.range M, term j) = ∑ j ∈ Finset.range M, term (M - 1 - j) :=
    (Finset.sum_range_reflect term M).symm
  rw [hrefl, ← Finset.sum_add_distrib]
  have hpair : (∑ j ∈ Finset.range M, (term (M - 1 - j) + term (M + j))) =
      ∑ j ∈ Finset.range M,
        PowerSeries.C (((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j) *
          Xps ^ ((j + 1).choose 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : j < M := Finset.mem_range.mp hj
    have htri1 : tri (M - 1 - j) M = (j + 1).choose 2 := by
      rw [tri, if_neg (by omega)]
      have heq : M - (M - 1 - j) = j + 1 := by omega
      rw [heq]
    have htri2 : tri (M + j) M = (j + 1).choose 2 := by
      rw [tri, if_pos (by omega)]
      have heq : M + j - M + 1 = j + 1 := by omega
      rw [heq]
    dsimp [term]
    rw [htri1, htri2]
    have hs1 : (-1 : PowerSeries ℤ) ^ (M + j + M) = (-1 : PowerSeries ℤ) ^ j := by
      have hexp : M + j + M = 2 * M + j := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    have hs2 : (-1 : PowerSeries ℤ) ^ (M - 1 - j + M) = - (-1 : PowerSeries ℤ) ^ j := by
      have hmul : (-1 : PowerSeries ℤ) ^ (M - 1 - j + M) * (-1 : PowerSeries ℤ) ^ j = -1 := by
        rw [← pow_add]
        have hexp : M - 1 - j + M + j = 2 * (M - 1) + 1 := by omega
        rw [hexp, pow_succ, pow_mul]
        norm_num
      have hsq : (-1 : PowerSeries ℤ) ^ j * (-1 : PowerSeries ℤ) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (-1 : PowerSeries ℤ) ^ (M - 1 - j + M)
            = (-1 : PowerSeries ℤ) ^ (M - 1 - j + M) *
                ((-1 : PowerSeries ℤ) ^ j * (-1 : PowerSeries ℤ) ^ j) := by rw [hsq, mul_one]
        _ = ((-1 : PowerSeries ℤ) ^ (M - 1 - j + M) * (-1 : PowerSeries ℤ) ^ j) *
              (-1 : PowerSeries ℤ) ^ j := by ring
        _ = - (-1 : PowerSeries ℤ) ^ j := by rw [hmul]; ring
    rw [hs1, hs2]
    have hcoeff_sum : ((M - 1 - j : ℕ) : PowerSeries ℤ) * (- (-1 : PowerSeries ℤ) ^ j) +
          ((M + j : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ j =
        PowerSeries.C (((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j) := by
      have hnat : (M - 1 - j) + (2 * j + 1) = M + j := by omega
      have hps : ((M - 1 - j : ℕ) : PowerSeries ℤ) + ((2 * j + 1 : ℕ) : PowerSeries ℤ) =
          ((M + j : ℕ) : PowerSeries ℤ) := by rw [← Nat.cast_add, hnat]
      rw [map_mul, map_pow, map_neg, map_one, map_natCast, ← hps]
      ring
    calc
      ((M - 1 - j : ℕ) : PowerSeries ℤ) * (- (-1 : PowerSeries ℤ) ^ j) *
            Xps ^ (j + 1).choose 2 +
          ((M + j : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ j *
            Xps ^ (j + 1).choose 2
          = (((M - 1 - j : ℕ) : PowerSeries ℤ) * (- (-1 : PowerSeries ℤ) ^ j) +
              ((M + j : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ j) *
              Xps ^ (j + 1).choose 2 := by ring
      _ = _ := by rw [hcoeff_sum]; push_cast; rfl
  rw [hpair, map_sum]
  have hterm_coeff : ∀ j : ℕ,
      PowerSeries.coeff degree (PowerSeries.C (((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j) *
        Xps ^ (j + 1).choose 2) =
      if 2 * degree = j * (j + 1) then ((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j else 0 := by
    intro j
    rw [PowerSeries.coeff_C_mul_X_pow]
    have hiff : (j + 1).choose 2 = degree ↔ 2 * degree = j * (j + 1) := by
      have hch : 2 * (j + 1).choose 2 = (j + 1) * j := by
        simpa only [Nat.add_sub_cancel] using choose_two_mul_two (j + 1)
      have hcomm : (j + 1) * j = j * (j + 1) := mul_comm _ _
      omega
    by_cases hcond : 2 * degree = j * (j + 1)
    · rw [if_pos (hiff.mpr hcond).symm, if_pos hcond]
    · have hne : (j + 1).choose 2 ≠ degree := fun heq => hcond (hiff.mp heq)
      rw [if_neg hne.symm, if_neg hcond]
  simp_rw [hterm_coeff]
  by_cases h : ∃ root : ℕ, 2 * degree = root * (root + 1)
  · rw [dif_pos h]
    let root := Classical.choose h
    have hroot : 2 * degree = root * (root + 1) := Classical.choose_spec h
    have hrootM : root < M := by
      by_contra hge
      have h1 : root * (root + 1) ≥ M * (M + 1) := by nlinarith
      have h2 : M * (M + 1) > 2 * degree := by
        dsimp [M, D]
        nlinarith
      omega
    rw [Finset.sum_eq_single root]
    · rw [if_pos hroot]
    · intro j _ hjne
      have hne : 2 * degree ≠ j * (j + 1) := by
        intro heq
        exact hjne (mul_succ_injective (heq.symm.trans hroot))
      rw [if_neg hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr hrootM))
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun j _ => by
      have hne : 2 * degree ≠ j * (j + 1) := fun heq => h ⟨j, heq⟩
      rw [if_neg hne]

private lemma map_pentagonalSeries :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries (ZMod 2) := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero _ hn, map_zero]

theorem OMA.solution :
    OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1.H1 := by
  intro degree
  have hpow : PowerSeries.pentagonalSeries (ZMod 2) ^ 3 =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ ^ 3) := by
    rw [map_pow, map_pentagonalSeries]
  rw [hpow, PowerSeries.coeff_map, pentagonalSeries_cube_coeff_int degree]
  by_cases h : ∃ root : ℕ, 2 * degree = root * (root + 1)
  · rw [dif_pos h, if_pos h]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hn1 : (-1 : ZMod 2) = 1 := by decide
    simp [h2, hn1]
  · rw [dif_neg h, if_neg h, map_zero]
