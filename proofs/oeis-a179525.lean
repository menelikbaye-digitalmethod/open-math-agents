import OMAStatements.S_oeis_a179525
import Mathlib.Tactic

namespace A179525Proof

open PowerSeries
open OMA.S_oeis_a179525

private noncomputable def q : PowerSeries ℤ := 1 + X

private lemma q_mul_u : q * u = 1 := by
  ext n
  have hqu : q * u = u + X * u := by
    simp only [q, add_mul, one_mul]
  rw [hqu]
  cases n with
  | zero =>
    simp [u]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      u, coeff_mk, pow_succ]
    ring

private lemma u_mul_q : u * q = 1 := by
  rw [mul_comm]
  exact q_mul_u

private lemma q_pow_mul_u_pow (k : ℕ) : q ^ k * u ^ k = 1 := by
  rw [← mul_pow, q_mul_u, one_pow]

private lemma u_pow_mul_q_pow (k : ℕ) : u ^ k * q ^ k = 1 := by
  rw [mul_comm]
  exact q_pow_mul_u_pow k

private lemma X_dvd_q_pow_sub_one (k : ℕ) : X ∣ q ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨q * g + 1, ?_⟩
    have h1 : q ^ (k + 1) - 1 = q * (q ^ k - 1) + X := by
      simp only [pow_succ', q]
      ring
    rw [h1, hg]
    ring

private lemma X_dvd_one_sub_q_pow (k : ℕ) : X ∣ 1 - q ^ k := by
  obtain ⟨g, hg⟩ := X_dvd_q_pow_sub_one k
  exact ⟨-g, by linear_combination -hg⟩

private lemma X_dvd_one_sub_u_pow (k : ℕ) : X ∣ 1 - u ^ k := by
  obtain ⟨g, hg⟩ := X_dvd_q_pow_sub_one k
  refine ⟨u ^ k * g, ?_⟩
  have h1 : 1 - u ^ k = u ^ k * (q ^ k - 1) := by
    rw [mul_sub, u_pow_mul_q_pow, mul_one]
  rw [h1, hg]
  ring

private lemma X_pow_dvd_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℤ) (hf : ∀ i ∈ s, X ∣ f i) :
    X ^ s.card ∣ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    exact mul_dvd_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_eq_zero_of_X_pow_dvd {m k : ℕ} {f : PowerSeries ℤ}
    (hmk : m < k) (hdvd : X ^ k ∣ f) : f.coeff m = 0 := by
  induction k generalizing m f with
  | zero => omega
  | succ k ih =>
    obtain ⟨g, rfl⟩ := hdvd
    have hmul : X ^ (k + 1) * g = X * (X ^ k * g) := by rw [pow_succ', mul_assoc]
    rw [hmul]
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [coeff_succ_X_mul]
      exact ih (by omega) ⟨g, rfl⟩

private lemma coeff_eq_of_X_pow_dvd_sub {m : ℕ} {f g : PowerSeries ℤ}
    (hdvd : X ^ (m + 1) ∣ f - g) : f.coeff m = g.coeff m := by
  have h0 : (f - g).coeff m = 0 := coeff_eq_zero_of_X_pow_dvd (Nat.lt_succ_self m) hdvd
  rw [map_sub] at h0
  linarith

private lemma X_pow_dvd_T0 (n : ℕ) : X ^ n ∣ T0 n := by
  have h := X_pow_dvd_prod (Finset.Icc 1 n) (fun k => q ^ k - 1) fun k _ => X_dvd_q_pow_sub_one k
  simpa [T0, q] using h

-- Part 2: T2 = T0 by pairing consecutive terms

private lemma T0_eq_neg_one_pow_mul (n : ℕ) :
    T0 n = (-1 : PowerSeries ℤ) ^ n * ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k) := by
  have h1 : ∀ k : ℕ, q ^ k - 1 = (-1 : PowerSeries ℤ) * (1 - q ^ k) := fun k => by ring
  unfold T0
  calc ∏ k ∈ Finset.Icc 1 n, ((1 + X : PowerSeries ℤ) ^ k - 1)
      = ∏ k ∈ Finset.Icc 1 n, ((-1 : PowerSeries ℤ) * (1 - q ^ k)) := by
          apply Finset.prod_congr rfl
          intro k _
          exact h1 k
    _ = (∏ _k ∈ Finset.Icc 1 n, (-1 : PowerSeries ℤ)) *
          ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k) := Finset.prod_mul_distrib
    _ = (-1 : PowerSeries ℤ) ^ n * ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k) := by
          simp

private lemma T0_pair_eq_T2 (n : ℕ) : T0 (2 * n) + T0 (2 * n + 1) = T2 n := by
  rw [T0_eq_neg_one_pow_mul (2 * n), T0_eq_neg_one_pow_mul (2 * n + 1)]
  have heven : (-1 : PowerSeries ℤ) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  have hodd : (-1 : PowerSeries ℤ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, heven]
    ring
  rw [heven, hodd, one_mul, neg_one_mul]
  have hIcc : Finset.Icc 1 (2 * n + 1) = insert (2 * n + 1) (Finset.Icc 1 (2 * n)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : 2 * n + 1 ∉ Finset.Icc 1 (2 * n) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnotmem]
  unfold T2
  change (∏ k ∈ Finset.Icc 1 (2 * n), (1 - q ^ k)) +
      -((1 - q ^ (2 * n + 1)) * ∏ k ∈ Finset.Icc 1 (2 * n), (1 - q ^ k)) =
      q ^ (2 * n + 1) * ∏ k ∈ Finset.Icc 1 (2 * n), (1 - q ^ k)
  ring

private lemma sum_T2_eq_sum_T0 (N : ℕ) :
    ∑ n ∈ Finset.range N, T2 n = ∑ n ∈ Finset.range (2 * N), T0 n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, T0_pair_eq_T2]

private lemma coeff_sum_T2 (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), T2 n).coeff m = a m := by
  rw [sum_T2_eq_sum_T0, a]
  apply coeff_eq_of_X_pow_dvd_sub
  have hsplit : Finset.range (2 * (m + 1)) =
      Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * (m + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (2 * (m + 1))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro n hn
  have hmn : m + 1 ≤ n := (Finset.mem_Ico.mp hn).1
  exact (pow_dvd_pow X hmn).trans (X_pow_dvd_T0 n)

-- Part 1A: Exact finite Laurent identity linking T0 and D

private noncomputable def O (n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (q ^ (2 * k - 1) - 1)

private noncomputable def E (n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (q ^ (2 * k) - 1)

private noncomputable def D (n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - u ^ (2 * k - 1))

private noncomputable def Q (M : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range M, u ^ ((M - j) ^ 2) * E j

private lemma O_succ (n : ℕ) : O (n + 1) = (q ^ (2 * n + 1) - 1) * O n := by
  unfold O
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.prod_insert hnm]
  have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [h2]

private lemma E_succ (n : ℕ) : E (n + 1) = (q ^ (2 * n + 2) - 1) * E n := by
  unfold E
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.prod_insert hnm]
  have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h2]

private lemma D_succ (n : ℕ) : D (n + 1) = (1 - u ^ (2 * n + 1)) * D n := by
  unfold D
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.prod_insert hnm]
  have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [h2]

private lemma D_eq_u_sq_mul_O (n : ℕ) : D n = u ^ (n ^ 2) * O n := by
  induction n with
  | zero => simp [D, O]
  | succ n ih =>
    rw [D_succ, O_succ, ih]
    have hfac : 1 - u ^ (2 * n + 1) = u ^ (2 * n + 1) * (q ^ (2 * n + 1) - 1) := by
      rw [mul_sub, u_pow_mul_q_pow, mul_one]
    have hsq : (n + 1) ^ 2 = 2 * n + 1 + n ^ 2 := by ring
    rw [hfac, hsq, pow_add]
    ring

private lemma T0_odd_eq_O_mul_E (M : ℕ) : T0 (2 * M + 1) = O (M + 1) * E M := by
  induction M with
  | zero =>
    simp [T0, O, E, q]
  | succ M ih =>
    have h1 : T0 (2 * (M + 1) + 1) =
        (q ^ (2 * M + 3) - 1) * ((q ^ (2 * M + 2) - 1) * T0 (2 * M + 1)) := by
      unfold T0
      have hI1 : Finset.Icc 1 (2 * (M + 1) + 1) =
          insert (2 * M + 3) (Finset.Icc 1 (2 * M + 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm1 : 2 * M + 3 ∉ Finset.Icc 1 (2 * M + 2) := by simp
      have hI2 : Finset.Icc 1 (2 * M + 2) =
          insert (2 * M + 2) (Finset.Icc 1 (2 * M + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm2 : 2 * M + 2 ∉ Finset.Icc 1 (2 * M + 1) := by simp
      rw [hI1, Finset.prod_insert hnm1, hI2, Finset.prod_insert hnm2]
      rfl
    rw [h1, ih, O_succ (M + 1), E_succ M]
    have h3 : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
    rw [h3]
    ring

private lemma T0_odd_add_even (M : ℕ) :
    T0 (2 * M + 1) + T0 (2 * M + 2) = q ^ (2 * M + 2) * O (M + 1) * E M := by
  have hstep : T0 (2 * M + 2) = (q ^ (2 * M + 2) - 1) * T0 (2 * M + 1) := by
    unfold T0
    have hI : Finset.Icc 1 (2 * M + 2) =
        insert (2 * M + 2) (Finset.Icc 1 (2 * M + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : 2 * M + 2 ∉ Finset.Icc 1 (2 * M + 1) := by simp
    rw [hI, Finset.prod_insert hnm]
    rfl
  rw [hstep, T0_odd_eq_O_mul_E]
  ring

private lemma q_pow_mul_u_pow_eq (a b c : ℕ) (h : a + b = c) :
    q ^ a * u ^ c = u ^ b := by
  rw [← h, pow_add, ← mul_assoc, q_pow_mul_u_pow, one_mul]

private lemma Q_recurrence (M : ℕ) :
    (q ^ (2 * M + 3) - 1) * Q (M + 1) = Q M + q ^ (2 * M + 2) * E M - u ^ ((M + 1) ^ 2) := by
  rw [sub_mul, one_mul]
  have hQ1 : q ^ (2 * M + 3) * Q (M + 1) =
      q ^ (2 * M + 2) * E M +
      ∑ j ∈ Finset.range M, u ^ ((M - j) ^ 2) * E j +
      ∑ j ∈ Finset.range M, u ^ ((M - j) ^ 2) * E (j + 1) := by
    unfold Q
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlast : q ^ (2 * M + 3) * (u ^ ((M + 1 - M) ^ 2) * E M) = q ^ (2 * M + 2) * E M := by
      have h1 : (M + 1 - M) ^ 2 = 1 := by simp
      calc q ^ (2 * M + 3) * (u ^ ((M + 1 - M) ^ 2) * E M)
          = q ^ (2 * M + 2) * (q * u) * E M := by
              rw [h1, pow_one, pow_succ]
              ring
        _ = q ^ (2 * M + 2) * E M := by rw [q_mul_u, mul_one]
    rw [hlast]
    have hsum : ∑ j ∈ Finset.range M, q ^ (2 * M + 3) * (u ^ ((M + 1 - j) ^ 2) * E j) =
        ∑ j ∈ Finset.range M, (u ^ ((M - j) ^ 2) * E j + u ^ ((M - j) ^ 2) * E (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      have hexp : 2 * M + 3 = (2 * j + 2) + (2 * (M - j) + 1) := by omega
      have hsq : (2 * (M - j) + 1) + (M - j) ^ 2 = (M + 1 - j) ^ 2 := by
        have hm1 : M + 1 - j = (M - j) + 1 := by omega
        rw [hm1]
        ring
      have hqu : q ^ (2 * M + 3) * u ^ ((M + 1 - j) ^ 2) =
          q ^ (2 * j + 2) * u ^ ((M - j) ^ 2) := by
        rw [hexp, pow_add, mul_assoc, q_pow_mul_u_pow_eq _ _ _ hsq]
      rw [← mul_assoc, hqu, E_succ j]
      ring
    rw [hsum, Finset.sum_add_distrib]
    ring
  have hQ2 : Q (M + 1) =
      u ^ ((M + 1) ^ 2) + ∑ j ∈ Finset.range M, u ^ ((M - j) ^ 2) * E (j + 1) := by
    unfold Q
    rw [Finset.sum_range_succ']
    have hE0 : E 0 = 1 := by simp [E]
    simp only [Nat.sub_zero, hE0, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hsub : M + 1 - (j + 1) = M - j := by omega
    rw [hsub]
  rw [hQ1, hQ2]
  unfold Q
  ring

private lemma finite_T0_sub_D (M : ℕ) :
    (∑ n ∈ Finset.range (2 * M + 1), T0 n) - (∑ n ∈ Finset.range (M + 1), D n) =
      O (M + 1) * Q M := by
  induction M with
  | zero =>
    simp [T0, D, Q]
  | succ M ih =>
    have h2 : 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 := by omega
    have hL : ∑ n ∈ Finset.range (2 * (M + 1) + 1), T0 n =
        (∑ n ∈ Finset.range (2 * M + 1), T0 n) + T0 (2 * M + 1) + T0 (2 * M + 2) := by
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hR : ∑ n ∈ Finset.range (M + 1 + 1), D n =
        (∑ n ∈ Finset.range (M + 1), D n) + D (M + 1) :=
      Finset.sum_range_succ D (M + 1)
    rw [hL, hR]
    have hlhs :
        ((∑ n ∈ Finset.range (2 * M + 1), T0 n) + T0 (2 * M + 1) + T0 (2 * M + 2)) -
          ((∑ n ∈ Finset.range (M + 1), D n) + D (M + 1)) =
        ((∑ n ∈ Finset.range (2 * M + 1), T0 n) - (∑ n ∈ Finset.range (M + 1), D n)) +
          (T0 (2 * M + 1) + T0 (2 * M + 2)) - D (M + 1) := by
      ring
    rw [hlhs, ih, T0_odd_add_even M, D_eq_u_sq_mul_O (M + 1), O_succ (M + 1)]
    have h3 : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
    rw [h3]
    have hrec := Q_recurrence M
    calc O (M + 1) * Q M + q ^ (2 * M + 2) * O (M + 1) * E M - u ^ ((M + 1) ^ 2) * O (M + 1)
        = O (M + 1) * (Q M + q ^ (2 * M + 2) * E M - u ^ ((M + 1) ^ 2)) := by ring
      _ = O (M + 1) * ((q ^ (2 * M + 3) - 1) * Q (M + 1)) := by rw [← hrec]
      _ = (q ^ (2 * M + 3) - 1) * O (M + 1) * Q (M + 1) := by ring

private lemma X_pow_dvd_O (n : ℕ) : X ^ n ∣ O n := by
  have h := X_pow_dvd_prod (Finset.Icc 1 n) (fun k => q ^ (2 * k - 1) - 1)
    fun k _ => X_dvd_q_pow_sub_one (2 * k - 1)
  simpa [O] using h

private lemma X_pow_dvd_D (n : ℕ) : X ^ n ∣ D n := by
  have h := X_pow_dvd_prod (Finset.Icc 1 n) (fun k => 1 - u ^ (2 * k - 1))
    fun k _ => X_dvd_one_sub_u_pow (2 * k - 1)
  simpa [D] using h

private lemma coeff_sum_T0_eq_sum_D (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), T0 n).coeff m = (∑ n ∈ Finset.range (m + 1), D n).coeff m := by
  have h1 : (∑ n ∈ Finset.range (2 * m + 1), T0 n).coeff m =
      (∑ n ∈ Finset.range (m + 1), D n).coeff m := by
    apply coeff_eq_of_X_pow_dvd_sub
    rw [finite_T0_sub_D m]
    exact dvd_mul_of_dvd_left (X_pow_dvd_O (m + 1)) (Q m)
  rw [← h1]
  apply coeff_eq_of_X_pow_dvd_sub
  have hsplit : Finset.range (2 * m + 1) =
      Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (2 * m + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_left]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro n hn
  exact (pow_dvd_pow X (Finset.mem_Ico.mp hn).1).trans (X_pow_dvd_T0 n)

-- Part 1B: Finite telescoping identity linking T1 and D

private noncomputable def U (n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - u ^ (2 * k))

private lemma U_succ (n : ℕ) : U (n + 1) = (1 - u ^ (2 * n + 2)) * U n := by
  unfold U
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.prod_insert hnm]
  have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h2]

private lemma X_pow_dvd_U (n : ℕ) : X ^ n ∣ U n := by
  have h := X_pow_dvd_prod (Finset.Icc 1 n) (fun k => 1 - u ^ (2 * k))
    fun k _ => X_dvd_one_sub_u_pow (2 * k)
  simpa [U] using h

private noncomputable def F (N : ℕ) (z : PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ n ∈ Finset.range (N + 1), z ^ n * U n

private lemma F_telescoping (N : ℕ) (z : PowerSeries ℤ) :
    u ^ 2 * z * F N (u ^ 2 * z) =
      1 + (z - 1) * F (N + 1) z - z ^ (N + 2) * U (N + 1) := by
  have h1 : (1 - z) * F (N + 1) z =
      1 - u ^ 2 * z * F N (u ^ 2 * z) - z ^ (N + 2) * U (N + 1) := by
    unfold F
    rw [sub_mul, one_mul]
    have hA : ∑ n ∈ Finset.range (N + 1 + 1), z ^ n * U n =
        1 + ∑ n ∈ Finset.range (N + 1), z ^ (n + 1) * U (n + 1) := by
      rw [Finset.sum_range_succ']
      simp [U, add_comm]
    have hB : z * ∑ n ∈ Finset.range (N + 1 + 1), z ^ n * U n =
        (∑ n ∈ Finset.range (N + 1), z ^ (n + 1) * U n) + z ^ (N + 2) * U (N + 1) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro n _
        rw [← mul_assoc, ← pow_succ']
      · rw [← mul_assoc, ← pow_succ']
    rw [hB, hA]
    have hdiff : (∑ n ∈ Finset.range (N + 1), z ^ (n + 1) * U (n + 1)) -
        (∑ n ∈ Finset.range (N + 1), z ^ (n + 1) * U n) =
        -(u ^ 2 * z * ∑ n ∈ Finset.range (N + 1), (u ^ 2 * z) ^ n * U n) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [U_succ n, mul_pow, ← pow_mul]
      have h2n : 2 * n + 2 = 2 + 2 * n := by omega
      rw [h2n, pow_add, pow_succ']
      ring
    linear_combination hdiff
  linear_combination h1

private noncomputable def zSeq (k : ℕ) : PowerSeries ℤ := q ^ (2 * k) * u

private lemma zSeq_zero : zSeq 0 = u := by
  simp [zSeq]

private lemma u_sq_mul_zSeq_succ (k : ℕ) : u ^ 2 * zSeq (k + 1) = zSeq k := by
  unfold zSeq
  have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
  rw [h2, pow_add, ← mul_assoc, ← mul_assoc, u_pow_mul_q_pow 2, one_mul]

private lemma zSeq_succ_sub_one (k : ℕ) :
    zSeq (k + 1) - 1 = (1 - u ^ (2 * k + 1)) * zSeq (k + 1) := by
  have hprod : u ^ (2 * k + 1) * zSeq (k + 1) = 1 := by
    unfold zSeq
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, pow_add, pow_one]
    calc u ^ (2 * k + 1) * (q ^ (2 * k + 1) * q * u)
        = (u ^ (2 * k + 1) * q ^ (2 * k + 1)) * (q * u) := by ring
      _ = 1 * 1 := by rw [u_pow_mul_q_pow, q_mul_u]
      _ = 1 := one_mul 1
  rw [sub_mul, one_mul, hprod]

private noncomputable def W (m k : ℕ) : PowerSeries ℤ :=
  zSeq k * F (m + k) (zSeq k)

private lemma W_zero (m : ℕ) : W m 0 = ∑ n ∈ Finset.range (m + 1), T1 n := by
  unfold W F
  rw [zSeq_zero, Nat.add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold T1 U
  rw [← mul_assoc, ← pow_succ']

private lemma W_step_dvd (m k : ℕ) :
    X ^ (m + 1) ∣ W m k - (1 + (1 - u ^ (2 * k + 1)) * W m (k + 1)) := by
  have htel := F_telescoping (m + k) (zSeq (k + 1))
  rw [u_sq_mul_zSeq_succ k] at htel
  have hW : W m k = 1 + (1 - u ^ (2 * k + 1)) * W m (k + 1) -
      zSeq (k + 1) ^ (m + k + 2) * U (m + k + 1) := by
    unfold W
    rw [htel, zSeq_succ_sub_one k]
    have hmk : m + (k + 1) = m + k + 1 := by omega
    rw [hmk]
    ring
  rw [hW]
  have hsub : 1 + (1 - u ^ (2 * k + 1)) * W m (k + 1) -
      zSeq (k + 1) ^ (m + k + 2) * U (m + k + 1) -
      (1 + (1 - u ^ (2 * k + 1)) * W m (k + 1)) =
      -(zSeq (k + 1) ^ (m + k + 2) * U (m + k + 1)) := by ring
  rw [hsub]
  apply dvd_neg.mpr
  apply dvd_mul_of_dvd_right
  have hle : m + 1 ≤ m + k + 1 := by omega
  exact (pow_dvd_pow X hle).trans (X_pow_dvd_U (m + k + 1))

private lemma W_unfold_dvd (m K : ℕ) :
    X ^ (m + 1) ∣ W m 0 - ((∑ n ∈ Finset.range K, D n) + D K * W m K) := by
  induction K with
  | zero =>
    simp [D]
  | succ K ih =>
    have hstep := W_step_dvd m K
    have hmul : X ^ (m + 1) ∣
        D K * (W m K - (1 + (1 - u ^ (2 * K + 1)) * W m (K + 1))) :=
      dvd_mul_of_dvd_right hstep (D K)
    have hsum := dvd_add ih hmul
    have halg : W m 0 - ((∑ n ∈ Finset.range K, D n) + D K * W m K) +
        D K * (W m K - (1 + (1 - u ^ (2 * K + 1)) * W m (K + 1))) =
        W m 0 - ((∑ n ∈ Finset.range (K + 1), D n) + D (K + 1) * W m (K + 1)) := by
      rw [Finset.sum_range_succ, D_succ K]
      ring
    rwa [halg] at hsum

private lemma coeff_sum_T1 (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), T1 n).coeff m = a m := by
  rw [a, coeff_sum_T0_eq_sum_D m]
  apply coeff_eq_of_X_pow_dvd_sub
  rw [← W_zero m]
  have hunf := W_unfold_dvd m (m + 1)
  have htail : X ^ (m + 1) ∣ D (m + 1) * W m (m + 1) :=
    dvd_mul_of_dvd_left (X_pow_dvd_D (m + 1)) (W m (m + 1))
  have hadd := dvd_add hunf htail
  have halg : W m 0 - ((∑ n ∈ Finset.range (m + 1), D n) + D (m + 1) * W m (m + 1)) +
      D (m + 1) * W m (m + 1) =
      W m 0 - ∑ n ∈ Finset.range (m + 1), D n := by ring
  rwa [halg] at hadd

end A179525Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179525.main := by
  intro m
  exact ⟨A179525Proof.coeff_sum_T1 m, A179525Proof.coeff_sum_T2 m⟩
