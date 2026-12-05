import OMAStatements.S_oeis_a026772
import Mathlib

namespace OMA.P_oeis_a026772

open PowerSeries Finset OMA.S_oeis_a026772

/-! ### 1. Exact diagonal generating functions in PowerSeries Q -/

private def catCoeff : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), catCoeff i.1 * catCoeff (n - i.1)

private def schCoeff : ℕ → ℕ
  | 0 => 1
  | n + 1 => schCoeff n + ∑ i : Fin (n + 1), schCoeff i.1 * schCoeff (n - i.1)

private def dCoeff : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), dCoeff i.1 * (catCoeff (n - i.1) + schCoeff (n - i.1))

private noncomputable def C_gf : PowerSeries ℚ := mk fun n => (catCoeff n : ℚ)
private noncomputable def S_gf : PowerSeries ℚ := mk fun n => (schCoeff n : ℚ)
private noncomputable def D_gf : PowerSeries ℚ := mk fun n => (dCoeff n : ℚ)

private lemma coeff_zero_C_gf : coeff 0 C_gf = 1 := by simp [C_gf, catCoeff]
private lemma coeff_zero_S_gf : coeff 0 S_gf = 1 := by simp [S_gf, schCoeff]
private lemma coeff_zero_D_gf : coeff 0 D_gf = 1 := by simp [D_gf, dCoeff]

private lemma sum_antidiag_fin (n : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ p ∈ antidiagonal n, f p.1 p.2 = ∑ i : Fin (n + 1), f i.1 (n - i.1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => f x y), Finset.sum_range]

private lemma coeff_zero_X_mul (F : PowerSeries ℚ) : coeff 0 (X * F) = 0 := by
  simp

private lemma coeff_succ_X_mul' (n : ℕ) (F : PowerSeries ℚ) : coeff (n + 1) (X * F) = coeff n F := by
  simp

private lemma C_gf_eq : C_gf = 1 + X * C_gf ^ 2 := by
  ext n
  cases n with
  | zero => simp [C_gf, catCoeff]
  | succ n =>
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      coeff_succ_X_mul', sq, coeff_mul]
    simp only [C_gf, coeff_mk]
    rw [sum_antidiag_fin n (fun x y => (catCoeff x : ℚ) * (catCoeff y : ℚ))]
    simp [catCoeff]

private lemma S_gf_eq : S_gf = 1 + X * S_gf + X * S_gf ^ 2 := by
  ext n
  cases n with
  | zero => simp [S_gf, schCoeff]
  | succ n =>
    rw [map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      coeff_succ_X_mul', coeff_succ_X_mul', sq, coeff_mul]
    simp only [S_gf, coeff_mk]
    rw [sum_antidiag_fin n (fun x y => (schCoeff x : ℚ) * (schCoeff y : ℚ))]
    simp [schCoeff]

private lemma D_gf_eq : D_gf = 1 + X * D_gf * C_gf + X * D_gf * S_gf := by
  ext n
  cases n with
  | zero => simp [D_gf, dCoeff]
  | succ n =>
    rw [map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      mul_assoc, mul_assoc, coeff_succ_X_mul', coeff_succ_X_mul', coeff_mul, coeff_mul]
    simp only [D_gf, C_gf, S_gf, coeff_mk]
    rw [sum_antidiag_fin n (fun x y => (dCoeff x : ℚ) * (catCoeff y : ℚ)),
      sum_antidiag_fin n (fun x y => (dCoeff x : ℚ) * (schCoeff y : ℚ)), ← sum_add_distrib]
    simp [dCoeff, mul_add]

private lemma paths_zero_left (j : ℕ) : paths 0 j = 1 := by
  cases j <;> simp [paths]

private lemma paths_zero_right (i : ℕ) : paths i 0 = 1 := by
  cases i <;> simp [paths]

private lemma coeff_zero_pow_S_gf (k : ℕ) : coeff 0 (D_gf * S_gf ^ k) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_zero_D_gf, coeff_zero_S_gf, one_pow, mul_one]

private lemma coeff_zero_pow_C_gf (k : ℕ) : coeff 0 (D_gf * C_gf ^ k) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_zero_D_gf, coeff_zero_C_gf, one_pow, mul_one]

private lemma paths_coeff_aux (N : ℕ) :
    ∀ i j : ℕ, i + j ≤ N →
      (paths i j : ℚ) = coeff (min i j) (D_gf * if i ≤ j then S_gf ^ (j - i) else C_gf ^ (i - j)) := by
  induction N with
  | zero =>
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp [paths_zero_left, coeff_zero_D_gf]
  | succ N ih =>
    intro i j hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [paths_zero_left, coeff_zero_pow_S_gf]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [paths_zero_right, _root_.min_zero, if_neg (by omega : ¬ i ≤ 0), tsub_zero, coeff_zero_pow_C_gf]
      rfl
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨u, rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨v, rfl⟩
    simp only [Nat.succ_eq_add_one] at *
    have hrec : paths (u + 1) (v + 1) =
        paths u (v + 1) + paths (u + 1) v + (if u < v then paths u v else 0) := by
      rw [paths]
    by_cases huv : u < v
    · have h1 := ih u (v + 1) (by omega)
      have h2 := ih (u + 1) v (by omega)
      have h3 := ih u v (by omega)
      have hmin1 : min u (v + 1) = u := by omega
      have hmin2 : min (u + 1) v = u + 1 := by omega
      have hmin3 : min u v = u := by omega
      have hmin_lhs : min (u + 1) (v + 1) = u + 1 := by omega
      rw [hrec, if_pos huv]
      push_cast
      rw [h1, h2, h3, if_pos (by omega : u ≤ v + 1), if_pos (by omega : u + 1 ≤ v),
        if_pos (by omega : u ≤ v),
        hmin1, hmin2, hmin3, hmin_lhs]
      set k := v - u
      have hk1 : 1 ≤ k := by omega
      have hsub1 : v + 1 - u = k + 1 := by omega
      have hsub2 : v - (u + 1) = k - 1 := by omega
      rw [hsub1, hsub2]
      have hS := S_gf_eq
      have hpow1 : D_gf * S_gf ^ (k + 1) = D_gf * S_gf ^ (k - 1) * S_gf ^ 2 := by
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
      have hpow2 : D_gf * S_gf ^ k = D_gf * S_gf ^ (k - 1) * S_gf := by
        have hk_eq : k = (k - 1) + 1 := by omega
        calc
          D_gf * S_gf ^ k = D_gf * S_gf ^ ((k - 1) + 1) := by conv_lhs => rw [hk_eq]
          _ = D_gf * S_gf ^ (k - 1) * S_gf := by rw [pow_succ]; ring
      calc
        coeff u (D_gf * S_gf ^ (k + 1)) + coeff (u + 1) (D_gf * S_gf ^ (k - 1)) +
            coeff u (D_gf * S_gf ^ k)
          = coeff (u + 1) (X * (D_gf * S_gf ^ (k + 1)) + D_gf * S_gf ^ (k - 1) +
              X * (D_gf * S_gf ^ k)) := by
            simp only [map_add, coeff_succ_X_mul']
        _ = coeff (u + 1) (D_gf * S_gf ^ (k - 1) * (1 + X * S_gf + X * S_gf ^ 2)) := by
            rw [hpow1, hpow2]; congr 1; ring
        _ = coeff (u + 1) (D_gf * S_gf ^ k) := by rw [← hS, ← hpow2]
    · by_cases heq : u = v
      · subst heq
        have h1 := ih u (u + 1) (by omega)
        have h2 := ih (u + 1) u (by omega)
        rw [hrec, if_neg (lt_irrefl u), add_zero]
        push_cast
        rw [h1, h2, if_pos (by omega : u ≤ u + 1), if_neg (by omega : ¬ u + 1 ≤ u),
          if_pos (le_rfl : u ≤ u)]
        simp only [min_eq_left (by omega : u ≤ u + 1), min_eq_right (by omega : u ≤ u + 1),
          min_self, Nat.add_sub_cancel_left, tsub_self, pow_zero, pow_one, mul_one]
        have hD := D_gf_eq
        calc
          coeff u (D_gf * S_gf) + coeff u (D_gf * C_gf)
            = coeff (u + 1) (1 + X * D_gf * C_gf + X * D_gf * S_gf) := by
              simp only [map_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
                mul_assoc, coeff_succ_X_mul']; ring
          _ = coeff (u + 1) D_gf := by rw [← hD]
      · have hvu : v < u := by omega
        have h1 := ih u (v + 1) (by omega)
        have h2 := ih (u + 1) v (by omega)
        rw [hrec, if_neg huv, add_zero]
        push_cast
        rw [h1, h2, if_neg (by omega : ¬ u + 1 ≤ v), if_neg (by omega : ¬ u ≤ v)]
        have hmin1 : min u (v + 1) = v + 1 := by omega
        have hmin2 : min (u + 1) v = v := by omega
        have hmin_lhs : min (u + 1) (v + 1) = v + 1 := by omega
        set k := u - v
        have hk1 : 1 ≤ k := by omega
        have hsub2 : u + 1 - v = k + 1 := by omega
        rw [hmin2, hmin_lhs, hsub2]
        have hpow_c : D_gf * C_gf ^ (k - 1) =
            D_gf * (if u ≤ v + 1 then S_gf ^ (v + 1 - u) else C_gf ^ (u - (v + 1))) := by
          by_cases huv1 : u ≤ v + 1
          · have hu1 : u = v + 1 := by omega
            subst hu1
            simp [show k - 1 = 0 by omega]
          · simp [huv1, show u - (v + 1) = k - 1 by omega]
        rw [hmin1, ← hpow_c]
        have hC := C_gf_eq
        have hpow1 : D_gf * C_gf ^ (k + 1) = D_gf * C_gf ^ (k - 1) * C_gf ^ 2 := by
          rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
        have hpow2 : D_gf * C_gf ^ k = D_gf * C_gf ^ (k - 1) * C_gf := by
          have hk_eq : k = (k - 1) + 1 := by omega
          calc
            D_gf * C_gf ^ k = D_gf * C_gf ^ ((k - 1) + 1) := by conv_lhs => rw [hk_eq]
            _ = D_gf * C_gf ^ (k - 1) * C_gf := by rw [pow_succ]; ring
        calc
          coeff (v + 1) (D_gf * C_gf ^ (k - 1)) + coeff v (D_gf * C_gf ^ (k + 1))
            = coeff (v + 1) (D_gf * C_gf ^ (k - 1) + X * (D_gf * C_gf ^ (k + 1))) := by
              simp only [map_add, coeff_succ_X_mul']
          _ = coeff (v + 1) (D_gf * C_gf ^ (k - 1) * (1 + X * C_gf ^ 2)) := by
              rw [hpow1]; congr 1; ring
          _ = coeff (v + 1) (D_gf * C_gf ^ k) := by rw [← hC, ← hpow2]

private noncomputable def A_gf : PowerSeries ℚ := mk fun n => (a n : ℚ)

private lemma A_gf_eq : A_gf = X ^ 2 * D_gf * S_gf ^ 4 := by
  ext n
  rcases lt_or_ge n 2 with hn2 | hn2
  · have ha0 : a n = 0 := by simp [a, hn2]
    rw [A_gf, coeff_mk, ha0, Nat.cast_zero, mul_assoc, coeff_X_pow_mul']
    simp [hn2]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have hpaths := paths_coeff_aux (m + (m + 4)) m (m + 4) le_rfl
    have hmin : min m (m + 4) = m := by omega
    rw [if_pos (by omega : m ≤ m + 4), hmin, show m + 4 - m = 4 by omega] at hpaths
    have ha_eq : (a (m + 2) : ℚ) = (paths m (m + 4) : ℚ) := by
      simp [a, show ¬ (m + 2 < 2) by omega]
    rw [A_gf, coeff_mk, ha_eq, hpaths, mul_assoc, coeff_X_pow_mul']
    simp

/-! ### 2. Polynomial-list engine and theta operator -/

private noncomputable def toPS : List ℤ → PowerSeries ℚ
  | [] => 0
  | c :: cs => PowerSeries.C (c : ℚ) + X * toPS cs

private def pAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

private def pScale (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (k * x) :: pScale k xs

private def pMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => pAdd (pScale x ys) (0 :: pMul xs ys)

private def pPow (a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => pMul a (pPow a k)

private def pThetaAux (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => ((k : ℤ) * c) :: pThetaAux (k + 1) cs

private def pTheta (a : List ℤ) : List ℤ := pThetaAux 0 a

private def pAllZero : List ℤ → Bool
  | [] => true
  | c :: cs => decide (c = 0) && pAllZero cs

private lemma pAllZero_sound : ∀ L : List ℤ, pAllZero L = true → toPS L = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [pAllZero, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toPS, h.1, Int.cast_zero, map_zero, zero_add, pAllZero_sound cs h.2, mul_zero]

private lemma toPS_pAdd : ∀ a b : List ℤ, toPS (pAdd a b) = toPS a + toPS b
  | [], ys => by simp [pAdd, toPS]
  | x :: xs, [] => by simp [pAdd, toPS]
  | x :: xs, y :: ys => by
    simp only [pAdd, toPS, Int.cast_add, map_add, toPS_pAdd xs ys, mul_add]
    ring

private lemma toPS_pScale (k : ℤ) : ∀ a : List ℤ, toPS (pScale k a) = PowerSeries.C (k : ℚ) * toPS a
  | [] => by simp [pScale, toPS]
  | x :: xs => by
    simp only [pScale, toPS, Int.cast_mul, map_mul, toPS_pScale k xs]
    ring

private lemma toPS_pMul : ∀ a b : List ℤ, toPS (pMul a b) = toPS a * toPS b
  | [], _ => by simp [pMul, toPS]
  | x :: xs, ys => by
    simp only [pMul, toPS_pAdd, toPS_pScale, toPS, Int.cast_zero, map_zero, zero_add,
      toPS_pMul xs ys]
    ring

private lemma toPS_pPow (a : List ℤ) : ∀ k : ℕ, toPS (pPow a k) = (toPS a) ^ k
  | 0 => by simp [pPow, toPS]
  | k + 1 => by simp [pPow, toPS_pMul, toPS_pPow a k, pow_succ']

private lemma coeff_toPS_mul (L : List ℤ) (G : PowerSeries ℚ) (m : ℕ) :
    coeff m (toPS L * G) =
      ∑ j ∈ Finset.range L.length, if j ≤ m then (L.getD j 0 : ℚ) * coeff (m - j) G else 0 := by
  induction L generalizing m with
  | nil => simp [toPS]
  | cons c cs ih =>
    rw [toPS, add_mul, map_add, coeff_C_mul, mul_assoc]
    cases m with
    | zero =>
      rw [coeff_zero_X_mul, add_zero, List.length_cons, Finset.sum_range_succ']
      have hzero : ∑ k ∈ Finset.range cs.length,
          (if k + 1 ≤ 0 then ((c :: cs).getD (k + 1) 0 : ℚ) * coeff (0 - (k + 1)) G else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      rw [hzero, zero_add]
      simp
    | succ m =>
      rw [coeff_succ_X_mul', ih m, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        List.getD_cons_succ, Nat.add_le_add_iff_right, Nat.succ_sub_succ_eq_sub]
      rw [add_comm]

private lemma coeff_toPS_ge : ∀ (L : List ℤ) (k : ℕ), L.length ≤ k → coeff k (toPS L) = 0
  | [], _, _ => by simp [toPS]
  | _ :: cs, 0, hk => by simp at hk
  | _ :: cs, k + 1, hk => by
    rw [toPS, map_add, coeff_C, if_neg (Nat.succ_ne_zero k), zero_add, coeff_succ_X_mul']
    exact coeff_toPS_ge cs k (by simpa using hk)

private noncomputable def theta (F : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun n => (n : ℚ) * coeff n F

private lemma coeff_theta (n : ℕ) (F : PowerSeries ℚ) :
    coeff n (theta F) = (n : ℚ) * coeff n F := by
  simp [theta]

private lemma coeff_theta_iter (d n : ℕ) (F : PowerSeries ℚ) :
    coeff n (theta^[d] F) = (n : ℚ) ^ d * coeff n F := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', coeff_theta, ih]
    ring

private lemma theta_add (F G : PowerSeries ℚ) : theta (F + G) = theta F + theta G := by
  ext n; simp [theta, mul_add]

private lemma theta_sub (F G : PowerSeries ℚ) : theta (F - G) = theta F - theta G := by
  ext n; simp [theta, mul_sub]

private lemma theta_zero : theta 0 = 0 := by ext n; simp [theta]
private lemma theta_one : theta 1 = 0 := by ext n; simp [theta, coeff_one]

private lemma theta_mul (F G : PowerSeries ℚ) :
    theta (F * G) = theta F * G + F * theta G := by
  ext n
  simp only [theta, coeff_mk, map_add, coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := by
    change p ∈ antidiagonal n at hp
    exact (mem_antidiagonal.mp hp)
  have hcast : (n : ℚ) = (p.1 : ℚ) + (p.2 : ℚ) := by exact_mod_cast hp'.symm
  rw [hcast]
  ring

private lemma theta_X_pow_C (k : ℕ) (c : ℚ) :
    theta (X ^ k * PowerSeries.C c) = PowerSeries.C ((k : ℚ) * c) * X ^ k := by
  ext n
  rw [coeff_theta, mul_comm (X ^ k) (PowerSeries.C c), coeff_C_mul, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h, mul_comm]

private lemma toPS_pThetaAux : ∀ (a : List ℤ) (k : ℕ),
    theta (X ^ k * toPS a) = X ^ k * toPS (pThetaAux k a)
  | [], k => by simp [pThetaAux, toPS, theta_zero]
  | c :: cs, k => by
    rw [toPS, mul_add, theta_add, theta_X_pow_C,
      show X ^ k * (X * toPS cs) = X ^ (k + 1) * toPS cs by ring,
      toPS_pThetaAux cs (k + 1), pThetaAux, toPS]
    push_cast
    ring

private lemma toPS_pTheta (a : List ℤ) : theta (toPS a) = toPS (pTheta a) := by
  simpa [pTheta] using toPS_pThetaAux a 0

private lemma mul_theta_pow (u : PowerSeries ℚ) : ∀ d : ℕ,
    u * theta (u ^ d) = (d : ℚ) • (theta u * u ^ d)
  | 0 => by simp [theta_one]
  | d + 1 => by
    calc
      u * theta (u ^ (d + 1))
        = (u * theta (u ^ d)) * u + theta u * (u ^ d * u) := by
          rw [pow_succ, theta_mul]; ring
      _ = ((d : ℚ) • (theta u * u ^ d)) * u + theta u * (u ^ d * u) := by
          rw [mul_theta_pow u d]
      _ = ((d : ℚ) + 1) • (theta u * u ^ (d + 1)) := by
          rw [smul_mul_assoc, add_smul, one_smul, pow_succ]
          congr 2
          ring
      _ = ((d + 1 : ℕ) : ℚ) • (theta u * u ^ (d + 1)) := by
          push_cast; rfl

private lemma X_mul_cancel {F G : PowerSeries ℚ} (h : X * F = X * G) : F = G := by
  ext n
  have := congrArg (coeff (n + 1)) h
  simpa only [coeff_succ_X_mul'] using this

/-! ### 3. Radical decomposition and componentwise differential annihilation -/

private def P0_list : List ℤ := [1, -10, 26, -15, 2]
private def P1_list : List ℤ := [1, -6, 6, -1]
private def P2_list : List ℤ := [-1, 7, -9, 2]
private def P3_list : List ℤ := [-1, 3, -1]
private def u1_list : List ℤ := [1, -4]
private def w1_list : List ℤ := [0, -2]
private def u2_list : List ℤ := [1, -6, 1]
private def w2_list : List ℤ := [0, -3, 1]
private def u12_list : List ℤ := pMul u1_list u2_list
private def w12_list : List ℤ := pAdd (pMul w1_list u2_list) (pMul u1_list w2_list)

private noncomputable def r1 : PowerSeries ℚ := 1 - 2 * X * C_gf
private noncomputable def r2 : PowerSeries ℚ := 1 - X - 2 * X * S_gf

private lemma r1_sq : r1 ^ 2 = toPS u1_list := by
  have hC := C_gf_eq
  have : C_gf - X * C_gf ^ 2 = 1 := by linear_combination hC
  have hu : toPS u1_list = 1 - 4 * X := by
    simp [u1_list, toPS, map_ofNat]; ring
  rw [hu]
  calc
    r1 ^ 2 = (1 - 2 * X * C_gf) ^ 2 := rfl
    _ = 1 - 4 * X * (C_gf - X * C_gf ^ 2) := by ring
    _ = 1 - 4 * X := by rw [this, mul_one]

private lemma r2_sq : r2 ^ 2 = toPS u2_list := by
  have hS := S_gf_eq
  have : S_gf - X * S_gf - X * S_gf ^ 2 = 1 := by linear_combination hS
  have hu : toPS u2_list = 1 - 6 * X + X ^ 2 := by
    simp [u2_list, toPS, map_ofNat]; ring
  rw [hu]
  calc
    r2 ^ 2 = (1 - X - 2 * X * S_gf) ^ 2 := rfl
    _ = (1 - X) ^ 2 - 4 * X * (S_gf - X * S_gf - X * S_gf ^ 2) := by ring
    _ = 1 - 6 * X + X ^ 2 := by rw [this]; ring

private lemma D_gf_radical :
    4 * X ^ 2 * D_gf = (-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2 := by
  have hD : (1 - X * C_gf - X * S_gf) * D_gf = 1 := by linear_combination D_gf_eq
  have hsum : 2 * (1 - X * C_gf - X * S_gf) = X + r1 + r2 := by dsimp [r1, r2]; ring
  have hr1 : r1 ^ 2 = 1 - 4 * X := by rw [r1_sq]; simp [u1_list, toPS, map_ofNat]; ring
  have hr2 : r2 ^ 2 = 1 - 6 * X + X ^ 2 := by rw [r2_sq]; simp [u2_list, toPS, map_ofNat]; ring
  have hrat : (X + r1 + r2) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2) = 8 * X ^ 2 := by
    calc
      (X + r1 + r2) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2)
        = (-X + 5 * X ^ 2 + (1 - X) * r1 ^ 2 - r2 ^ 2) +
          (X - X ^ 2 - 1 + 5 * X + r2 ^ 2) * r1 +
          (-X - 1 + 5 * X + r1 ^ 2) * r2 := by ring
      _ = 8 * X ^ 2 := by rw [hr1, hr2]; ring
  have h2_ne : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; rw [← map_ofNat PowerSeries.C 2, constantCoeff_C, map_zero] at this; norm_num at this
  have h2_eq : 2 * ((1 - X * C_gf - X * S_gf) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2)) =
      2 * (4 * X ^ 2) := by
    calc
      2 * ((1 - X * C_gf - X * S_gf) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2))
        = (2 * (1 - X * C_gf - X * S_gf)) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2) := by ring
      _ = (X + r1 + r2) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2) := by rw [hsum]
      _ = 8 * X ^ 2 := hrat
      _ = 2 * (4 * X ^ 2) := by ring
  have h1 : (1 - X * C_gf - X * S_gf) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2) = 4 * X ^ 2 :=
    mul_left_cancel₀ h2_ne h2_eq
  calc
    4 * X ^ 2 * D_gf
      = ((1 - X * C_gf - X * S_gf) * ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2)) * D_gf := by rw [h1]
    _ = ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2) * ((1 - X * C_gf - X * S_gf) * D_gf) := by ring
    _ = (-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2 := by rw [hD, mul_one]

private lemma A_gf_radical :
    4 * X ^ 3 * A_gf = toPS P0_list + toPS P1_list * r1 + toPS P2_list * r2 + toPS P3_list * (r1 * r2) := by
  have h2XS : 2 * X * S_gf = 1 - X - r2 := by dsimp [r2]; ring
  have h64 : 64 * X ^ 4 * A_gf = (4 * X ^ 2 * D_gf) * (2 * X * S_gf) ^ 4 := by
    rw [A_gf_eq]; ring
  rw [D_gf_radical, h2XS] at h64
  have hr1 : r1 ^ 2 = 1 - 4 * X := by rw [r1_sq]; simp [u1_list, toPS, map_ofNat]; ring
  have hr2 : r2 ^ 2 = 1 - 6 * X + X ^ 2 := by rw [r2_sq]; simp [u2_list, toPS, map_ofNat]; ring
  have hsq2 : (1 - X - r2) ^ 2 = (2 - 8 * X + 2 * X ^ 2) - 2 * (1 - X) * r2 := by
    calc
      (1 - X - r2) ^ 2 = (1 - X) ^ 2 - 2 * (1 - X) * r2 + r2 ^ 2 := by ring
      _ = (2 - 8 * X + 2 * X ^ 2) - 2 * (1 - X) * r2 := by rw [hr2]; ring
  have hsq4 : (1 - X - r2) ^ 4 =
      (8 - 64 * X + 128 * X ^ 2 - 64 * X ^ 3 + 8 * X ^ 4) -
      (8 - 40 * X + 40 * X ^ 2 - 8 * X ^ 3) * r2 := by
    calc
      (1 - X - r2) ^ 4 = ((1 - X - r2) ^ 2) ^ 2 := by ring
      _ = (2 - 8 * X + 2 * X ^ 2) ^ 2 - 4 * (1 - X) * (2 - 8 * X + 2 * X ^ 2) * r2 +
          4 * (1 - X) ^ 2 * r2 ^ 2 := by rw [hsq2]; ring
      _ = (8 - 64 * X + 128 * X ^ 2 - 64 * X ^ 3 + 8 * X ^ 4) -
          (8 - 40 * X + 40 * X ^ 2 - 8 * X ^ 3) * r2 := by rw [hr2]; ring
  have hP0 : toPS P0_list = 1 - 10 * X + 26 * X ^ 2 - 15 * X ^ 3 + 2 * X ^ 4 := by
    simp [P0_list, toPS, map_ofNat]; ring
  have hP1 : toPS P1_list = 1 - 6 * X + 6 * X ^ 2 - X ^ 3 := by
    simp [P1_list, toPS, map_ofNat]; ring
  have hP2 : toPS P2_list = -1 + 7 * X - 9 * X ^ 2 + 2 * X ^ 3 := by
    simp [P2_list, toPS, map_ofNat]; ring
  have hP3 : toPS P3_list = -1 + 3 * X - X ^ 2 := by
    simp [P3_list, toPS, map_ofNat]; ring
  have hpoly : ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2) * (1 - X - r2) ^ 4 =
      16 * X * (toPS P0_list + toPS P1_list * r1 + toPS P2_list * r2 + toPS P3_list * (r1 * r2)) := by
    rw [hsq4, hP0, hP1, hP2, hP3]
    calc
      ((-1 + 5 * X) + (1 - X) * r1 - r2 + r1 * r2) *
          ((8 - 64 * X + 128 * X ^ 2 - 64 * X ^ 3 + 8 * X ^ 4) -
          (8 - 40 * X + 40 * X ^ 2 - 8 * X ^ 3) * r2)
        = ((-1 + 5 * X) * (8 - 64 * X + 128 * X ^ 2 - 64 * X ^ 3 + 8 * X ^ 4) +
            (8 - 40 * X + 40 * X ^ 2 - 8 * X ^ 3) * r2 ^ 2) +
          ((1 - X) * (8 - 64 * X + 128 * X ^ 2 - 64 * X ^ 3 + 8 * X ^ 4) -
            (8 - 40 * X + 40 * X ^ 2 - 8 * X ^ 3) * r2 ^ 2) * r1 +
          ((-1) * (8 - 64 * X + 128 * X ^ 2 - 64 * X ^ 3 + 8 * X ^ 4) -
            (-1 + 5 * X) * (8 - 40 * X + 40 * X ^ 2 - 8 * X ^ 3)) * r2 +
          ((8 - 64 * X + 128 * X ^ 2 - 64 * X ^ 3 + 8 * X ^ 4) -
            (1 - X) * (8 - 40 * X + 40 * X ^ 2 - 8 * X ^ 3)) * (r1 * r2) := by ring
      _ = 16 * X * ((1 - 10 * X + 26 * X ^ 2 - 15 * X ^ 3 + 2 * X ^ 4) +
            (1 - 6 * X + 6 * X ^ 2 - X ^ 3) * r1 +
            (-1 + 7 * X - 9 * X ^ 2 + 2 * X ^ 3) * r2 +
            (-1 + 3 * X - X ^ 2) * (r1 * r2)) := by
          rw [hr2]; ring
  rw [hpoly] at h64
  have h16 : (16 : PowerSeries ℚ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; rw [← map_ofNat PowerSeries.C 16, constantCoeff_C, map_zero] at this; norm_num at this
  have hX : X * (4 * X ^ 3 * A_gf) =
      X * (toPS P0_list + toPS P1_list * r1 + toPS P2_list * r2 + toPS P3_list * (r1 * r2)) := by
    have hl : (64 * X ^ 4 * A_gf : PowerSeries ℚ) = 16 * (X * (4 * X ^ 3 * A_gf)) := by ring
    have hr : (16 * X * (toPS P0_list + toPS P1_list * r1 + toPS P2_list * r2 + toPS P3_list * (r1 * r2)) :
        PowerSeries ℚ) =
        16 * (X * (toPS P0_list + toPS P1_list * r1 + toPS P2_list * r2 + toPS P3_list * (r1 * r2))) := by ring
    rw [hl, hr] at h64
    exact mul_left_cancel₀ h16 h64
  exact X_mul_cancel hX

private lemma r1_diff : toPS u1_list * theta r1 = toPS w1_list * r1 := by
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; rw [← map_ofNat PowerSeries.C 2, constantCoeff_C, map_zero] at this; norm_num at this
  have hsq : theta (r1 ^ 2) = theta (toPS u1_list) := congrArg theta r1_sq
  have hl : theta (r1 ^ 2) = 2 * r1 * theta r1 := by rw [sq, theta_mul]; ring
  have hr : theta (toPS u1_list) = 2 * toPS w1_list := by
    rw [toPS_pTheta]
    have hEq : pTheta u1_list = pScale 2 w1_list := by decide
    rw [hEq, toPS_pScale]
    simp [map_ofNat]
  rw [hl, hr] at hsq
  have hmul := congrArg (r1 * ·) hsq
  have hm : r1 * (2 * r1 * theta r1) = 2 * (toPS u1_list * theta r1) := by
    calc
      r1 * (2 * r1 * theta r1) = 2 * (r1 ^ 2 * theta r1) := by ring
      _ = 2 * (toPS u1_list * theta r1) := by rw [r1_sq]
  rw [hm] at hmul
  exact mul_left_cancel₀ h2 (by linear_combination hmul)

private lemma r2_diff : toPS u2_list * theta r2 = toPS w2_list * r2 := by
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; rw [← map_ofNat PowerSeries.C 2, constantCoeff_C, map_zero] at this; norm_num at this
  have hsq : theta (r2 ^ 2) = theta (toPS u2_list) := congrArg theta r2_sq
  have hl : theta (r2 ^ 2) = 2 * r2 * theta r2 := by rw [sq, theta_mul]; ring
  have hr : theta (toPS u2_list) = 2 * toPS w2_list := by
    rw [toPS_pTheta]
    have hEq : pTheta u2_list = pScale 2 w2_list := by decide
    rw [hEq, toPS_pScale]
    simp [map_ofNat]
  rw [hl, hr] at hsq
  have hmul := congrArg (r2 * ·) hsq
  have hm : r2 * (2 * r2 * theta r2) = 2 * (toPS u2_list * theta r2) := by
    calc
      r2 * (2 * r2 * theta r2) = 2 * (r2 ^ 2 * theta r2) := by ring
      _ = 2 * (toPS u2_list * theta r2) := by rw [r2_sq]
  rw [hm] at hmul
  exact mul_left_cancel₀ h2 (by linear_combination hmul)

private lemma r12_diff : toPS u12_list * theta (r1 * r2) = toPS w12_list * (r1 * r2) := by
  rw [u12_list, w12_list, toPS_pAdd, toPS_pMul, toPS_pMul, toPS_pMul, theta_mul]
  calc
    toPS u1_list * toPS u2_list * (theta r1 * r2 + r1 * theta r2)
      = (toPS u1_list * theta r1) * toPS u2_list * r2 + toPS u1_list * r1 * (toPS u2_list * theta r2) := by ring
    _ = (toPS w1_list * r1) * toPS u2_list * r2 + toPS u1_list * r1 * (toPS w2_list * r2) := by
        rw [r1_diff, r2_diff]
    _ = (toPS w1_list * toPS u2_list + toPS u1_list * toPS w2_list) * (r1 * r2) := by ring

private def qPoly : ℕ → List ℤ
  | 0 => [0, 0, 204226000273919808, -1580651655578866944, -3398386366874011584, 62627287043608520304, -191834285562219170688, 188602264044178052400, -4586545863891220320, -838395315645413904]
  | 1 => [-16864768404112638, 360722872261848242, -2673640856014191254, 5446737046090126798, 30655849629556158894, -200746292019746165942, 432152014669390068510, -348017138333506054526, 36795803540894356744, 1156787753463216692]
  | 2 => [24536679565646509, -468886906285122593, 3214809173870881953, -7064840562647596109, -21404676796655203189, 150383911128407526961, -307663300090065509701, 240068405188473125913, -41164783368214516420, 1499304246767048276]
  | 3 => [-8355351726032646, 165392060456389318, -1190273558472486526, 3103154468191226534, 4202892230306847378, -42268420780661809126, 89611752753202894518, -71075760100337612470, 15523603003771340540, -987821498330423312]
  | 4 => [683440564498775, -14680943042715007, 115576812096278739, -346716352496404327, -254358906902769779, 4096127756151299723, -9245640254696084879, 7520597900530912203, -1845523424802523016, 138449032213542448]
  | _ => []

private noncomputable def Q_op (F : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ d ∈ Finset.range 5, toPS (qPoly d) * theta^[d] F

private lemma Q_op_add (F G : PowerSeries ℚ) : Q_op (F + G) = Q_op F + Q_op G := by
  have hiter : ∀ d : ℕ, theta^[d] (F + G) = theta^[d] F + theta^[d] G := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => simp only [Function.iterate_succ_apply', ih, theta_add]
  simp only [Q_op, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [hiter d, mul_add]

private def radG (f uL wL : List ℤ) : ℕ → List ℤ
  | 0 => f
  | d + 1 => pAdd (pMul uL (pTheta (radG f uL wL d)))
      (pMul (pAdd wL (pScale (-(d : ℤ)) (pTheta uL))) (radG f uL wL d))

private def radRes (f uL wL : List ℤ) : List ℤ :=
  pAdd (pMul (qPoly 0) (pMul (pPow uL 4) (radG f uL wL 0)))
    (pAdd (pMul (qPoly 1) (pMul (pPow uL 3) (radG f uL wL 1)))
      (pAdd (pMul (qPoly 2) (pMul (pPow uL 2) (radG f uL wL 2)))
        (pAdd (pMul (qPoly 3) (pMul (pPow uL 1) (radG f uL wL 3)))
          (pMul (qPoly 4) (pMul (pPow uL 0) (radG f uL wL 4))))))

private lemma radG_spec (f uL wL : List ℤ) (r : PowerSeries ℚ)
    (hr : toPS uL * theta r = toPS wL * r) :
    ∀ d : ℕ, (toPS uL) ^ d * theta^[d] (toPS f * r) = toPS (radG f uL wL d) * r
  | 0 => by simp [radG]
  | d + 1 => by
    have ih := radG_spec f uL wL r hr d
    let u := toPS uL
    let w := toPS wL
    let g := toPS (radG f uL wL d)
    have htheta_lhs : theta (u ^ d * theta^[d] (toPS f * r)) =
        theta (u ^ d) * theta^[d] (toPS f * r) + u ^ d * theta^[d + 1] (toPS f * r) := by
      rw [theta_mul, Function.iterate_succ_apply']
    have hmul_lhs : u * theta (u ^ d * theta^[d] (toPS f * r)) =
        ((d : ℚ) • theta u) * (g * r) + u ^ (d + 1) * theta^[d + 1] (toPS f * r) := by
      rw [htheta_lhs, mul_add, ← mul_assoc, mul_theta_pow u d]
      have h1 : (d : ℚ) • (theta u * u ^ d) * theta^[d] (toPS f * r) =
          ((d : ℚ) • theta u) * (u ^ d * theta^[d] (toPS f * r)) := by
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc]
      rw [h1, ih, ← mul_assoc u (u ^ d), ← pow_succ']
    have hmul_rhs : u * theta (g * r) = (u * theta g + w * g) * r := by
      rw [theta_mul, mul_add, ← mul_assoc u g (theta r), mul_comm u g, mul_assoc g u (theta r), hr]
      ring
    have heq : ((d : ℚ) • theta u) * (g * r) + u ^ (d + 1) * theta^[d + 1] (toPS f * r) =
        (u * theta g + w * g) * r := by
      rw [← hmul_lhs, ih, hmul_rhs]
    have hstep : u ^ (d + 1) * theta^[d + 1] (toPS f * r) =
        (u * theta g + (w + PowerSeries.C (-(d : ℚ)) * theta u) * g) * r := by
      have hC : PowerSeries.C (-(d : ℚ)) * theta u = -((d : ℚ) • theta u) := by
        ext n
        rw [coeff_C_mul, map_neg, coeff_smul, smul_eq_mul]
        ring
      rw [hC]
      linear_combination heq
    dsimp only [u, w, g] at hstep
    rw [toPS_pTheta, toPS_pTheta] at hstep
    rw [radG, toPS_pAdd, toPS_pMul, toPS_pMul, toPS_pAdd, toPS_pScale, Int.cast_neg,
      Int.cast_natCast]
    exact hstep

private lemma Q_op_eq_zero_of_rad (f uL wL : List ℤ) (r : PowerSeries ℚ)
    (hu0 : uL.headD 0 = 1) (hr : toPS uL * theta r = toPS wL * r)
    (hres : pAllZero (radRes f uL wL) = true) :
    Q_op (toPS f * r) = 0 := by
  let u := toPS uL
  have hmul : u ^ 4 * Q_op (toPS f * r) = toPS (radRes f uL wL) * r := by
    rw [Q_op, mul_sum]
    have hsum : ∀ d ≤ 4, u ^ 4 * (toPS (qPoly d) * theta^[d] (toPS f * r)) =
        toPS (qPoly d) * toPS (pPow uL (4 - d)) * toPS (radG f uL wL d) * r := by
      intro d hd
      have hpow : u ^ 4 = u ^ (4 - d) * u ^ d := by
        rw [← pow_add, show 4 - d + d = 4 by omega]
      calc
        u ^ 4 * (toPS (qPoly d) * theta^[d] (toPS f * r))
          = toPS (qPoly d) * u ^ (4 - d) * (u ^ d * theta^[d] (toPS f * r)) := by
            rw [hpow]; ring
        _ = toPS (qPoly d) * toPS (pPow uL (4 - d)) * toPS (radG f uL wL d) * r := by
            rw [radG_spec f uL wL r hr d, toPS_pPow]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [hsum 4 (by omega), hsum 3 (by omega), hsum 2 (by omega), hsum 1 (by omega), hsum 0 (by omega)]
    simp only [radRes, toPS_pAdd, toPS_pMul, Nat.sub_self, show 4 - 3 = 1 by rfl,
      show 4 - 2 = 2 by rfl, show 4 - 1 = 3 by rfl, show 4 - 0 = 4 by rfl]
    ring
  rw [pAllZero_sound _ hres, zero_mul] at hmul
  have hunit_u : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    cases uL with
    | nil => simp at hu0
    | cons c cs =>
      simp only [List.headD_cons] at hu0
      simp [u, toPS, hu0]
  rw [mul_comm] at hmul
  exact (hunit_u.pow 4).mul_left_eq_zero.mp hmul

private lemma rad_res1_zero : pAllZero (radRes P1_list u1_list w1_list) = true := by decide
private lemma rad_res2_zero : pAllZero (radRes P2_list u2_list w2_list) = true := by decide
private lemma rad_res3_zero : pAllZero (radRes P3_list u12_list w12_list) = true := by decide

private lemma Q_op_P1 : Q_op (toPS P1_list * r1) = 0 :=
  Q_op_eq_zero_of_rad P1_list u1_list w1_list r1 rfl r1_diff rad_res1_zero

private lemma Q_op_P2 : Q_op (toPS P2_list * r2) = 0 :=
  Q_op_eq_zero_of_rad P2_list u2_list w2_list r2 rfl r2_diff rad_res2_zero

private lemma Q_op_P3 : Q_op (toPS P3_list * (r1 * r2)) = 0 :=
  Q_op_eq_zero_of_rad P3_list u12_list w12_list (r1 * r2) rfl r12_diff rad_res3_zero

private lemma qPoly_length (d : ℕ) (hd : d < 5) : (qPoly d).length = 10 := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

private def pCoeffs : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (0, -21427606647247326, -13755695485713455, -154064952047346, 683440564498775)
  | 1 => (-65860485649119456, 89795231149462, 171122823428053147, 47944516114669262, -14680943042715007)
  | 2 => (-329302428245597280, 647464064695228030, 337449371031094809, -727966310087371570, 115576812096278739)
  | 3 => (-1580651655578866944, 5446737046090126798, -7064840562647596109, 3103154468191226534, -346716352496404327)
  | 4 => (-59916163930294990824, 87091315541398186522, -35539506928992363997, 5220327857917926494, -254358906902769779)
  | 5 => (1469340925940446228608, -1440579074098159574434, 502301501960009575069, -75037442829872206910, 4096127756151299723)
  | 6 => (-7425674215347839990712, 5696178287053438445634, -1613433648622480143829, 200559435809555913066, -9245640254696084879)
  | 7 => (11895887009351293007160, -7605473927193409984358, 1814954924843492047041, -191405326508832207718, 7520597900530912203)
  | 8 => (-4311587663746720367040, 2535475574907151569444, -550847342145163076920, 52434071499821800860, -1845523424802523016)
  | 9 => (438995220435311471880, -243139548859927755388, 49185082174839836660, -4310598271455442064, 138449032213542448)
  | _ => (0, 0, 0, 0, 0)

private lemma p_eq_pCoeffs (j : Fin 10) (n : ℤ) :
    let c := pCoeffs j.1
    p j.1 n = c.1 + n * (c.2.1 + n * (c.2.2.1 + n * (c.2.2.2.1 + n * c.2.2.2.2))) := by
  fin_cases j <;> rfl

private lemma p_shift_rat_eq_qPoly (j : Fin 10) (m : ℚ) :
    ((pCoeffs j.1).1 : ℚ) + (m - 3) * (((pCoeffs j.1).2.1 : ℚ) + (m - 3) *
      (((pCoeffs j.1).2.2.1 : ℚ) + (m - 3) * (((pCoeffs j.1).2.2.2.1 : ℚ) +
        (m - 3) * ((pCoeffs j.1).2.2.2.2 : ℚ)))) =
      ∑ d ∈ Finset.range 5, ((qPoly d).getD j.1 0 : ℚ) * (m - j.1 : ℚ) ^ d := by
  fin_cases j <;> (simp [pCoeffs, qPoly, Finset.sum_range_succ]; ring)

private noncomputable def theta3 (F : PowerSeries ℚ) : PowerSeries ℚ := theta F - (3 : ℚ) • F

private noncomputable def hornerTheta3 (c : ℤ × ℤ × ℤ × ℤ × ℤ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  (c.1 : ℚ) • F + theta3 ((c.2.1 : ℚ) • F + theta3 ((c.2.2.1 : ℚ) • F +
    theta3 ((c.2.2.2.1 : ℚ) • F + theta3 ((c.2.2.2.2 : ℚ) • F))))

private lemma coeff_hornerTheta3 (c : ℤ × ℤ × ℤ × ℤ × ℤ) (F : PowerSeries ℚ) (m : ℕ) :
    coeff m (hornerTheta3 c F) =
      ((c.1 : ℚ) + ((m : ℚ) - 3) * ((c.2.1 : ℚ) + ((m : ℚ) - 3) * ((c.2.2.1 : ℚ) +
        ((m : ℚ) - 3) * ((c.2.2.2.1 : ℚ) + ((m : ℚ) - 3) * (c.2.2.2.2 : ℚ))))) * coeff m F := by
  have h3 : ∀ G : PowerSeries ℚ, coeff m (theta3 G) = ((m : ℚ) - 3) * coeff m G := by
    intro G; simp [theta3, coeff_theta, sub_mul]
  simp only [hornerTheta3, map_add, coeff_smul, smul_eq_mul, h3]
  ring

private noncomputable def L_shifted (F : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.range 10, hornerTheta3 (pCoeffs j) (X ^ j * F)

private lemma L_shifted_eq_Q_op (F : PowerSeries ℚ) : L_shifted F = Q_op F := by
  ext m
  rw [L_shifted, map_sum, Q_op, map_sum]
  have h1 : (∑ j ∈ Finset.range 10, coeff m (hornerTheta3 (pCoeffs j) (X ^ j * F))) =
      ∑ j : Fin 10, if j.1 ≤ m then
        (p j.1 ((m : ℤ) - 3) : ℚ) * coeff (m - j.1) F else 0 := by
    rw [Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_hornerTheta3, coeff_X_pow_mul']
    split_ifs with hjm
    · have hp := p_eq_pCoeffs j ((m : ℤ) - 3)
      dsimp only at hp
      have hcast : (p j.1 ((m : ℤ) - 3) : ℚ) =
          (pCoeffs j.1).1 + ((m : ℚ) - 3) * ((pCoeffs j.1).2.1 + ((m : ℚ) - 3) * ((pCoeffs j.1).2.2.1 +
            ((m : ℚ) - 3) * ((pCoeffs j.1).2.2.2.1 + ((m : ℚ) - 3) * (pCoeffs j.1).2.2.2.2))) := by
        exact_mod_cast hp
      rw [hcast]
    · ring
  have h2 : (∑ d ∈ Finset.range 5, coeff m (toPS (qPoly d) * theta^[d] F)) =
      ∑ j : Fin 10, if j.1 ≤ m then
        (∑ d ∈ Finset.range 5, ((qPoly d).getD j.1 0 : ℚ) * ((m : ℚ) - j.1) ^ d) *
          coeff (m - j.1) F else 0 := by
    have hs : ∀ d ∈ Finset.range 5,
        coeff m (toPS (qPoly d) * theta^[d] F) =
          ∑ j : Fin 10, if j.1 ≤ m then
            ((qPoly d).getD j.1 0 : ℚ) * ((m : ℚ) - j.1) ^ d * coeff (m - j.1) F else 0 := by
      intro d hd
      rw [mem_range] at hd
      rw [coeff_toPS_mul, qPoly_length d hd, Finset.sum_range]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hjm
      · rw [coeff_theta_iter, show ((m - j.1 : ℕ) : ℚ) = (m : ℚ) - j.1 by
          rw [Nat.cast_sub hjm]]
        ring
      · rfl
    rw [sum_congr rfl hs, Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hjm : j.1 ≤ m
    · simp only [hjm, ↓reduceIte, ← sum_mul]
    · simp [hjm]
  rw [h1, h2]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hjm
  · congr 1
    have hp := p_eq_pCoeffs j ((m : ℤ) - 3)
    have hq := p_shift_rat_eq_qPoly j (m : ℚ)
    dsimp only at hp
    have hcast : (p j.1 ((m : ℤ) - 3) : ℚ) =
        ((pCoeffs j.1).1 : ℚ) + ((m : ℚ) - 3) * (((pCoeffs j.1).2.1 : ℚ) + ((m : ℚ) - 3) *
          (((pCoeffs j.1).2.2.1 : ℚ) + ((m : ℚ) - 3) * (((pCoeffs j.1).2.2.2.1 : ℚ) +
            ((m : ℚ) - 3) * ((pCoeffs j.1).2.2.2.2 : ℚ)))) := by
      exact_mod_cast hp
    rw [hcast]
    exact hq
  · rfl

private lemma coeff_L_shifted_P0 (m : ℕ) (hm : 14 ≤ m) :
    coeff m (L_shifted (toPS P0_list)) = 0 := by
  rw [L_shifted, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rw [coeff_hornerTheta3, coeff_X_pow_mul']
  have hjm : j ≤ m := by omega
  rw [if_pos hjm, coeff_toPS_ge P0_list (m - j) (by simp [P0_list]; omega), mul_zero]

theorem solution :
    ∀ n : ℕ, 11 ≤ n →
      ∑ j ∈ Finset.range 10, p j (n : ℤ) * (a (n - j) : ℤ) = 0 := by
  intro n hn
  have h4q : (4 : ℚ) * ∑ j ∈ Finset.range 10, (p j (n : ℤ) : ℚ) * (a (n - j) : ℚ) =
      coeff (n + 3) (L_shifted (4 * X ^ 3 * A_gf)) := by
    rw [L_shifted, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hjn : j ≤ n := by omega
    rw [coeff_hornerTheta3,
      show X ^ j * (4 * X ^ 3 * A_gf) = PowerSeries.C (4 : ℚ) * (X ^ (j + 3) * A_gf) by
        rw [map_ofNat]; ring,
      coeff_C_mul, coeff_X_pow_mul', if_pos (by omega : j + 3 ≤ n + 3),
      show n + 3 - (j + 3) = n - j by omega, A_gf, coeff_mk]
    have hp_cast : (((n + 3 : ℕ) : ℚ) - 3) = (n : ℚ) := by push_cast; ring
    have hpj := p_eq_pCoeffs ⟨j, hj⟩ (n : ℤ)
    dsimp only at hpj
    have hpj_q : (p j (n : ℤ) : ℚ) =
        ((pCoeffs j).1 : ℚ) + (n : ℚ) * (((pCoeffs j).2.1 : ℚ) + (n : ℚ) * (((pCoeffs j).2.2.1 : ℚ) +
          (n : ℚ) * (((pCoeffs j).2.2.2.1 : ℚ) + (n : ℚ) * ((pCoeffs j).2.2.2.2 : ℚ)))) := by
      exact_mod_cast hpj
    rw [hp_cast, ← hpj_q]
    ring
  have hzero : coeff (n + 3) (L_shifted (4 * X ^ 3 * A_gf)) = 0 := by
    rw [A_gf_radical, L_shifted_eq_Q_op, Q_op_add, Q_op_add, Q_op_add,
      Q_op_P1, Q_op_P2, Q_op_P3, add_zero, add_zero, add_zero, ← L_shifted_eq_Q_op]
    exact coeff_L_shifted_P0 (n + 3) (by omega)
  rw [hzero] at h4q
  have hsum_q : (∑ j ∈ Finset.range 10, (p j (n : ℤ) : ℚ) * (a (n - j) : ℚ)) = 0 :=
    (mul_eq_zero.mp h4q).resolve_left (by norm_num)
  exact_mod_cast hsum_q

end OMA.P_oeis_a026772

theorem OMA.solution : type_of% @OMA.S_oeis_a026772.main :=
  OMA.P_oeis_a026772.solution
