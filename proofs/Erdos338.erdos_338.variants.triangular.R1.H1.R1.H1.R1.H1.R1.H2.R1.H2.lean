import OMAReductions.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

/-! Elementary proof of Mortenson (1.12), closing Erdos338.erdos_338.variants.triangular:
1. Gauss's identity via Shanks telescoping gives `(E^3).coeff m = f(m)`, the number of
   representations of `m` as a sum of three triangular numbers.
2. Convolving both `f(m)` and the cone count `g(m)` with triangular numbers yields, for
   every odd `N = 2*n + 1`, two 4-variable counts `LHS_conv(N)` and `RHS_conv(N)`.
3. `LHS_conv(N) = sigma(N)` follows from Jacobi's two-squares count in `GaussianInt` and
   a sign-reversing involution on `u*s + v*t = N`.
4. `RHS_conv(N) = sigma(N)` follows from a 1-to-1 bijection with right `SL_2(Z)`-cosets of
   determinant `N`, proved via three polynomial sum-of-squares identities (uniqueness) and
   elementary descent on `|p+r| + |q+r| + |p+q|` (existence).
5. Strong induction on `m` concludes `f(m) = g(m)`. -/

namespace OMA.Mortenson112

open Finset Polynomial

noncomputable section

/- ### Section 1: Gauss triangular-number product via Shanks telescoping -/

private def O (j : ℕ) : ℤ[X] := ∏ k ∈ range j, (1 - X ^ (2 * k + 1))

private def Ev (a b : ℕ) : ℤ[X] := ∏ k ∈ Ico (a + 1) (b + 1), (1 - X ^ (2 * k))

private def L (n : ℕ) : ℤ[X] := ∑ s ∈ range n, X ^ (s * (2 * n + 1)) * Ev s n * O s

private def Tr (x : ℕ) : ℕ := ∑ j ∈ range x, (j + 1)

private def S (n : ℕ) : ℤ[X] := ∑ x ∈ range (2 * n), X ^ (Tr x)

private def beta (n j : ℕ) : ℤ[X] :=
  X ^ (j * (2 * n + 1)) * (∏ k ∈ Ico j (n + 1), (1 - X ^ (2 * k))) * O j

private lemma Tr_succ (x : ℕ) : Tr (x + 1) = Tr x + (x + 1) := by
  simp [Tr, sum_range_succ]

private lemma Tr_zero : Tr 0 = 0 := by simp [Tr]

private lemma le_Tr (x : ℕ) : x ≤ Tr x := by
  induction x with
  | zero => simp [Tr]
  | succ x ih => rw [Tr_succ]; omega

private lemma Tr_pos {x : ℕ} (hx : 0 < x) : 0 < Tr x := by
  have := le_Tr x; omega

private lemma sq_two_mul_add_one (x : ℕ) : (2 * x + 1) ^ 2 = 8 * Tr x + 1 := by
  induction x with
  | zero => simp [Tr]
  | succ x ih => rw [Tr_succ]; nlinarith

private lemma Tr_two (n : ℕ) :
    Tr (2 * n) = n * (2 * n + 1) ∧ Tr (2 * n + 1) = (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [Tr]
  | succ n ih =>
    have h1 : Tr (2 * (n + 1)) = (n + 1) * (2 * (n + 1) + 1) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Tr_succ, ih.2]; ring
    refine ⟨h1, ?_⟩
    rw [Tr_succ, h1]; ring

private lemma beta_zero (n : ℕ) : beta n 0 = 0 := by
  unfold beta
  rw [prod_eq_zero (i := 0) (by simp) (by simp)]
  simp

private lemma Ev_succ_right (j n : ℕ) (h : j ≤ n) :
    Ev j (n + 1) = Ev j n * (1 - X ^ (2 * (n + 1))) := by
  unfold Ev
  rw [prod_Ico_succ_top (by omega)]

private lemma prod_Ico_bot (j n : ℕ) (h : j < n + 1) :
    (∏ k ∈ Ico j (n + 1), (1 - X ^ (2 * k) : ℤ[X])) = (1 - X ^ (2 * j)) * Ev j n := by
  unfold Ev
  rw [prod_eq_prod_Ico_succ_bot h]

private lemma O_succ (j : ℕ) : O (j + 1) = O j * (1 - X ^ (2 * j + 1)) := by
  simp [O, prod_range_succ]

private lemma tele (n j : ℕ) (hj : j ≤ n) :
    ∑ s ∈ range j, (X ^ (s * (2 * n + 3)) * Ev s (n + 1) * O s -
      (1 - X ^ (2 * n + 1)) * (X ^ (s * (2 * n + 1)) * Ev s n * O s)) = beta n j := by
  induction j with
  | zero => simp [beta_zero]
  | succ j ih =>
    rw [sum_range_succ, ih (by omega), Ev_succ_right j n (by omega)]
    unfold beta
    rw [prod_Ico_bot j n (by omega), O_succ]
    have e : (∏ k ∈ Ico (j + 1) (n + 1), (1 - X ^ (2 * k) : ℤ[X])) = Ev j n := rfl
    rw [e]
    ring

private lemma shanks (n : ℕ) : L n = O n * S n := by
  induction n with
  | zero => simp [L, S]
  | succ n ih =>
    have hL : L (n + 1) = beta n n + (1 - X ^ (2 * n + 1)) * L n +
        X ^ (n * (2 * n + 3)) * (1 - X ^ (2 * (n + 1))) * O n := by
      have hE : Ev n (n + 1) = 1 - X ^ (2 * (n + 1)) := by simp [Ev]
      have hc : ∀ s ∈ range n, X ^ (s * (2 * (n + 1) + 1)) * Ev s (n + 1) * O s =
          (X ^ (s * (2 * n + 3)) * Ev s (n + 1) * O s -
            (1 - X ^ (2 * n + 1)) * (X ^ (s * (2 * n + 1)) * Ev s n * O s)) +
          (1 - X ^ (2 * n + 1)) * (X ^ (s * (2 * n + 1)) * Ev s n * O s) := by
        intro s _
        rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
        ring
      unfold L
      rw [sum_range_succ, sum_congr rfl hc, sum_add_distrib, tele n n le_rfl, ← mul_sum, hE,
        show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
    have hb : beta n n = X ^ (n * (2 * n + 1)) * (1 - X ^ (2 * n)) * O n := by simp [beta]
    have hS : S (n + 1) = S n + X ^ (n * (2 * n + 1)) + X ^ ((n + 1) * (2 * n + 1)) := by
      unfold S
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        (Tr_two n).1, (Tr_two n).2]
    rw [hL, hb, ih, hS, O_succ]
    ring

private lemma dvd_mul_cong {M : ℕ} {a b c d : ℤ[X]} (h1 : X ^ M ∣ a - b) (h2 : X ^ M ∣ c - d) :
    X ^ M ∣ a * c - b * d := by
  have : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma prod_cong_one {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (h : ∀ i ∈ s, X ^ M ∣ f i - 1) : X ^ M ∣ (∏ i ∈ s, f i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have := dvd_mul_cong (h a (mem_insert_self a s))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))
    simpa using this

private lemma pow_cong_one {M k : ℕ} (hk : M ≤ k) : X ^ M ∣ (1 - X ^ k : ℤ[X]) - 1 := by
  have : (1 - X ^ k : ℤ[X]) - 1 = -(X ^ k) := by ring
  rw [this, dvd_neg]
  exact pow_dvd_pow _ hk

private lemma pow_cong_one' {M k : ℕ} (hk : M ≤ k) : X ^ M ∣ (1 + X ^ k : ℤ[X]) - 1 := by
  have : (1 + X ^ k : ℤ[X]) - 1 = X ^ k := by ring
  rw [this]
  exact pow_dvd_pow _ hk

private lemma one_sub_ne_zero {k : ℕ} (hk : k ≠ 0) : (1 - X ^ k : ℤ[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp [zero_pow hk] at this

private lemma euler (N : ℕ) :
    (∏ i ∈ range (2 * N), (1 + X ^ (i + 1) : ℤ[X])) * O N =
      ∏ i ∈ Ico N (2 * N), (1 - X ^ (2 * (i + 1)) : ℤ[X]) := by
  have ha : (∏ i ∈ range (2 * N), (1 + X ^ (i + 1) : ℤ[X])) *
      ∏ i ∈ range (2 * N), (1 - X ^ (i + 1) : ℤ[X]) =
      ∏ i ∈ range (2 * N), (1 - X ^ (2 * (i + 1)) : ℤ[X]) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    rw [pow_mul']
    ring
  have hb : ∀ N : ℕ, (∏ i ∈ range (2 * N), (1 - X ^ (i + 1) : ℤ[X])) =
      O N * ∏ i ∈ range N, (1 - X ^ (2 * (i + 1)) : ℤ[X]) := by
    intro N
    induction N with
    | zero => simp [O]
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        O_succ, prod_range_succ]
      rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring]
      ring
  have hc : (∏ i ∈ range (2 * N), (1 - X ^ (2 * (i + 1)) : ℤ[X])) =
      (∏ i ∈ range N, (1 - X ^ (2 * (i + 1)) : ℤ[X])) *
        ∏ i ∈ Ico N (2 * N), (1 - X ^ (2 * (i + 1)) : ℤ[X]) :=
    (prod_range_mul_prod_Ico _ (by omega)).symm
  have hQ : (∏ i ∈ range N, (1 - X ^ (2 * (i + 1)) : ℤ[X])) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => one_sub_ne_zero (by omega))
  rw [hb, hc] at ha
  apply mul_left_cancel₀ hQ
  rw [← ha]
  ring

private lemma gauss_cong (m : ℕ) :
    X ^ (m + 1) ∣ (∏ i ∈ Icc 1 m, ((1 + X ^ i) * (1 - X ^ (2 * i)) : ℤ[X])) -
      ∑ x ∈ range (m + 1), X ^ (Tr x) := by
  have hF : X ^ (m + 1) ∣ (∏ i ∈ Icc 1 m, (1 + X ^ i : ℤ[X])) -
      ∏ i ∈ range (2 * (m + 1)), (1 + X ^ (i + 1) : ℤ[X]) := by
    rw [← prod_range_mul_prod_Ico _ (show m ≤ 2 * (m + 1) by omega)]
    have e : (∏ i ∈ Icc 1 m, (1 + X ^ i : ℤ[X])) =
        ∏ i ∈ range m, (1 + X ^ (i + 1) : ℤ[X]) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
      refine prod_congr (by simp) (fun i _ => by rw [add_comm 1 i])
    rw [e]
    have h1 := prod_cong_one (M := (m + 1)) (Ico m (2 * (m + 1)))
      (fun i => (1 + X ^ (i + 1) : ℤ[X]))
      (fun i hi => pow_cong_one' (by simp at hi; omega))
    have : (∏ i ∈ range m, (1 + X ^ (i + 1) : ℤ[X])) -
        (∏ i ∈ range m, (1 + X ^ (i + 1) : ℤ[X])) *
          ∏ i ∈ Ico m (2 * (m + 1)), (1 + X ^ (i + 1)) =
        -((∏ i ∈ range m, (1 + X ^ (i + 1) : ℤ[X])) *
          ((∏ i ∈ Ico m (2 * (m + 1)), (1 + X ^ (i + 1) : ℤ[X])) - 1)) := by ring
    rw [this, dvd_neg]
    exact dvd_mul_of_dvd_right h1 _
  have hG : X ^ (m + 1) ∣ (∏ i ∈ Icc 1 m, (1 - X ^ (2 * i) : ℤ[X])) - Ev 0 (m + 1) := by
    have e : Ev 0 (m + 1) =
        (∏ i ∈ Icc 1 m, (1 - X ^ (2 * i) : ℤ[X])) * (1 - X ^ (2 * (m + 1))) := by
      unfold Ev
      rw [prod_Ico_succ_top (by omega), Finset.Ico_add_one_right_eq_Icc]
    rw [e]
    have : (∏ i ∈ Icc 1 m, (1 - X ^ (2 * i) : ℤ[X])) -
        (∏ i ∈ Icc 1 m, (1 - X ^ (2 * i) : ℤ[X])) * (1 - X ^ (2 * (m + 1))) =
        -((∏ i ∈ Icc 1 m, (1 - X ^ (2 * i) : ℤ[X])) * ((1 - X ^ (2 * (m + 1))) - 1)) := by
      ring
    rw [this, dvd_neg]
    exact dvd_mul_of_dvd_right (pow_cong_one (by omega)) _
  have hL : X ^ (m + 1) ∣ Ev 0 (m + 1) - L (m + 1) := by
    unfold L
    rw [sum_range_succ']
    have : Ev 0 (m + 1) - (∑ s ∈ range m,
        X ^ ((s + 1) * (2 * (m + 1) + 1)) * Ev (s + 1) (m + 1) * O (s + 1) +
        X ^ (0 * (2 * (m + 1) + 1)) * Ev 0 (m + 1) * O 0) =
        -(∑ s ∈ range m,
          X ^ ((s + 1) * (2 * (m + 1) + 1)) * Ev (s + 1) (m + 1) * O (s + 1)) := by
      simp [O]
    rw [this, dvd_neg]
    refine dvd_sum (fun s _ => ?_)
    rw [mul_assoc]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _
  have hS : X ^ (m + 1) ∣ S (m + 1) - ∑ x ∈ range (m + 1), X ^ (Tr x) := by
    unfold S
    rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ 2 * (m + 1) by omega), add_sub_cancel_left]
    exact dvd_sum (fun x hx => pow_dvd_pow _ (by simp at hx; have := le_Tr x; omega))
  have hR : X ^ (m + 1) ∣
      (∏ i ∈ Ico (m + 1) (2 * (m + 1)), (1 - X ^ (2 * (i + 1)) : ℤ[X])) - 1 :=
    prod_cong_one _ _ (fun i hi => pow_cong_one (by simp at hi; omega))
  rw [prod_mul_distrib]
  have h2 : X ^ (m + 1) ∣ (∏ i ∈ Icc 1 m, (1 - X ^ (2 * i) : ℤ[X])) - L (m + 1) := by
    have := dvd_add hG hL
    rwa [sub_add_sub_cancel] at this
  have step1 := dvd_mul_cong hF h2
  have hFL : (∏ i ∈ range (2 * (m + 1)), (1 + X ^ (i + 1) : ℤ[X])) * L (m + 1) =
      (∏ i ∈ Ico (m + 1) (2 * (m + 1)), (1 - X ^ (2 * (i + 1)) : ℤ[X])) * S (m + 1) := by
    rw [shanks, ← mul_assoc, euler]
  have step2 : X ^ (m + 1) ∣
      (∏ i ∈ Ico (m + 1) (2 * (m + 1)), (1 - X ^ (2 * (i + 1)) : ℤ[X])) * S (m + 1) -
        S (m + 1) := by
    have : (∏ i ∈ Ico (m + 1) (2 * (m + 1)), (1 - X ^ (2 * (i + 1)) : ℤ[X])) * S (m + 1) -
        S (m + 1) =
        ((∏ i ∈ Ico (m + 1) (2 * (m + 1)), (1 - X ^ (2 * (i + 1)) : ℤ[X])) - 1) * S (m + 1) := by
      ring
    rw [this]
    exact dvd_mul_of_dvd_left hR _
  have := dvd_add (dvd_add step1 step2) hS
  rw [hFL] at this
  convert this using 1
  ring

private def fTri (m : ℕ) : ℕ :=
  ((range (m + 1) ×ˢ (range (m + 1) ×ˢ range (m + 1))).filter
    (fun v => Tr v.1 + Tr v.2.1 + Tr v.2.2 = m)).card

private lemma coeff_E_cube (m : ℕ) :
    ((∏ i ∈ Icc 1 m, ((1 + X ^ i) * (1 - X ^ (2 * i)) : ℤ[X])) ^ 3).coeff m = (fTri m : ℤ) := by
  have hpsi : ((∑ x ∈ range (m + 1), X ^ (Tr x) : ℤ[X]) ^ 3).coeff m = (fTri m : ℤ) := by
    have e : (∑ x ∈ range (m + 1), X ^ (Tr x) : ℤ[X]) ^ 3 =
        ∑ v ∈ range (m + 1) ×ˢ (range (m + 1) ×ˢ range (m + 1)),
          X ^ (Tr v.1 + Tr v.2.1 + Tr v.2.2) := by
      rw [pow_three, sum_mul, sum_product]
      refine sum_congr rfl (fun a _ => ?_)
      rw [sum_mul_sum, sum_product, mul_sum]
      refine sum_congr rfl (fun b _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun c _ => ?_)
      ring
    rw [e, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [sum_boole]
    unfold fTri
    congr 2
    ext v
    simp [eq_comm]
  rw [← hpsi]
  have h := dvd_trans (gauss_cong m) (sub_dvd_pow_sub_pow _ _ 3)
  have := (X_pow_dvd_iff.mp h) m (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this

/- ### Section 2: Jacobi two-squares count for odd integers via GaussianInt -/

private def chi4 (d : ℕ) : ℤ :=
  if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> decide

private lemma chi4_one : chi4 1 = 1 := by decide

private lemma chi4_sq_of_odd {a : ℕ} (ha : a % 2 = 1) : chi4 a * chi4 a = 1 := by
  unfold chi4
  have h4 := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases h : a % 4 <;> first | omega | decide

private lemma chi4_add_two_mul {u v : ℕ} (hu : u % 2 = 1) :
    chi4 u * chi4 (u + 2 * v) = (-1 : ℤ) ^ v := by
  have h4 := Nat.mod_lt u (by decide : 0 < 4)
  have hv := Nat.mod_lt v (by decide : 0 < 2)
  have hm : (u + 2 * v) % 4 = (u % 4 + 2 * (v % 2)) % 4 := by omega
  have hpow : (-1 : ℤ) ^ v = if v % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [if_pos (by omega)]; simp [← two_mul, pow_mul]
    · rw [if_neg (by omega)]; simp [pow_add, pow_mul]
  rw [hpow]
  unfold chi4
  rw [hm]
  interval_cases h1 : u % 4 <;> interval_cases h2 : v % 2 <;> first | omega | decide

private def D4 (m : ℕ) : ℤ := ∑ d ∈ m.divisors, chi4 d

private lemma D4_one : D4 1 = 1 := by simp [D4, chi4]

private lemma D4_mul {m n : ℕ} (hcop : m.Coprime n) : D4 (m * n) = D4 m * D4 n := by
  unfold D4
  rw [sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro x hx y hy hxy
    simp only [mem_product, Nat.mem_divisors] at hx hy
    have hc14 : x.1.Coprime y.2 := (hcop.coprime_dvd_left hx.1.1).coprime_dvd_right hy.2.1
    have hc32 : y.1.Coprime x.2 := (hcop.coprime_dvd_left hy.1.1).coprime_dvd_right hx.2.1
    have h13 : x.1 ∣ y.1 := hc14.dvd_of_dvd_mul_right ⟨x.2, by linarith⟩
    have h31 : y.1 ∣ x.1 := hc32.dvd_of_dvd_mul_right ⟨y.2, by linarith⟩
    have heq1 : x.1 = y.1 := Nat.dvd_antisymm h13 h31
    have hx1 : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hx.1.2)
    have heq2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1 (by rw [heq1] at hxy ⊢; exact hxy)
    exact Prod.ext heq1 heq2
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have hd_m : Nat.gcd d m ∣ m := Nat.gcd_dvd_right d m
    have hd_n : Nat.gcd d n ∣ n := Nat.gcd_dvd_right d n
    have hmul : Nat.gcd d m * Nat.gcd d n = d := by
      have h1 : (Nat.gcd d m).Coprime (Nat.gcd d n) :=
        (hcop.coprime_dvd_left hd_m).coprime_dvd_right hd_n
      have hdvd1 : Nat.gcd d m * Nat.gcd d n ∣ d :=
        h1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
      have hdvd2 : d ∣ Nat.gcd d m * Nat.gcd d n := by
        rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
        exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_right d d) (dvd_mul_right d n))
          (Nat.dvd_gcd (dvd_mul_left d m) hd.1)
      exact Nat.dvd_antisymm hdvd1 hdvd2
    have hm0 : m ≠ 0 := fun hz => hd.2 (by rw [hz, zero_mul])
    have hn0 : n ≠ 0 := fun hz => hd.2 (by rw [hz, mul_zero])
    refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, hmul⟩
    simp only [mem_product, Nat.mem_divisors]
    exact ⟨⟨hd_m, hm0⟩, ⟨hd_n, hn0⟩⟩
  · intro p _; exact (chi4_mul p.1 p.2).symm

private lemma D4_prime_pow_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    D4 (p ^ k) = (k + 1 : ℤ) := by
  unfold D4
  rw [Nat.divisors_prime_pow hp, sum_map]
  have hchi : ∀ i : ℕ, chi4 (p ^ i) = 1 := by
    intro i
    induction i with
    | zero => simp [chi4]
    | succ i ih => rw [pow_succ, chi4_mul, ih, one_mul]; simp [chi4, hp4]
  simp [hchi]

private lemma D4_prime_pow_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (k : ℕ) :
    D4 (p ^ k) = if Even k then 1 else 0 := by
  unfold D4
  rw [Nat.divisors_prime_pow hp, sum_map]
  have hchi : ∀ i : ℕ, chi4 (p ^ i) = (-1 : ℤ) ^ i := by
    intro i
    induction i with
    | zero => simp [chi4]
    | succ i ih => rw [pow_succ, chi4_mul, ih, pow_succ]; simp [chi4, hp4]
  simp only [Function.Embedding.coeFn_mk, hchi]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hne : ¬ Even (j + j + 1) := by intro ⟨t, ht⟩; omega
      have hev : Even (j + j) := ⟨j, rfl⟩
      rw [if_pos hev, if_neg hne, show j + j = 2 * j by omega, pow_add, pow_mul]
      norm_num
    · have hne : ¬ Even (2 * j + 1) := by intro ⟨t, ht⟩; omega
      have hev : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      rw [if_neg hne, if_pos hev, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]
      norm_num

/-- Canonical representative in `GaussianInt` with `re > |im|`. -/
private def isCanon (z : GaussianInt) : Prop :=
  0 < z.re ∧ |z.im| < z.re

private lemma norm_gaussian (z : GaussianInt) :
    Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm, sq]

private lemma norm_eq_one_iff_isUnit (z : GaussianInt) :
    Zsqrtd.norm z = 1 ↔ IsUnit z := by
  rw [← Zsqrtd.norm_eq_one_iff]
  have hnn := GaussianInt.norm_nonneg z
  omega

private lemma isUnit_gaussian_iff (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  rw [← norm_eq_one_iff_isUnit, norm_gaussian]
  constructor
  · intro h
    have h1 : u.re ^ 2 ≤ 1 := by nlinarith
    have h2 : u.im ^ 2 ≤ 1 := by nlinarith
    have hr : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
      have : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hi : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
      have : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi
    · nlinarith
    · right; left; ext <;> simp [hr, hi]
    · nlinarith
    · right; right; right; ext <;> simp [hr, hi]
    · nlinarith
    · right; right; left; ext <;> simp [hr, hi]
    · nlinarith
    · left; ext <;> simp [hr, hi]
    · nlinarith
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

private lemma canon_unique {z₁ z₂ : GaussianInt} (h₁ : isCanon z₁) (h₂ : isCanon z₂)
    (hass : Associated z₁ z₂) : z₁ = z₂ := by
  obtain ⟨u, hu⟩ := hass
  have hunit := (isUnit_gaussian_iff u.val).mp u.isUnit
  have heq : z₂ = z₁ * u.val := hu.symm
  rcases h₁ with ⟨hr1, hi1⟩
  rcases h₂ with ⟨hr2, hi2⟩
  rcases hunit with h | h | h | h
  · rw [heq, h, mul_one]
  · rw [heq, h, mul_neg_one] at hr2
    simp at hr2; omega
  · have hre : z₂.re = -z₁.im := by rw [heq, h]; simp
    have him : z₂.im = z₁.re := by rw [heq, h]; simp
    rw [hre] at hr2
    rw [hre, him] at hi2
    have := abs_lt.mp hi1
    have := abs_lt.mp hi2
    omega
  · have hre : z₂.re = z₁.im := by rw [heq, h]; simp
    have him : z₂.im = -z₁.re := by rw [heq, h]; simp
    rw [hre] at hr2
    rw [hre, him] at hi2
    have := abs_lt.mp hi1
    have := abs_lt.mp hi2
    omega

private lemma exists_canon_associated {z : GaussianInt} {m : ℕ}
    (hodd : m % 2 = 1) (hnorm : Zsqrtd.norm z = (m : ℤ)) :
    ∃ z' : GaussianInt, isCanon z' ∧ Associated z z' := by
  rw [norm_gaussian] at hnorm
  have hne : |z.re| ≠ |z.im| := by
    intro heq
    have hsq : z.re ^ 2 = z.im ^ 2 := by
      have := congrArg (fun t : ℤ => t ^ 2) heq
      simpa [sq_abs] using this
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases him : 0 < z.im
    · refine ⟨z * ⟨0, -1⟩, ?_, ?_⟩
      · constructor <;> simp
        · exact him
        · simpa [abs_of_pos him] using hlt
      · exact ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp, by ext <;> simp⟩, rfl⟩
    · have him' : z.im < 0 := by
        have : z.im ≠ 0 := by intro hz; rw [hz, abs_zero] at hlt; linarith [abs_nonneg z.re]
        omega
      refine ⟨z * ⟨0, 1⟩, ?_, ?_⟩
      · constructor <;> simp
        · omega
        · simpa [abs_of_neg him'] using hlt
      · exact ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩, rfl⟩
  · by_cases hre : 0 < z.re
    · exact ⟨z, ⟨hre, by simpa [abs_of_pos hre] using hgt⟩, Associated.refl z⟩
    · have hre' : z.re < 0 := by
        have : z.re ≠ 0 := by intro hz; rw [hz, abs_zero] at hgt; linarith [abs_nonneg z.im]
        omega
      refine ⟨z * (-1), ?_, ?_⟩
      · constructor <;> simp
        · omega
        · simpa [abs_of_neg hre'] using hgt
      · exact ⟨⟨-1, -1, by ext <;> simp, by ext <;> simp⟩, rfl⟩

private def normFinset (m : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (1 : ℤ) m ×ˢ Icc (-(m : ℤ)) m).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m ∧ |p.2| < p.1)

private lemma mem_normFinset {m : ℕ} {p : ℤ × ℤ} :
    p ∈ normFinset m ↔ p.1 ^ 2 + p.2 ^ 2 = m ∧ |p.2| < p.1 := by
  unfold normFinset
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · intro h; exact h.2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h1, h2⟩
    · have := abs_nonneg p.2; omega
    · have : 1 ≤ p.1 := by have := abs_nonneg p.2; omega
      nlinarith
    · have := abs_lt.mp h2
      have : 1 ≤ p.1 := by have := abs_nonneg p.2; omega
      nlinarith
    · have := abs_lt.mp h2
      have : 1 ≤ p.1 := by have := abs_nonneg p.2; omega
      nlinarith

private lemma mem_normFinset_iff_canon {m : ℕ} {p : ℤ × ℤ} :
    p ∈ normFinset m ↔ Zsqrtd.norm (⟨p.1, p.2⟩ : GaussianInt) = m ∧ isCanon ⟨p.1, p.2⟩ := by
  rw [mem_normFinset, norm_gaussian]
  unfold isCanon
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by have := abs_nonneg p.2; omega, h2⟩
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

private def r2 (m : ℕ) : ℕ := (normFinset m).card

private lemma r2_one : r2 1 = 1 := by
  have : normFinset 1 = {(1, 0)} := by
    ext ⟨x, y⟩
    rw [mem_normFinset, mem_singleton, Prod.mk.injEq]
    dsimp only
    constructor
    · rintro ⟨h1, h2⟩
      have hpos : 0 < x := by have := abs_nonneg y; omega
      have h1' : x ^ 2 + y ^ 2 = 1 := by simpa using h1
      have hx : x = 1 := by nlinarith
      subst hx
      have hy : y = 0 := by nlinarith
      exact ⟨rfl, hy⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  simp [r2, this]

private lemma norm_dvd_of_dvd {a b : GaussianInt} (h : a ∣ b) :
    (Zsqrtd.norm a).natAbs ∣ (Zsqrtd.norm b).natAbs := by
  rcases h with ⟨c, rfl⟩
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

private lemma norm_natCast (n : ℕ) : Zsqrtd.norm (n : GaussianInt) = (n : ℤ) ^ 2 := by
  simp [Zsqrtd.norm, sq]

private lemma associated_cancel_left {a b c : GaussianInt} (ha : a ≠ 0)
    (h : Associated (a * b) (a * c)) : Associated b c := by
  rcases h with ⟨u, hu⟩
  exact ⟨u, mul_left_cancel₀ ha (by rw [← mul_assoc]; exact hu)⟩

private lemma associated_of_dvd_of_norm_eq {a b : GaussianInt} (h : a ∣ b)
    (hn : Zsqrtd.norm a = Zsqrtd.norm b) (hb : b ≠ 0) : Associated a b := by
  rcases h with ⟨c, rfl⟩
  have ha0 : Zsqrtd.norm a ≠ 0 := by
    intro hz
    have : a = 0 := by
      rw [norm_gaussian] at hz
      ext <;> simp <;> nlinarith
    exact hb (by simp [this])
  rw [Zsqrtd.norm_mul] at hn
  have hc1 : Zsqrtd.norm c = 1 := by
    have : Zsqrtd.norm a * 1 = Zsqrtd.norm a * Zsqrtd.norm c := by linarith
    exact (mul_left_cancel₀ ha0 this).symm
  have huc : IsUnit c := (norm_eq_one_iff_isUnit c).mp hc1
  exact ⟨huc.unit, rfl⟩

private lemma isCoprime_of_norm_coprime {a b : GaussianInt}
    (h : (Zsqrtd.norm a).natAbs.Coprime (Zsqrtd.norm b).natAbs) : IsCoprime a b := by
  have hd : IsUnit (EuclideanDomain.gcd a b) := by
    rw [← norm_eq_one_iff_isUnit]
    have h1 : (Zsqrtd.norm (EuclideanDomain.gcd a b)).natAbs ∣ (Zsqrtd.norm a).natAbs :=
      norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left a b)
    have h2 : (Zsqrtd.norm (EuclideanDomain.gcd a b)).natAbs ∣ (Zsqrtd.norm b).natAbs :=
      norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right a b)
    have h3 : (Zsqrtd.norm (EuclideanDomain.gcd a b)).natAbs ∣ 1 := by
      have := Nat.dvd_gcd h1 h2; rwa [h.gcd_eq_one] at this
    have hnn := GaussianInt.norm_nonneg (EuclideanDomain.gcd a b)
    have h1eq := Nat.eq_one_of_dvd_one h3
    omega
  obtain ⟨u, hu⟩ := hd
  refine ⟨EuclideanDomain.gcdA a b * ↑u⁻¹, EuclideanDomain.gcdB a b * ↑u⁻¹, ?_⟩
  calc (EuclideanDomain.gcdA a b * ↑u⁻¹) * a + (EuclideanDomain.gcdB a b * ↑u⁻¹) * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * ↑u⁻¹ := by ring
    _ = EuclideanDomain.gcd a b * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = (u : GaussianInt) * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

private lemma r2_mul {m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) (hcop : m.Coprime n) :
    r2 (m * n) = r2 m * r2 n := by
  have hmn : (m * n) % 2 = 1 := by rw [Nat.mul_mod, hm, hn]
  unfold r2
  rw [← Finset.card_product]
  symm
  let toG : ℤ × ℤ → GaussianInt := fun p => ⟨p.1, p.2⟩
  have hcan : ∀ p : (ℤ × ℤ) × (ℤ × ℤ),
      p ∈ normFinset m ×ˢ normFinset n →
      ∃ z' : GaussianInt, isCanon z' ∧ Associated (toG p.1 * toG p.2) z' := by
    intro p hp
    rw [mem_product, mem_normFinset_iff_canon, mem_normFinset_iff_canon] at hp
    refine exists_canon_associated hmn ?_
    rw [Zsqrtd.norm_mul, hp.1.1, hp.2.1, Nat.cast_mul]
  let f : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun p =>
    if h : p ∈ normFinset m ×ˢ normFinset n then
      let z' := Classical.choose (hcan p h)
      (z'.re, z'.im)
    else (0, 0)
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro p hp
    simp only [f, dif_pos hp]
    set z' := Classical.choose (hcan p hp)
    have hz' := Classical.choose_spec (hcan p hp)
    rw [mem_normFinset_iff_canon]
    have hnorm : Zsqrtd.norm z' = ((m * n : ℕ) : ℤ) := by
      rw [mem_product, mem_normFinset_iff_canon, mem_normFinset_iff_canon] at hp
      obtain ⟨u, hu⟩ := hz'.2
      have h1 : Zsqrtd.norm z' = Zsqrtd.norm (toG p.1 * toG p.2 * u.val) := by rw [hu]
      rw [h1, Zsqrtd.norm_mul, Zsqrtd.norm_mul, (norm_eq_one_iff_isUnit u.val).mpr u.isUnit,
        mul_one, hp.1.1, hp.2.1, Nat.cast_mul]
    exact ⟨hnorm, hz'.1⟩
  · intro p1 hp1 p2 hp2 hfeq
    simp only [f, dif_pos hp1, dif_pos hp2] at hfeq
    set z1 := Classical.choose (hcan p1 hp1)
    set z2 := Classical.choose (hcan p2 hp2)
    have hz1 := Classical.choose_spec (hcan p1 hp1)
    have hz2 := Classical.choose_spec (hcan p2 hp2)
    have hzeq : z1 = z2 := by
      ext
      · exact congrArg Prod.fst hfeq
      · exact congrArg Prod.snd hfeq
    have hass : Associated (toG p1.1 * toG p1.2) (toG p2.1 * toG p2.2) := by
      have h2' : Associated z1 (toG p2.1 * toG p2.2) := by rw [hzeq]; exact hz2.2.symm
      exact hz1.2.trans h2'
    rw [mem_product, mem_normFinset_iff_canon, mem_normFinset_iff_canon] at hp1 hp2
    have hcop12 : IsCoprime (toG p1.1) (toG p2.2) := by
      apply isCoprime_of_norm_coprime
      rw [show Zsqrtd.norm (toG p1.1) = m from hp1.1.1,
          show Zsqrtd.norm (toG p2.2) = n from hp2.2.1]
      simpa using hcop
    have hdvd1 : toG p1.1 ∣ toG p2.1 :=
      hcop12.dvd_of_dvd_mul_right ((dvd_mul_right (toG p1.1) (toG p1.2)).trans hass.dvd)
    have hp21_ne : toG p2.1 ≠ 0 := by
      intro hz; have hnm : Zsqrtd.norm (toG p2.1) = m := hp2.1.1
      rw [hz] at hnm; simp at hnm; omega
    have hass1 : Associated (toG p1.1) (toG p2.1) :=
      associated_of_dvd_of_norm_eq hdvd1 (by exact hp1.1.1.trans hp2.1.1.symm) hp21_ne
    have heq1 : toG p1.1 = toG p2.1 := canon_unique hp1.1.2 hp2.1.2 hass1
    have hp11_ne : toG p1.1 ≠ 0 := by rw [heq1]; exact hp21_ne
    have hass2 : Associated (toG p1.2) (toG p2.2) := by
      rw [heq1] at hass
      exact associated_cancel_left hp21_ne hass
    have heq2 : toG p1.2 = toG p2.2 := canon_unique hp1.2.2 hp2.2.2 hass2
    exact Prod.ext (Prod.ext (congrArg Zsqrtd.re heq1) (congrArg Zsqrtd.im heq1))
      (Prod.ext (congrArg Zsqrtd.re heq2) (congrArg Zsqrtd.im heq2))
  · intro q hq
    rw [mem_normFinset_iff_canon] at hq
    set z : GaussianInt := ⟨q.1, q.2⟩
    set u := EuclideanDomain.gcd z (m : GaussianInt)
    set v := EuclideanDomain.gcd z (n : GaussianInt)
    have hcopMN : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
      apply isCoprime_of_norm_coprime
      rw [norm_natCast, norm_natCast]
      simpa [Int.natAbs_pow] using hcop.pow 2 2
    have hcopUV : IsCoprime u v := by
      rcases hcopMN with ⟨s, t, hst⟩
      rcases EuclideanDomain.gcd_dvd_right z (m : GaussianInt) with ⟨s', hs'⟩
      rcases EuclideanDomain.gcd_dvd_right z (n : GaussianInt) with ⟨t', ht'⟩
      refine ⟨s * s', t * t', ?_⟩
      calc s * s' * u + t * t' * v = s * (u * s') + t * (v * t') := by ring
        _ = s * (m : GaussianInt) + t * (n : GaussianInt) := by rw [← hs', ← ht']
        _ = 1 := hst
    have huv_dvd : u * v ∣ z :=
      hcopUV.mul_dvd (EuclideanDomain.gcd_dvd_left z _) (EuclideanDomain.gcd_dvd_left z _)
    have hz_dvd_mn : z ∣ (m : GaussianInt) * (n : GaussianInt) := by
      refine ⟨star z, ?_⟩
      have hmul : z * star z = ((Zsqrtd.norm z : ℤ) : GaussianInt) := by
        ext <;> simp [Zsqrtd.norm, mul_comm]
      rw [hmul, hq.1]
      simp [Nat.cast_mul]
    have hzu_dvd_v : z ∣ u * v := by
      obtain ⟨z', hz'⟩ := EuclideanDomain.gcd_dvd_left z (m : GaussianInt)
      obtain ⟨m', hm'⟩ := EuclideanDomain.gcd_dvd_right z (m : GaussianInt)
      change (m : GaussianInt) = u * m' at hm'
      have hu0 : u ≠ 0 := by
        intro hz
        have h1 : (m : GaussianInt) = 0 := by rw [hm', hz, zero_mul]
        have := congrArg Zsqrtd.re h1; simp at this; omega
      have hcop_zm : IsCoprime z' m' := by
        have h1 : u = z * EuclideanDomain.gcdA z (m : GaussianInt) +
            (m : GaussianInt) * EuclideanDomain.gcdB z (m : GaussianInt) :=
          EuclideanDomain.gcd_eq_gcd_ab z (m : GaussianInt)
        refine ⟨EuclideanDomain.gcdA z (m : GaussianInt),
          EuclideanDomain.gcdB z (m : GaussianInt), ?_⟩
        apply mul_left_cancel₀ hu0
        calc u * (EuclideanDomain.gcdA z (m : GaussianInt) * z' +
              EuclideanDomain.gcdB z (m : GaussianInt) * m')
            = (u * z') * EuclideanDomain.gcdA z (m : GaussianInt) +
              (u * m') * EuclideanDomain.gcdB z (m : GaussianInt) := by ring
          _ = z * EuclideanDomain.gcdA z (m : GaussianInt) +
              (m : GaussianInt) * EuclideanDomain.gcdB z (m : GaussianInt) := by rw [← hz', ← hm']
          _ = u := h1.symm
          _ = u * 1 := (mul_one u).symm
      have hz'_dvd_n : z' ∣ (n : GaussianInt) := by
        have : z' ∣ m' * (n : GaussianInt) := by
          rcases hz_dvd_mn with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          apply mul_left_cancel₀ hu0
          calc u * (m' * n) = (u * m') * n := by ring
            _ = (m : GaussianInt) * n := by rw [← hm']
            _ = z * t := ht
            _ = u * (z' * t) := by rw [hz']; ring
        exact hcop_zm.dvd_of_dvd_mul_left this
      have hz'_dvd_v : z' ∣ v := EuclideanDomain.dvd_gcd ⟨u, by rw [hz', mul_comm]⟩ hz'_dvd_n
      rw [hz']
      exact mul_dvd_mul_left u hz'_dvd_v
    have hass_z : Associated (u * v) z := associated_of_dvd_dvd huv_dvd hzu_dvd_v
    have hnorm_uv : (Zsqrtd.norm u).natAbs * (Zsqrtd.norm v).natAbs = m * n := by
      obtain ⟨w, hw⟩ := hass_z
      have h1 : Zsqrtd.norm z = Zsqrtd.norm u * Zsqrtd.norm v := by
        rw [← hw, Zsqrtd.norm_mul, Zsqrtd.norm_mul,
          (norm_eq_one_iff_isUnit w.val).mpr w.isUnit, mul_one]
      have h2 := congrArg Int.natAbs h1
      rw [hq.1, Int.natAbs_mul] at h2
      have hmn_abs : ((m * n : ℕ) : ℤ).natAbs = m * n := by exact_mod_cast Int.natAbs_natCast (m * n)
      exact h2.symm.trans hmn_abs
    have hu_dvd_m : (Zsqrtd.norm u).natAbs ∣ m := by
      have h1 : (Zsqrtd.norm u).natAbs ∣ m * n := ⟨(Zsqrtd.norm v).natAbs, hnorm_uv.symm⟩
      have h2 : (Zsqrtd.norm u).natAbs ∣ m ^ 2 := by
        have := norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (m : GaussianInt))
        rw [norm_natCast] at this
        simpa [Int.natAbs_pow] using this
      have h3 : (Zsqrtd.norm u).natAbs ∣ Nat.gcd (m * n) (m ^ 2) := Nat.dvd_gcd h1 h2
      have h4 : Nat.gcd (m * n) (m ^ 2) = m := by
        rw [sq, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
      rwa [h4] at h3
    have hv_dvd_n : (Zsqrtd.norm v).natAbs ∣ n := by
      have h1 : (Zsqrtd.norm v).natAbs ∣ n * m := ⟨(Zsqrtd.norm u).natAbs, by linarith⟩
      have h2 : (Zsqrtd.norm v).natAbs ∣ n ^ 2 := by
        have := norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (n : GaussianInt))
        rw [norm_natCast] at this
        simpa [Int.natAbs_pow] using this
      have h3 : (Zsqrtd.norm v).natAbs ∣ Nat.gcd (n * m) (n ^ 2) := Nat.dvd_gcd h1 h2
      have h4 : Nat.gcd (n * m) (n ^ 2) = n := by
        rw [sq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      rwa [h4] at h3
    have hnu : Zsqrtd.norm u = m := by
      have hm_pos : 0 < m := by omega
      have hn_pos : 0 < n := by omega
      have hle1 : (Zsqrtd.norm u).natAbs ≤ m := Nat.le_of_dvd hm_pos hu_dvd_m
      have hle2 : (Zsqrtd.norm v).natAbs ≤ n := Nat.le_of_dvd hn_pos hv_dvd_n
      have heq : (Zsqrtd.norm u).natAbs = m := by
        by_contra hne
        have hlt : (Zsqrtd.norm u).natAbs < m := lt_of_le_of_ne hle1 hne
        have h1 := Nat.mul_le_mul_left (Zsqrtd.norm u).natAbs hle2
        have h2 := Nat.mul_lt_mul_of_pos_right hlt hn_pos
        omega
      have hnn := GaussianInt.norm_nonneg u
      omega
    have hnv : Zsqrtd.norm v = n := by
      have hm_pos : 0 < m := by omega
      have hn_pos : 0 < n := by omega
      have hle1 : (Zsqrtd.norm u).natAbs ≤ m := Nat.le_of_dvd hm_pos hu_dvd_m
      have hle2 : (Zsqrtd.norm v).natAbs ≤ n := Nat.le_of_dvd hn_pos hv_dvd_n
      have heq : (Zsqrtd.norm v).natAbs = n := by
        by_contra hne
        have hlt : (Zsqrtd.norm v).natAbs < n := lt_of_le_of_ne hle2 hne
        have h1 := Nat.mul_le_mul_right (Zsqrtd.norm v).natAbs hle1
        have h2 := Nat.mul_lt_mul_of_pos_left hlt hm_pos
        omega
      have hnn := GaussianInt.norm_nonneg v
      omega
    obtain ⟨u', hu'c, hu'a⟩ := exists_canon_associated hm hnu
    obtain ⟨v', hv'c, hv'a⟩ := exists_canon_associated hn hnv
    have hnu' : Zsqrtd.norm u' = m := by
      obtain ⟨w, hw⟩ := hu'a
      rw [← hw, Zsqrtd.norm_mul, (norm_eq_one_iff_isUnit w.val).mpr w.isUnit, mul_one, hnu]
    have hnv' : Zsqrtd.norm v' = n := by
      obtain ⟨w, hw⟩ := hv'a
      rw [← hw, Zsqrtd.norm_mul, (norm_eq_one_iff_isUnit w.val).mpr w.isUnit, mul_one, hnv]
    refine ⟨((u'.re, u'.im), (v'.re, v'.im)), ?_, ?_⟩
    · rw [mem_product, mem_normFinset_iff_canon, mem_normFinset_iff_canon]
      exact ⟨⟨hnu', hu'c⟩, ⟨hnv', hv'c⟩⟩
    · have hmem : ((u'.re, u'.im), (v'.re, v'.im)) ∈ normFinset m ×ˢ normFinset n := by
        rw [mem_product, mem_normFinset_iff_canon, mem_normFinset_iff_canon]
        exact ⟨⟨hnu', hu'c⟩, ⟨hnv', hv'c⟩⟩
      simp only [f, dif_pos hmem]
      set z' := Classical.choose (hcan ((u'.re, u'.im), (v'.re, v'.im)) hmem)
      have hz' := Classical.choose_spec (hcan ((u'.re, u'.im), (v'.re, v'.im)) hmem)
      have hass' : Associated z' z := by
        have h1 : Associated (toG (u'.re, u'.im) * toG (v'.re, v'.im)) (u * v) :=
          Associated.mul_mul hu'a.symm hv'a.symm
        exact hz'.2.symm.trans (h1.trans hass_z)
      have hzeq : z' = z := canon_unique hz'.1 hq.2 hass'
      rw [hzeq]

private lemma r2_prime_pow_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (k : ℕ) :
    (r2 (p ^ k) : ℤ) = if Even k then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpi : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp4
  have hrec : ∀ n : ℕ, r2 (p ^ (n + 2)) = r2 (p ^ n) := by
    intro n
    unfold r2
    refine Finset.card_bij (fun q _ => (q.1 / (p : ℤ), q.2 / (p : ℤ))) ?_ ?_ ?_
    · intro q hq
      rw [mem_normFinset_iff_canon] at hq
      set z : GaussianInt := ⟨q.1, q.2⟩
      have hdvd_mul : (p : GaussianInt) ∣ z * star z := by
        have hmul : z * star z = ((Zsqrtd.norm z : ℤ) : GaussianInt) := by
          ext <;> simp [Zsqrtd.norm, mul_comm]
        rw [hmul, hq.1]
        exact ⟨((p ^ (n + 1) : ℕ) : GaussianInt), by push_cast; ring⟩
      have hdvd_z : (p : GaussianInt) ∣ z := by
        rcases hpi.dvd_or_dvd hdvd_mul with h1 | h2
        · exact h1
        · rcases h2 with ⟨w, hw⟩
          refine ⟨star w, ?_⟩
          have := congrArg star hw
          simpa using this
      rcases hdvd_z with ⟨w, hw⟩
      have hq1 : q.1 = (p : ℤ) * w.re := by simpa using congrArg Zsqrtd.re hw
      have hq2 : q.2 = (p : ℤ) * w.im := by simpa using congrArg Zsqrtd.im hw
      have hd1 : q.1 / (p : ℤ) = w.re := by rw [hq1, Int.mul_ediv_cancel_left _ (by omega)]
      have hd2 : q.2 / (p : ℤ) = w.im := by rw [hq2, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hd1, hd2, mem_normFinset_iff_canon]
      have hnw : Zsqrtd.norm w = (p ^ n : ℕ) := by
        have h1 := hq.1
        rw [show z = (p : GaussianInt) * w from hw, Zsqrtd.norm_mul, norm_natCast] at h1
        have hp2 : (p : ℤ) ^ 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ hp2
        push_cast at h1 ⊢
        calc (p : ℤ) ^ 2 * Zsqrtd.norm w = (p : ℤ) ^ (n + 2) := h1
          _ = (p : ℤ) ^ 2 * (p : ℤ) ^ n := by ring
      refine ⟨hnw, ?_, ?_⟩
      · have h1 : 0 < q.1 := hq.2.1
        rw [hq1] at h1; nlinarith
      · have h2 : |q.2| < q.1 := hq.2.2
        rw [hq1, hq2, abs_mul, abs_of_pos hppos] at h2; nlinarith
    · intro q1 hq1 q2 hq2 hdiv
      have hdiv_z : ∀ q ∈ normFinset (p ^ (n + 2)), (p : ℤ) ∣ q.1 ∧ (p : ℤ) ∣ q.2 := by
        intro q hq
        rw [mem_normFinset_iff_canon] at hq
        set z : GaussianInt := ⟨q.1, q.2⟩
        have hdvd_mul : (p : GaussianInt) ∣ z * star z := by
          have hmul : z * star z = ((Zsqrtd.norm z : ℤ) : GaussianInt) := by
            ext <;> simp [Zsqrtd.norm, mul_comm]
          rw [hmul, hq.1]
          exact ⟨((p ^ (n + 1) : ℕ) : GaussianInt), by push_cast; ring⟩
        have hdvd_z : (p : GaussianInt) ∣ z := by
          rcases hpi.dvd_or_dvd hdvd_mul with h1 | h2
          · exact h1
          · rcases h2 with ⟨w, hw⟩; exact ⟨star w, by simpa using congrArg star hw⟩
        rcases hdvd_z with ⟨w, hw⟩
        exact ⟨⟨w.re, by simpa using congrArg Zsqrtd.re hw⟩,
               ⟨w.im, by simpa using congrArg Zsqrtd.im hw⟩⟩
      obtain ⟨hd11, hd12⟩ := hdiv_z q1 hq1
      obtain ⟨hd21, hd22⟩ := hdiv_z q2 hq2
      have hfst : q1.1 / (p : ℤ) = q2.1 / (p : ℤ) := congrArg Prod.fst hdiv
      have hsnd : q1.2 / (p : ℤ) = q2.2 / (p : ℤ) := congrArg Prod.snd hdiv
      exact Prod.ext
        (by rw [← Int.mul_ediv_cancel' hd11, ← Int.mul_ediv_cancel' hd21, hfst])
        (by rw [← Int.mul_ediv_cancel' hd12, ← Int.mul_ediv_cancel' hd22, hsnd])
    · intro w hw
      rw [mem_normFinset] at hw
      refine ⟨((p : ℤ) * w.1, (p : ℤ) * w.2), ?_, ?_⟩
      · rw [mem_normFinset]
        dsimp only
        refine ⟨?_, ?_⟩
        · push_cast
          calc ((p : ℤ) * w.1) ^ 2 + ((p : ℤ) * w.2) ^ 2 = (p : ℤ) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
            _ = (p : ℤ) ^ 2 * (p : ℤ) ^ n := by rw [hw.1]; push_cast; rfl
            _ = (p : ℤ) ^ (n + 2) := by ring
        · rw [abs_mul, abs_of_pos hppos]; nlinarith [hw.2]
      · exact Prod.ext (Int.mul_ediv_cancel_left _ (by omega))
          (Int.mul_ediv_cancel_left _ (by omega))
  have hr1 : r2 p = 0 := by
    unfold r2
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rw [mem_normFinset] at hq
    have h1 : (q.1 ^ 2 + q.2 ^ 2) % 4 = (p : ℤ) % 4 := by rw [hq.1]
    have h2 : (q.1 ^ 2) % 4 = 0 ∨ (q.1 ^ 2) % 4 = 1 := by
      have := Int.emod_nonneg q.1 (by omega : (4 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos q.1 (by omega : (0 : ℤ) < 4)
      have hm : (q.1 ^ 2) % 4 = ((q.1 % 4) ^ 2) % 4 := by
        rw [sq, sq, Int.mul_emod]
      rw [hm]; interval_cases (q.1 % 4) <;> decide
    have h3 : (q.2 ^ 2) % 4 = 0 ∨ (q.2 ^ 2) % 4 = 1 := by
      have := Int.emod_nonneg q.2 (by omega : (4 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos q.2 (by omega : (0 : ℤ) < 4)
      have hm : (q.2 ^ 2) % 4 = ((q.2 % 4) ^ 2) % 4 := by
        rw [sq, sq, Int.mul_emod]
      rw [hm]; interval_cases (q.2 % 4) <;> decide
    omega
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [r2_one]
    | 1 => simp [hr1]
    | n + 2 =>
      rw [hrec n, ih n (by omega)]
      have : Even (n + 2) ↔ Even n := by
        constructor
        · rintro ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
        · rintro ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      simp [this]

private lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hn : Zsqrtd.norm π = p) : Prime π := by
  rw [← irreducible_iff_prime]
  constructor
  · intro hu
    have := (norm_eq_one_iff_isUnit π).mpr hu
    have := hp.two_le; omega
  · intro a b hab
    have hmul : (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs = p := by
      have := congrArg (fun z => (Zsqrtd.norm z).natAbs) hab
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, hn] at this
      simpa using this.symm
    rcases hp.eq_one_or_self_of_dvd (Zsqrtd.norm a).natAbs ⟨_, hmul.symm⟩ with ha | ha
    · left; rw [← norm_eq_one_iff_isUnit]; have := GaussianInt.norm_nonneg a; omega
    · right
      have hb : (Zsqrtd.norm b).natAbs = 1 := by
        have := hp.pos; nlinarith
      rw [← norm_eq_one_iff_isUnit]; have := GaussianInt.norm_nonneg b; omega

private lemma r2_prime_pow_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    (r2 (p ^ k) : ℤ) = (k + 1 : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨a, b⟩
  let πb : GaussianInt := star π
  have hnπ : Zsqrtd.norm π = p := by
    rw [norm_gaussian]; simp [π]; exact_mod_cast hab
  have hnπb : Zsqrtd.norm πb = p := by
    rw [norm_gaussian]; simp [πb, π]; exact_mod_cast hab
  have hpπ : Prime π := prime_of_norm_prime hp hnπ
  have hpπb : Prime πb := prime_of_norm_prime hp hnπb
  have hnot_ass : ¬ Associated π πb := by
    rintro ⟨u, hu⟩
    have hunit := (isUnit_gaussian_iff u.val).mp u.isUnit
    have hmul : π * u.val = πb := hu
    rcases hunit with h | h | h | h
    · have him : (b : ℤ) = -(b : ℤ) := by simpa [π, πb, h] using congrArg Zsqrtd.im hmul
      have hb0 : b = 0 := by omega
      rw [hb0] at hab; simp at hab
      exact hp.not_isSquare ⟨a, by linarith [sq a]⟩
    · have hre : -(a : ℤ) = (a : ℤ) := by simpa [π, πb, h] using congrArg Zsqrtd.re hmul
      have ha0 : a = 0 := by omega
      rw [ha0] at hab; simp at hab
      exact hp.not_isSquare ⟨b, by linarith [sq b]⟩
    · have hre : -(b : ℤ) = (a : ℤ) := by simpa [π, πb, h] using congrArg Zsqrtd.re hmul
      have : a = 0 ∧ b = 0 := by omega
      rw [this.1, this.2] at hab; simp at hab; exact hp.ne_zero hab.symm
    · have hre : (b : ℤ) = (a : ℤ) := by simpa [π, πb, h] using congrArg Zsqrtd.re hmul
      have heq : a = b := by omega
      rw [heq] at hab
      have h2 : p % 2 = 0 := by omega
      omega
  have hnorm_pow : ∀ (z : GaussianInt) (t : ℕ), Zsqrtd.norm (z ^ t) = (Zsqrtd.norm z) ^ t := by
    intro z t
    induction t with
    | zero => simp [Zsqrtd.norm]
    | succ t ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]
  have hprod : π * πb = (p : GaussianInt) := by
    ext
    · simp [π, πb]; rw [← sq, ← sq]; exact_mod_cast hab
    · simp [π, πb]; ring
  have hodd : (p ^ k) % 2 = 1 := by
    have : p % 2 = 1 := by omega
    rw [Nat.pow_mod, this]; simp
  have hcan : ∀ j ∈ range (k + 1),
      ∃ z' : GaussianInt, isCanon z' ∧ Associated (π ^ j * πb ^ (k - j)) z' := by
    intro j hj
    refine exists_canon_associated hodd ?_
    rw [Zsqrtd.norm_mul, hnorm_pow, hnorm_pow, hnπ, hnπb, ← pow_add,
      Nat.add_sub_of_le (by simp at hj; omega)]
    norm_cast
  have hfactor : ∀ (n : ℕ) (z : GaussianInt), Zsqrtd.norm z = (p ^ n : ℕ) →
      ∃ j ≤ n, Associated z (π ^ j * πb ^ (n - j)) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      refine ⟨0, le_rfl, ?_⟩
      simp only [pow_zero, mul_one, Nat.sub_zero]
      have hu : IsUnit z := (norm_eq_one_iff_isUnit z).mp (by simpa using hz)
      exact ⟨hu.unit⁻¹, by simp⟩
    | succ n ih =>
      intro z hz
      have hdvd : π ∣ z * star z := by
        have hmul : z * star z = ((Zsqrtd.norm z : ℤ) : GaussianInt) := by
          ext <;> simp [Zsqrtd.norm, mul_comm]
        rw [hmul, hz]
        have hcast : (((p ^ (n + 1) : ℕ) : ℤ) : GaussianInt) =
            (p : GaussianInt) * ((p ^ n : ℕ) : GaussianInt) := by
          push_cast; rw [pow_succ']
        rw [hcast, ← hprod]
        exact ⟨πb * ((p ^ n : ℕ) : GaussianInt), by ring⟩
      rcases hpπ.dvd_or_dvd hdvd with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hnw : Zsqrtd.norm w = (p ^ n : ℕ) := by
          have h1 := hz
          rw [hw, Zsqrtd.norm_mul, hnπ] at h1
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          apply mul_left_cancel₀ hp0
          push_cast at h1 ⊢
          calc (p : ℤ) * Zsqrtd.norm w = (p : ℤ) ^ (n + 1) := h1
            _ = (p : ℤ) * (p : ℤ) ^ n := by ring
        obtain ⟨j, hj, hass⟩ := ih w hnw
        refine ⟨j + 1, by omega, ?_⟩
        rw [hw, show n + 1 - (j + 1) = n - j by omega, pow_succ', mul_assoc]
        exact Associated.mul_left π hass
      · have hw' : z = πb * star w := by
          have := congrArg star hw
          simpa [πb, mul_comm] using this
        have hnw : Zsqrtd.norm (star w) = (p ^ n : ℕ) := by
          have h1 := hz
          rw [hw', Zsqrtd.norm_mul, hnπb] at h1
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          apply mul_left_cancel₀ hp0
          push_cast at h1 ⊢
          calc (p : ℤ) * Zsqrtd.norm (star w) = (p : ℤ) ^ (n + 1) := h1
            _ = (p : ℤ) * (p : ℤ) ^ n := by ring
        obtain ⟨j, hj, hass⟩ := ih (star w) hnw
        refine ⟨j, by omega, ?_⟩
        rw [hw', show n + 1 - j = (n - j) + 1 by omega, pow_succ', ← mul_assoc,
          mul_comm (π ^ j) πb, mul_assoc]
        exact Associated.mul_left πb hass
  have hcard : r2 (p ^ k) = k + 1 := by
    unfold r2
    rw [← Finset.card_range (k + 1)]
    symm
    let f : ℕ → ℤ × ℤ := fun j =>
      if h : j ∈ range (k + 1) then
        let z' := Classical.choose (hcan j h)
        (z'.re, z'.im)
      else (0, 0)
    refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
    · intro j hj
      simp only [f, dif_pos hj]
      set z' := Classical.choose (hcan j hj)
      have hz' := Classical.choose_spec (hcan j hj)
      rw [mem_normFinset_iff_canon]
      have hn' : Zsqrtd.norm z' = (p ^ k : ℕ) := by
        obtain ⟨u, hu⟩ := hz'.2
        have hzeq' : z' = π ^ j * πb ^ (k - j) * u.val := hu.symm
        rw [hzeq', Zsqrtd.norm_mul, Zsqrtd.norm_mul, hnorm_pow, hnorm_pow, hnπ, hnπb,
          (norm_eq_one_iff_isUnit u.val).mpr u.isUnit, mul_one, ← pow_add,
          Nat.add_sub_of_le (by simp at hj; omega)]
        norm_cast
      exact ⟨hn', hz'.1⟩
    · intro j1 hj1 j2 hj2 hfeq
      simp only [f, dif_pos hj1, dif_pos hj2] at hfeq
      set z1 := Classical.choose (hcan j1 hj1)
      set z2 := Classical.choose (hcan j2 hj2)
      have hz1 := Classical.choose_spec (hcan j1 hj1)
      have hz2 := Classical.choose_spec (hcan j2 hj2)
      have hzeq : z1 = z2 := by
        ext
        · exact congrArg Prod.fst hfeq
        · exact congrArg Prod.snd hfeq
      have hass : Associated (π ^ j1 * πb ^ (k - j1)) (π ^ j2 * πb ^ (k - j2)) := by
        have h2' : Associated z1 (π ^ j2 * πb ^ (k - j2)) := by rw [hzeq]; exact hz2.2.symm
        exact hz1.2.trans h2'
      have hlt_absurd : ∀ a b : ℕ, a < b → b ≤ k →
          ¬ Associated (π ^ a * πb ^ (k - a)) (π ^ b * πb ^ (k - b)) := by
        intro a b hab hbk hA
        have h1 : π ^ a * πb ^ (k - b) * πb ^ (b - a) = π ^ a * πb ^ (k - a) := by
          rw [mul_assoc, ← pow_add, show k - b + (b - a) = k - a by omega]
        have h2 : π ^ a * πb ^ (k - b) * π ^ (b - a) = π ^ b * πb ^ (k - b) := by
          rw [mul_comm (π ^ a) (πb ^ (k - b)), mul_assoc, ← pow_add,
            show a + (b - a) = b by omega, mul_comm]
        rw [← h1, ← h2] at hA
        have hne : π ^ a * πb ^ (k - b) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hpπ.ne_zero) (pow_ne_zero _ hpπb.ne_zero)
        have hA' : Associated (πb ^ (b - a)) (π ^ (b - a)) := associated_cancel_left hne hA
        have hdvd1 : π ∣ πb ^ (b - a) :=
          (dvd_pow_self π (by omega : b - a ≠ 0)).trans hA'.symm.dvd
        have hdvd2 : π ∣ πb := hpπ.dvd_of_dvd_pow hdvd1
        exact hnot_ass (associated_of_dvd_of_norm_eq hdvd2 (by rw [hnπ, hnπb]) hpπb.ne_zero)
      rcases lt_trichotomy j1 j2 with hlt | heq | hgt
      · exact False.elim (hlt_absurd j1 j2 hlt (by simp at hj2; omega) hass)
      · exact heq
      · exact False.elim (hlt_absurd j2 j1 hgt (by simp at hj1; omega) hass.symm)
    · intro q hq
      rw [mem_normFinset_iff_canon] at hq
      obtain ⟨j, hj, hass⟩ := hfactor k ⟨q.1, q.2⟩ hq.1
      have hjmem : j ∈ range (k + 1) := by simp; omega
      refine ⟨j, hjmem, ?_⟩
      simp only [f, dif_pos hjmem]
      set z' := Classical.choose (hcan j hjmem)
      have hz' := Classical.choose_spec (hcan j hjmem)
      have hzeq : z' = ⟨q.1, q.2⟩ := canon_unique hz'.1 hq.2 (hz'.2.symm.trans hass.symm)
      rw [hzeq]
  exact_mod_cast hcard

private lemma r2_eq_D4 {m : ℕ} (hm : m % 2 = 1) : (r2 m : ℤ) = D4 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [r2_one, D4_one]
    · have hgt1 : 1 < m := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_odd : p % 2 = 1 := by
        rcases hp_dvd with ⟨t, ht⟩
        have h := congrArg (· % 2) ht
        rw [Nat.mul_mod] at h
        have h2 := Nat.mod_lt p (by decide : 0 < 2)
        interval_cases hpm : p % 2
        · simp at h; omega
        · rfl
      let k := m.factorization p
      have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      let m' := m / p ^ k
      have hm_eq : m = p ^ k * m' := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : (p ^ k).Coprime m' := by
        refine Nat.Coprime.pow_left k ?_
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp (by omega)
      have hpk_odd : (p ^ k) % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; simp
      have hm'_odd : m' % 2 = 1 := by
        have h := congrArg (· % 2) hm_eq
        rw [Nat.mul_mod, hpk_odd] at h
        omega
      have hm'_lt : m' < m := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (by positivity)
        nlinarith
      rw [hm_eq, r2_mul hpk_odd hm'_odd hcop, Nat.cast_mul, D4_mul hcop, ih m' hm'_lt hm'_odd]
      congr 1
      have h4 := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases hpm : p % 4
      · omega
      · rw [r2_prime_pow_one hp hpm k, D4_prime_pow_one hp hpm k]
      · omega
      · rw [r2_prime_pow_three hp hpm k, D4_prime_pow_three hp hpm k]

/-- Count of odd positive pairs `(w1, w2)` with `w1^2 + w2^2 = 2*m`. -/
private def oddSq2 (m : ℕ) : Finset (ℕ × ℕ) :=
  (range (2 * m + 1) ×ˢ range (2 * m + 1)).filter
    (fun v => v.1 % 2 = 1 ∧ v.2 % 2 = 1 ∧ v.1 ^ 2 + v.2 ^ 2 = 2 * m)

private lemma card_oddSq2_eq_D4 {m : ℕ} (hm : m % 2 = 1) : ((oddSq2 m).card : ℤ) = D4 m := by
  rw [← r2_eq_D4 hm]
  congr 1
  unfold r2
  refine Finset.card_bij (fun v _ => ((((v.1 : ℤ) + v.2) / 2), (((v.1 : ℤ) - v.2) / 2))) ?_ ?_ ?_
  · intro v hv
    simp only [oddSq2, mem_filter, mem_product, mem_range] at hv
    obtain ⟨_, h1, h2, hsq⟩ := hv
    rw [mem_normFinset]
    have hx : 2 * (((v.1 : ℤ) + v.2) / 2) = (v.1 : ℤ) + v.2 := by omega
    have hy : 2 * (((v.1 : ℤ) - v.2) / 2) = (v.1 : ℤ) - v.2 := by omega
    refine ⟨?_, ?_⟩
    · have hsqZ : (v.1 : ℤ) ^ 2 + (v.2 : ℤ) ^ 2 = 2 * (m : ℤ) := by exact_mod_cast hsq
      nlinarith
    · rw [abs_lt]; omega
  · intro v1 hv1 v2 hv2 heq
    simp only [oddSq2, mem_filter] at hv1 hv2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    ext <;> omega
  · intro p hp
    rw [mem_normFinset] at hp
    have hpar : (p.1 + p.2) % 2 = 1 := by
      have h1 : (p.1 ^ 2 + p.2 ^ 2) % 2 = 1 := by rw [hp.1]; omega
      have ha : p.1 ^ 2 % 2 = p.1 % 2 := by
        have := Int.emod_nonneg p.1 (by omega : (2 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos p.1 (by omega : (0 : ℤ) < 2)
        have : p.1 ^ 2 % 2 = (p.1 % 2) ^ 2 % 2 := by rw [sq, sq, Int.mul_emod]
        rw [this]; interval_cases (p.1 % 2) <;> decide
      have hb : p.2 ^ 2 % 2 = p.2 % 2 := by
        have := Int.emod_nonneg p.2 (by omega : (2 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos p.2 (by omega : (0 : ℤ) < 2)
        have : p.2 ^ 2 % 2 = (p.2 % 2) ^ 2 % 2 := by rw [sq, sq, Int.mul_emod]
        rw [this]; interval_cases (p.2 % 2) <;> decide
      omega
    have hlt := abs_lt.mp hp.2
    have hw1_pos : 0 < p.1 + p.2 := by omega
    have hw2_pos : 0 < p.1 - p.2 := by omega
    refine ⟨((p.1 + p.2).toNat, (p.1 - p.2).toNat), ?_, ?_⟩
    · simp only [oddSq2, mem_filter, mem_product, mem_range]
      have hsq : ((p.1 + p.2).toNat : ℤ) ^ 2 + ((p.1 - p.2).toNat : ℤ) ^ 2 = 2 * (m : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        linarith [hp.1]
      have hsqN : (p.1 + p.2).toNat ^ 2 + (p.1 - p.2).toNat ^ 2 = 2 * m := by exact_mod_cast hsq
      refine ⟨⟨?_, ?_⟩, by omega, by omega, hsqN⟩ <;> nlinarith
    · ext <;> omega

/- ### Section 3: Identity (1) — Four odd squares sum to 4N equals sigma(N) -/

private def LHS4 (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range (2 * N + 1) ×ˢ range (2 * N + 1)) ×ˢ (range (2 * N + 1) ×ˢ range (2 * N + 1))).filter
    (fun v => v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
      v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 4 * N)

private lemma odd_sq_mod_eight {w : ℕ} (hw : w % 2 = 1) : w ^ 2 % 8 = 1 := by
  have h8 := Nat.mod_lt w (by decide : 0 < 8)
  rw [Nat.pow_mod]
  interval_cases h : w % 8 <;> omega

private lemma odd_of_dvd_odd {a b : ℕ} (hd : a ∣ b) (hb : b % 2 = 1) : a % 2 = 1 := by
  rcases hd with ⟨t, ht⟩
  have h := congrArg (· % 2) ht
  rw [Nat.mul_mod] at h
  have h2 := Nat.mod_lt a (by decide : 0 < 2)
  interval_cases ha : a % 2
  · simp at h; omega
  · rfl

private def Qset (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range (2 * N + 1) ×ˢ range (2 * N + 1)) ×ˢ (range (2 * N + 1) ×ˢ range (2 * N + 1))).filter
    (fun v => v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
      v.1.1 * v.1.2 + v.2.1 * v.2.2 = 2 * N)

private lemma card_LHS4_eq_sum_Q {N : ℕ} (hN : N % 2 = 1) :
    ((LHS4 N).card : ℤ) = ∑ v ∈ Qset N, chi4 v.1.1 * chi4 v.2.1 := by
  have hstep1 : ((LHS4 N).card : ℤ) =
      ∑ m1 ∈ (range (2 * N)).filter (fun m => m % 2 = 1), D4 m1 * D4 (2 * N - m1) := by
    have hbi : (LHS4 N).card =
        ∑ m1 ∈ (range (2 * N)).filter (fun m => m % 2 = 1),
          (oddSq2 m1).card * (oddSq2 (2 * N - m1)).card := by
      have hcard_eq : (LHS4 N).card =
          ∑ m1 ∈ (range (2 * N)).filter (fun m => m % 2 = 1),
            ((LHS4 N).filter (fun v => v.1.1 ^ 2 + v.1.2 ^ 2 = 2 * m1)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext v
          simp only [mem_biUnion, mem_filter, mem_range]
          constructor
          · intro hv
            have h1 := hv
            simp only [LHS4, mem_filter] at h1
            obtain ⟨_, ho1, ho2, ho3, ho4, hsum⟩ := h1
            have hm1 := odd_sq_mod_eight ho1
            have hm2 := odd_sq_mod_eight ho2
            have hm3 := odd_sq_mod_eight ho3
            have hm4 := odd_sq_mod_eight ho4
            have hpos3 : 0 < v.2.1 := by omega
            have hpos34 : 0 < v.2.1 ^ 2 + v.2.2 ^ 2 := by nlinarith
            refine ⟨(v.1.1 ^ 2 + v.1.2 ^ 2) / 2, ⟨by omega, by omega⟩, hv, by omega⟩
          · rintro ⟨_, _, hv, _⟩; exact hv
        · intro x _ y _ hxy
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [mem_filter] at hv1 hv2
          omega
      rw [hcard_eq]
      refine sum_congr rfl (fun m1 hm1 => ?_)
      simp only [mem_filter, mem_range] at hm1
      rw [← Finset.card_product]
      refine Finset.card_bij (fun v _ => v) ?_ (fun _ _ _ _ h => h) ?_
      · intro v hv
        simp only [mem_filter, LHS4, mem_product, mem_range] at hv
        obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ho1, ho2, ho3, ho4, hsum⟩, heq1⟩ := hv
        have heq2 : v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * (2 * N - m1) := by omega
        have hl1 : v.1.1 ≤ v.1.1 ^ 2 := Nat.le_self_pow (by decide) _
        have hl2 : v.1.2 ≤ v.1.2 ^ 2 := Nat.le_self_pow (by decide) _
        have hl3 : v.2.1 ≤ v.2.1 ^ 2 := Nat.le_self_pow (by decide) _
        have hl4 : v.2.2 ≤ v.2.2 ^ 2 := Nat.le_self_pow (by decide) _
        simp only [mem_product, oddSq2, mem_filter, mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, ho1, ho2, heq1⟩,
               ⟨⟨by omega, by omega⟩, ho3, ho4, heq2⟩⟩
      · intro v hv
        simp only [mem_product, oddSq2, mem_filter, mem_range] at hv
        obtain ⟨⟨⟨_, _⟩, ho1, ho2, heq1⟩, ⟨⟨_, _⟩, ho3, ho4, heq2⟩⟩ := hv
        have hl1 : v.1.1 ≤ v.1.1 ^ 2 := Nat.le_self_pow (by decide) _
        have hl2 : v.1.2 ≤ v.1.2 ^ 2 := Nat.le_self_pow (by decide) _
        have hl3 : v.2.1 ≤ v.2.1 ^ 2 := Nat.le_self_pow (by decide) _
        have hl4 : v.2.2 ≤ v.2.2 ^ 2 := Nat.le_self_pow (by decide) _
        have hsum : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 4 * N := by omega
        have hb1 : v.1.1 < 2 * N + 1 := by
          have : v.1.1 ^ 2 ≤ 4 * N := by omega
          by_contra h; push Not at h; nlinarith
        have hb2 : v.1.2 < 2 * N + 1 := by
          have : v.1.2 ^ 2 ≤ 4 * N := by omega
          by_contra h; push Not at h; nlinarith
        have hb3 : v.2.1 < 2 * N + 1 := by
          have : v.2.1 ^ 2 ≤ 4 * N := by omega
          by_contra h; push Not at h; nlinarith
        have hb4 : v.2.2 < 2 * N + 1 := by
          have : v.2.2 ^ 2 ≤ 4 * N := by omega
          by_contra h; push Not at h; nlinarith
        refine ⟨v, ?_, rfl⟩
        simp only [mem_filter, LHS4, mem_product, mem_range]
        exact ⟨⟨⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩, ho1, ho2, ho3, ho4, hsum⟩, heq1⟩
    rw [hbi, Nat.cast_sum]
    refine sum_congr rfl (fun m1 hm1 => ?_)
    simp only [mem_filter, mem_range] at hm1
    rw [Nat.cast_mul, card_oddSq2_eq_D4 hm1.2, card_oddSq2_eq_D4 (by omega)]
  rw [hstep1]
  have hinner : ∀ m1 ∈ (range (2 * N)).filter (fun m => m % 2 = 1),
      D4 m1 * D4 (2 * N - m1) =
        ∑ v ∈ (Qset N).filter (fun v => v.1.1 * v.1.2 = m1), chi4 v.1.1 * chi4 v.2.1 := by
    intro m1 hm1
    simp only [mem_filter, mem_range] at hm1
    unfold D4
    rw [sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => ((p.1, m1 / p.1), (p.2, (2 * N - m1) / p.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, Nat.mem_divisors] at hp
      have hd1 := hp.1.1; have hd2 := hp.2.1
      have hp1m := Nat.mul_div_cancel' hd1
      have hp2m := Nat.mul_div_cancel' hd2
      have ho1 : p.1 % 2 = 1 := odd_of_dvd_odd hd1 hm1.2
      have ho2 : (m1 / p.1) % 2 = 1 := odd_of_dvd_odd ⟨p.1, by linarith⟩ hm1.2
      have ho3 : p.2 % 2 = 1 := odd_of_dvd_odd hd2 (by omega)
      have ho4 : ((2 * N - m1) / p.2) % 2 = 1 := odd_of_dvd_odd ⟨p.2, by linarith⟩ (by omega)
      have hp1_le : p.1 ≤ m1 := Nat.le_of_dvd (by omega) hd1
      have hp2_le : p.2 ≤ 2 * N - m1 := Nat.le_of_dvd (by omega) hd2
      have hq1_le : m1 / p.1 ≤ m1 := Nat.div_le_self _ _
      have hq2_le : (2 * N - m1) / p.2 ≤ 2 * N - m1 := Nat.div_le_self _ _
      simp only [Qset, mem_filter, mem_product, mem_range]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ho1, ho2, ho3, ho4, by omega⟩, hp1m⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg (fun v => v.1.1) heq) (congrArg (fun v => v.2.1) heq)
    · intro v hv
      simp only [Qset, mem_filter, mem_product, mem_range] at hv
      obtain ⟨⟨_, ho1, ho2, ho3, ho4, hsum⟩, heq1⟩ := hv
      have heq2 : v.2.1 * v.2.2 = 2 * N - m1 := by omega
      refine ⟨(v.1.1, v.2.1), ?_, ?_⟩
      · simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨⟨v.1.2, heq1.symm⟩, by omega⟩, ⟨⟨v.2.2, heq2.symm⟩, by omega⟩⟩
      · have hv1_pos : 0 < v.1.1 := by omega
        have hv2_pos : 0 < v.2.1 := by omega
        exact Prod.ext (Prod.ext rfl (by rw [← heq1, Nat.mul_div_cancel_left _ hv1_pos]))
          (Prod.ext rfl (by rw [← heq2, Nat.mul_div_cancel_left _ hv2_pos]))
    · intro p _; rfl
  rw [sum_congr rfl hinner, ← Finset.sum_biUnion]
  · congr 1
    ext v
    simp only [mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨_, _, hv, _⟩; exact hv
    · intro hv
      have h1 := hv
      simp only [Qset, mem_filter] at h1
      obtain ⟨_, ho1, ho2, ho3, ho4, hsum⟩ := h1
      have hp1 : (v.1.1 * v.1.2) % 2 = 1 := by rw [Nat.mul_mod, ho1, ho2]
      have hpos2 : 0 < v.2.1 * v.2.2 := by
        have : 0 < v.2.1 := by omega
        have : 0 < v.2.2 := by omega
        positivity
      exact ⟨v.1.1 * v.1.2, ⟨by omega, hp1⟩, hv, rfl⟩
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_filter] at hv1 hv2
    omega

private lemma sum_Q_diag {N : ℕ} (hN : N % 2 = 1) :
    (∑ v ∈ (Qset N).filter (fun v => v.1.1 = v.2.1), chi4 v.1.1 * chi4 v.2.1) =
      ∑ d ∈ N.divisors, (d : ℤ) := by
  have hval : (∑ v ∈ (Qset N).filter (fun v => v.1.1 = v.2.1), chi4 v.1.1 * chi4 v.2.1) =
      (((Qset N).filter (fun v => v.1.1 = v.2.1)).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl (fun v hv => ?_)
    simp only [Qset, mem_filter] at hv
    rw [hv.2, chi4_sq_of_odd hv.1.2.2.2.1]; norm_num
  rw [hval]
  have hcard_diag : ((Qset N).filter (fun v => v.1.1 = v.2.1)).card = ∑ d ∈ N.divisors, (N / d) := by
    have hpart : ((Qset N).filter (fun v => v.1.1 = v.2.1)).card =
        ∑ d ∈ N.divisors,
          (((Qset N).filter (fun v => v.1.1 = v.2.1)).filter (fun v => v.1.1 = d)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [mem_biUnion, mem_filter, Nat.mem_divisors]
        constructor
        · intro hv
          have h1 := hv
          simp only [Qset, mem_filter] at h1
          obtain ⟨⟨_, ho1, ho2, ho3, ho4, hsum⟩, heq⟩ := h1
          rw [← heq, ← mul_add] at hsum
          have hev : 2 * ((v.1.2 + v.2.2) / 2) = v.1.2 + v.2.2 := by omega
          have hdvd : v.1.1 ∣ N := ⟨(v.1.2 + v.2.2) / 2, by nlinarith⟩
          exact ⟨v.1.1, ⟨hdvd, by omega⟩, hv, rfl⟩
        · rintro ⟨_, _, hv, _⟩; exact hv
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_filter] at h1 h2; omega
    rw [hpart]
    refine sum_congr rfl (fun d hd => ?_)
    simp only [Nat.mem_divisors] at hd
    have hd_odd : d % 2 = 1 := odd_of_dvd_odd hd.1 hN
    rw [← Finset.card_range (N / d)]
    symm
    refine Finset.card_bij (fun k _ => ((d, 2 * k + 1), (d, 2 * (N / d) - (2 * k + 1)))) ?_ ?_ ?_
    · intro k hk
      simp only [mem_range] at hk
      simp only [Qset, mem_filter, mem_product, mem_range]
      have hdm : d * (N / d) = N := Nat.mul_div_cancel' hd.1
      have hd_le : d ≤ N := Nat.le_of_dvd (by omega) hd.1
      have hq_le : N / d ≤ N := Nat.div_le_self _ _
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        hd_odd, by omega, hd_odd, by omega, ?_⟩, trivial⟩, trivial⟩
      have : (2 * k + 1) + (2 * (N / d) - (2 * k + 1)) = 2 * (N / d) := by omega
      nlinarith
    · intro k1 _ k2 _ heq
      have h := congrArg (fun v => v.1.2) heq
      dsimp at h
      omega
    · intro v hv
      simp only [Qset, mem_filter, mem_product, mem_range] at hv
      obtain ⟨⟨⟨_, ho1, ho2, ho3, ho4, hsum⟩, heq⟩, hd_eq⟩ := hv
      rw [hd_eq] at heq
      rw [hd_eq, ← heq, ← mul_add] at hsum
      have hd_pos : 0 < d := by omega
      have hdm : d * (N / d) = N := Nat.mul_div_cancel' hd.1
      have hsum2 : v.1.2 + v.2.2 = 2 * (N / d) := by nlinarith
      refine ⟨v.1.2 / 2, ?_, ?_⟩
      · simp only [mem_range]; omega
      · ext <;> dsimp <;> omega
  rw [hcard_diag, Nat.cast_sum]
  refine Finset.sum_bij (fun d _ => N / d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩
  · intro d1 hd1 d2 hd2 heq
    simp only [Nat.mem_divisors] at hd1 hd2
    have h1 := Nat.mul_div_cancel' hd1.1
    have h2 := Nat.mul_div_cancel' hd2.1
    have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1.1 (by omega)
    have hq_pos : 0 < N / d1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1.1) hd1_pos
    nlinarith
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    refine ⟨N / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩, ?_⟩
    exact Nat.div_div_self hd.1 hd.2
  · intro d _; rfl

private def SsetOf (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range (N + 1) ×ˢ range (N + 1)) ×ˢ (range (N + 1) ×ˢ range (N + 1))).filter
    (fun x => x.1.1 % 2 = 1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ x.2.2 % 2 = 1 ∧
      x.1.1 * x.1.2 + x.2.1 * x.2.2 = N)

private lemma SsetOf_par {N : ℕ} (hN : N % 2 = 1) {x : (ℕ × ℕ) × (ℕ × ℕ)} (hx : x ∈ SsetOf N) :
    (-1 : ℤ) ^ x.1.2 = -((-1 : ℤ) ^ x.2.1) := by
  simp only [SsetOf, mem_filter] at hx
  obtain ⟨_, ho1, _, _, ho4, heqN⟩ := hx
  have hodd_sum : (x.1.2 + x.2.1) % 2 = 1 := by
    have h := congrArg (· % 2) heqN
    rw [Nat.add_mod, Nat.mul_mod x.1.1 x.1.2, Nat.mul_mod x.2.1 x.2.2, ho1, ho4] at h
    omega
  rcases Nat.even_or_odd x.1.2 with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Nat.even_or_odd x.2.1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · omega
    · rw [hk, hj, ← two_mul]; simp [pow_add, pow_mul]
  · rcases Nat.even_or_odd x.2.1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hk, hj, ← two_mul]; simp [pow_add, pow_mul]
    · omega

private lemma sum_SsetOf_tot {N : ℕ} (hN : N % 2 = 1) :
    (∑ x ∈ SsetOf N, (-1 : ℤ) ^ x.2.1) = 0 := by
  have hneg : (∑ x ∈ SsetOf N, (-1 : ℤ) ^ x.2.1) = -(∑ x ∈ SsetOf N, (-1 : ℤ) ^ x.2.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => ((x.2.2, x.2.1), (x.1.2, x.1.1))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [SsetOf, mem_filter, mem_product, mem_range] at hx ⊢
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ho1, hs, hv, ho4, heqN⟩ := hx
      exact ⟨⟨⟨h4, h3⟩, ⟨h2, h1⟩⟩, ho4, hv, hs, ho1, by linarith⟩
    · intro x1 _ x2 _ heq
      exact Prod.ext
        (Prod.ext (congrArg (fun y => y.2.2) heq) (congrArg (fun y => y.2.1) heq))
        (Prod.ext (congrArg (fun y => y.1.2) heq) (congrArg (fun y => y.1.1) heq))
    · intro x hx
      refine ⟨((x.2.2, x.2.1), (x.1.2, x.1.1)), ?_, rfl⟩
      simp only [SsetOf, mem_filter, mem_product, mem_range] at hx ⊢
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ho1, hs, hv, ho4, heqN⟩ := hx
      exact ⟨⟨⟨h4, h3⟩, ⟨h2, h1⟩⟩, ho4, hv, hs, ho1, by linarith⟩
    · intro x hx
      dsimp
      have := SsetOf_par hN hx
      linarith
  linarith

private lemma sum_SsetOf_comp {N : ℕ} (hN : N % 2 = 1) :
    (∑ x ∈ (SsetOf N).filter (fun x => ¬ x.2.2 < 2 * x.1.2), (-1 : ℤ) ^ x.2.1) = 0 := by
  have hneg : (∑ x ∈ (SsetOf N).filter (fun x => ¬ x.2.2 < 2 * x.1.2), (-1 : ℤ) ^ x.2.1) =
      -(∑ x ∈ (SsetOf N).filter (fun x => ¬ x.2.2 < 2 * x.1.2), (-1 : ℤ) ^ x.2.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => ((x.2.2 - 2 * x.1.2, x.2.1), (x.1.2, x.1.1 + 2 * x.2.1)))
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [SsetOf, mem_filter, mem_product, mem_range] at hx ⊢
      obtain ⟨⟨_, ho1, hs, hv, ho4, heqN⟩, hle⟩ := hx
      have hlt : 2 * x.1.2 < x.2.2 := by omega
      have heq' : (x.2.2 - 2 * x.1.2) * x.2.1 + x.1.2 * (x.1.1 + 2 * x.2.1) = N := by
        have : (x.2.2 - 2 * x.1.2) + 2 * x.1.2 = x.2.2 := by omega
        nlinarith only [heqN, this]
      have hu'_pos : 0 < x.2.2 - 2 * x.1.2 := by omega
      have ht'_pos : 0 < x.1.1 + 2 * x.2.1 := by omega
      refine ⟨⟨⟨⟨by nlinarith only [heq', hv], by nlinarith only [heq', hu'_pos]⟩,
        ⟨by nlinarith only [heq', ht'_pos], by nlinarith only [heq', hs]⟩⟩,
        by omega, hv, hs, by omega, heq'⟩, by omega⟩
    · intro x1 hx1 x2 hx2 heq
      simp only [SsetOf, mem_filter] at hx1 hx2
      have h1 := congrArg (fun y => y.1.1) heq
      have h2 := congrArg (fun y => y.1.2) heq
      have h3 := congrArg (fun y => y.2.1) heq
      have h4 := congrArg (fun y => y.2.2) heq
      dsimp at h1 h2 h3 h4
      exact Prod.ext (Prod.ext (by omega) h3) (Prod.ext h2 (by omega))
    · intro x hx
      simp only [SsetOf, mem_filter, mem_product, mem_range] at hx
      obtain ⟨⟨_, ho1, hs, hv, ho4, heqN⟩, hle⟩ := hx
      have hlt : 2 * x.1.2 < x.2.2 := by omega
      refine ⟨((x.2.2 - 2 * x.1.2, x.2.1), (x.1.2, x.1.1 + 2 * x.2.1)), ?_, ?_⟩
      · simp only [SsetOf, mem_filter, mem_product, mem_range]
        have heq' : (x.2.2 - 2 * x.1.2) * x.2.1 + x.1.2 * (x.1.1 + 2 * x.2.1) = N := by
          have : (x.2.2 - 2 * x.1.2) + 2 * x.1.2 = x.2.2 := by omega
          nlinarith only [heqN, this]
        have hu'_pos : 0 < x.2.2 - 2 * x.1.2 := by omega
        have ht'_pos : 0 < x.1.1 + 2 * x.2.1 := by omega
        refine ⟨⟨⟨⟨by nlinarith only [heq', hv], by nlinarith only [heq', hu'_pos]⟩,
          ⟨by nlinarith only [heq', ht'_pos], by nlinarith only [heq', hs]⟩⟩,
          by omega, hv, hs, by omega, heq'⟩, by omega⟩
      · ext <;> dsimp <;> omega
    · intro x hx
      simp only [mem_filter] at hx
      dsimp
      have := SsetOf_par hN hx.1
      linarith
  linarith

private lemma sum_Q_off {N : ℕ} (hN : N % 2 = 1) :
    (∑ v ∈ (Qset N).filter (fun v => v.1.1 < v.2.1), chi4 v.1.1 * chi4 v.2.1) = 0 := by
  have hbij : (∑ v ∈ (Qset N).filter (fun v => v.1.1 < v.2.1), chi4 v.1.1 * chi4 v.2.1) =
      ∑ x ∈ (SsetOf N).filter (fun x => x.2.2 < 2 * x.1.2), (-1 : ℤ) ^ x.2.1 := by
    refine Finset.sum_bij (fun v _ =>
      ((v.1.1, (v.1.2 + v.2.2) / 2), ((v.2.1 - v.1.1) / 2, v.2.2))) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Qset, mem_filter, mem_product, mem_range] at hv
      obtain ⟨⟨_, ho1, ho2, ho3, ho4, hsum⟩, hlt⟩ := hv
      simp only [SsetOf, mem_filter, mem_product, mem_range]
      have hs : 2 * ((v.1.2 + v.2.2) / 2) = v.1.2 + v.2.2 := by omega
      have hv' : 2 * ((v.2.1 - v.1.1) / 2) = v.2.1 - v.1.1 := by omega
      have heqN : v.1.1 * ((v.1.2 + v.2.2) / 2) + ((v.2.1 - v.1.1) / 2) * v.2.2 = N := by
        have h2 : 2 * (v.1.1 * ((v.1.2 + v.2.2) / 2) + ((v.2.1 - v.1.1) / 2) * v.2.2) =
            v.1.1 * v.1.2 + v.2.1 * v.2.2 := by
          have : v.1.1 + (v.2.1 - v.1.1) = v.2.1 := by omega
          nlinarith only [hs, hv', this]
        omega
      have hs_pos : 0 < (v.1.2 + v.2.2) / 2 := by omega
      have hv_pos : 0 < (v.2.1 - v.1.1) / 2 := by omega
      have hu_pos : 0 < v.1.1 := by omega
      have ht_pos : 0 < v.2.2 := by omega
      have hb1 : v.1.1 ≤ v.1.1 * ((v.1.2 + v.2.2) / 2) := Nat.le_mul_of_pos_right _ hs_pos
      have hb2 : (v.1.2 + v.2.2) / 2 ≤ v.1.1 * ((v.1.2 + v.2.2) / 2) := Nat.le_mul_of_pos_left _ hu_pos
      have hb3 : (v.2.1 - v.1.1) / 2 ≤ ((v.2.1 - v.1.1) / 2) * v.2.2 := Nat.le_mul_of_pos_right _ ht_pos
      have hb4 : v.2.2 ≤ ((v.2.1 - v.1.1) / 2) * v.2.2 := Nat.le_mul_of_pos_left _ hv_pos
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ho1, hs_pos, hv_pos, ho4, heqN⟩, by omega⟩
    · intro v1 hv1 v2 hv2 heq
      simp only [Qset, mem_filter] at hv1 hv2
      have h1 := congrArg (fun x => x.1.1) heq
      have h2 := congrArg (fun x => x.1.2) heq
      have h3 := congrArg (fun x => x.2.1) heq
      have h4 := congrArg (fun x => x.2.2) heq
      dsimp at h1 h2 h3 h4
      exact Prod.ext (Prod.ext h1 (by omega)) (Prod.ext (by omega) h4)
    · intro x hx
      simp only [SsetOf, mem_filter, mem_product, mem_range] at hx
      obtain ⟨⟨_, ho1, hs_pos, hv_pos, ho4, heqN⟩, h2s⟩ := hx
      refine ⟨((x.1.1, 2 * x.1.2 - x.2.2), (x.1.1 + 2 * x.2.1, x.2.2)), ?_, ?_⟩
      · simp only [Qset, mem_filter, mem_product, mem_range]
        have hsum2 : x.1.1 * (2 * x.1.2 - x.2.2) + (x.1.1 + 2 * x.2.1) * x.2.2 = 2 * N := by
          have : (2 * x.1.2 - x.2.2) + x.2.2 = 2 * x.1.2 := by omega
          nlinarith only [heqN, this]
        have h1 : 0 < x.1.1 := by omega
        have h2 : 0 < 2 * x.1.2 - x.2.2 := by omega
        have h3 : 0 < x.1.1 + 2 * x.2.1 := by omega
        have h4 : 0 < x.2.2 := by omega
        refine ⟨⟨⟨⟨by nlinarith only [hsum2, h2], by nlinarith only [hsum2, h1]⟩,
          ⟨by nlinarith only [hsum2, h4], by nlinarith only [hsum2, h3]⟩⟩,
          ho1, by omega, by omega, ho4, hsum2⟩, by omega⟩
      · ext <;> dsimp <;> omega
    · intro v hv
      simp only [Qset, mem_filter] at hv
      obtain ⟨⟨_, ho1, _, ho3, _, _⟩, hlt⟩ := hv
      have hb : v.2.1 = v.1.1 + 2 * ((v.2.1 - v.1.1) / 2) := by omega
      conv_lhs => rw [hb]
      exact chi4_add_two_mul ho1
  rw [hbij]
  have hadd := Finset.sum_filter_add_sum_filter_not (SsetOf N) (fun x => x.2.2 < 2 * x.1.2)
    (fun x => (-1 : ℤ) ^ x.2.1)
  linarith [sum_SsetOf_tot hN, sum_SsetOf_comp hN]

private lemma card_LHS4_eq_sigma {N : ℕ} (hN : N % 2 = 1) :
    ((LHS4 N).card : ℤ) = ∑ d ∈ N.divisors, (d : ℤ) := by
  rw [card_LHS4_eq_sum_Q hN]
  have hsplit : (∑ v ∈ Qset N, chi4 v.1.1 * chi4 v.2.1) =
      (∑ v ∈ (Qset N).filter (fun v => v.1.1 = v.2.1), chi4 v.1.1 * chi4 v.2.1) +
      (∑ v ∈ (Qset N).filter (fun v => v.1.1 < v.2.1), chi4 v.1.1 * chi4 v.2.1) +
      (∑ v ∈ (Qset N).filter (fun v => v.2.1 < v.1.1), chi4 v.1.1 * chi4 v.2.1) := by
    have h1 : (∑ v ∈ Qset N, chi4 v.1.1 * chi4 v.2.1) =
        (∑ v ∈ (Qset N).filter (fun v => v.1.1 = v.2.1), chi4 v.1.1 * chi4 v.2.1) +
        (∑ v ∈ (Qset N).filter (fun v => ¬ v.1.1 = v.2.1), chi4 v.1.1 * chi4 v.2.1) :=
      (Finset.sum_filter_add_sum_filter_not (Qset N) _ _).symm
    have h2 : (∑ v ∈ (Qset N).filter (fun v => ¬ v.1.1 = v.2.1), chi4 v.1.1 * chi4 v.2.1) =
        (∑ v ∈ (Qset N).filter (fun v => v.1.1 < v.2.1), chi4 v.1.1 * chi4 v.2.1) +
        (∑ v ∈ (Qset N).filter (fun v => v.2.1 < v.1.1), chi4 v.1.1 * chi4 v.2.1) := by
      rw [← Finset.sum_union]
      · congr 1; ext v; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hq, hne⟩; rcases lt_or_gt_of_ne hne with h | h; exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩
        · rintro (⟨hq, h⟩ | ⟨hq, h⟩) <;> exact ⟨hq, by omega⟩
      · rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_filter] at h1 h2; omega
    linarith
  have hsymm : (∑ v ∈ (Qset N).filter (fun v => v.2.1 < v.1.1), chi4 v.1.1 * chi4 v.2.1) =
      ∑ v ∈ (Qset N).filter (fun v => v.1.1 < v.2.1), chi4 v.1.1 * chi4 v.2.1 := by
    refine Finset.sum_bij (fun v _ => (v.2, v.1)) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Qset, mem_filter, mem_product, mem_range] at hv ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ho1, ho2, ho3, ho4, hsum⟩, hlt⟩ := hv
      exact ⟨⟨⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩, ho3, ho4, ho1, ho2, by omega⟩, hlt⟩
    · intro v1 _ v2 _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro v hv
      refine ⟨(v.2, v.1), ?_, rfl⟩
      simp only [Qset, mem_filter, mem_product, mem_range] at hv ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ho1, ho2, ho3, ho4, hsum⟩, hlt⟩ := hv
      exact ⟨⟨⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩, ho3, ho4, ho1, ho2, by omega⟩, hlt⟩
    · intro v _; exact mul_comm _ _
  rw [hsplit, sum_Q_diag hN, hsymm, sum_Q_off hN]
  ring

/- ### Section 4: Identity (2) — 1-to-1 coset bijection for RHS_conv(N) = sigma(N) -/

/-- Matrix representation `(P, C, A, S)` corresponding to `[[P, -C], [A, S]]` of det `P*S + A*C`. -/
private structure Mat2 where
  P : ℤ
  C : ℤ
  A : ℤ
  S : ℤ
  deriving DecidableEq

private def Mat2.det (M : Mat2) : ℤ := M.P * M.S + M.A * M.C

/-- Right multiplication `[[P, -C], [A, S]] * [[a, b], [c, d]]`. -/
private def Mat2.mulRight (M : Mat2) (a b c d : ℤ) : Mat2 :=
  ⟨a * M.P - c * M.C, d * M.C - b * M.P, a * M.A + c * M.S, b * M.A + d * M.S⟩

private lemma Mat2.det_mulRight (M : Mat2) {a b c d : ℤ} (h : a * d - b * c = 1) :
    (M.mulRight a b c d).det = M.det := by
  unfold Mat2.det Mat2.mulRight
  calc (a * M.P - c * M.C) * (b * M.A + d * M.S) + (a * M.A + c * M.S) * (d * M.C - b * M.P)
      = (a * d - b * c) * (M.P * M.S + M.A * M.C) := by ring
    _ = 1 * (M.P * M.S + M.A * M.C) := by rw [h]
    _ = M.P * M.S + M.A * M.C := one_mul _

private lemma Mat2.mulRight_mulRight (M : Mat2) (a1 b1 c1 d1 a2 b2 c2 d2 : ℤ) :
    (M.mulRight a1 b1 c1 d1).mulRight a2 b2 c2 d2 =
      M.mulRight (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2)
                 (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) := by
  unfold Mat2.mulRight
  congr 1 <;> ring

private def Mat2.isOddState (M : Mat2) (N : ℕ) : Prop :=
  M.det = N ∧ M.P % 2 = 0 ∧ M.C % 2 = 1 ∧ M.A % 2 = 1 ∧ M.S % 2 = 1

private def Mat2.isReduced (M : Mat2) : Prop :=
  0 < M.S - M.P ∧ M.S - M.P < 2 * M.A ∧ M.S - M.P < 2 * M.C

/-- Convert `M` to `(p, q, r, w) = (2A-(S-P), 2C-(S-P), S-P, S+P)`. -/
private def Mat2.p (M : Mat2) : ℤ := 2 * M.A - (M.S - M.P)
private def Mat2.q (M : Mat2) : ℤ := 2 * M.C - (M.S - M.P)
private def Mat2.r (M : Mat2) : ℤ := M.S - M.P
private def Mat2.w (M : Mat2) : ℤ := M.S + M.P

private lemma Mat2.pqr_identity (M : Mat2) :
    M.w ^ 2 + M.p * M.q + M.p * M.r + M.q * M.r = 4 * M.det := by
  unfold Mat2.p Mat2.q Mat2.r Mat2.w Mat2.det; ring

private lemma Mat2.isReduced_iff (M : Mat2) :
    M.isReduced ↔ 0 < M.p ∧ 0 < M.q ∧ 0 < M.r := by
  unfold Mat2.isReduced Mat2.p Mat2.q Mat2.r; omega

private lemma int_mod2_lin {x y u v : ℤ} {rx ry ru rv : ℤ}
    (hx : x % 2 = rx) (hy : y % 2 = ry) (hu : u % 2 = ru) (hv : v % 2 = rv) :
    (x * u + y * v) % 2 = (rx * ru + ry * rv) % 2 ∧
    (x * u - y * v) % 2 = (rx * ru - ry * rv) % 2 := by
  constructor
  · rw [Int.add_emod, Int.mul_emod x u, Int.mul_emod y v, hx, hy, hu, hv, ← Int.add_emod]
  · rw [Int.sub_emod, Int.mul_emod x u, Int.mul_emod y v, hx, hy, hu, hv, ← Int.sub_emod]

private lemma Mat2.oddState_mulRight_gamma2 {M : Mat2} {N : ℕ} (hM : M.isOddState N)
    {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 1) :
    (M.mulRight a b c d).isOddState N := by
  rcases hM with ⟨hN, hP, hC, hA, hS⟩
  refine ⟨by rw [Mat2.det_mulRight M hdet, hN], ?_, ?_, ?_, ?_⟩
  · unfold Mat2.mulRight; dsimp only; rw [(int_mod2_lin ha hc hP hC).2]; decide
  · unfold Mat2.mulRight; dsimp only; rw [(int_mod2_lin hd hb hC hP).2]; decide
  · unfold Mat2.mulRight; dsimp only; rw [(int_mod2_lin ha hc hA hS).1]; decide
  · unfold Mat2.mulRight; dsimp only; rw [(int_mod2_lin hb hd hA hS).1]; decide

/-- Uniqueness via the Three Miracle Sum-of-Squares Identities! -/
private lemma uniqueness_gamma2 {M : Mat2} {a b c d : ℤ}
    (h1 : M.isReduced) (h2 : (M.mulRight a b c d).isReduced)
    (hdet : a * d - b * c = 1)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 0) (hd : d % 2 = 1) :
    a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
  set M2 := M.mulRight a b c d
  set p := M.p; set q := M.q; set r := M.r; set w := M.w
  set p2 := M2.p; set q2 := M2.q; set r2 := M2.r
  have hp : 0 < p := (Mat2.isReduced_iff M).mp h1 |>.1
  have hq : 0 < q := (Mat2.isReduced_iff M).mp h1 |>.2.1
  have hr : 0 < r := (Mat2.isReduced_iff M).mp h1 |>.2.2
  have hp2 : 0 < p2 := (Mat2.isReduced_iff M2).mp h2 |>.1
  have hq2 : 0 < q2 := (Mat2.isReduced_iff M2).mp h2 |>.2.1
  have hr2 : 0 < r2 := (Mat2.isReduced_iff M2).mp h2 |>.2.2
  have h2r2 : 2 * r2 = b * p + c * q + (a + b + c + d) * r + (d - a) * w := by
    simp only [r2, p, q, r, w, M2, Mat2.r, Mat2.p, Mat2.q, Mat2.w, Mat2.mulRight]; ring
  have h2p2 : 2 * p2 = (2 * a - b) * p - c * q + (a - b + c - d) * r + (2 * c + a - d) * w := by
    simp only [p2, p, q, r, w, M2, Mat2.r, Mat2.p, Mat2.q, Mat2.w, Mat2.mulRight]; ring
  have h2q2 : 2 * q2 = -b * p + (2 * d - c) * q + (-a + b - c + d) * r + (a - 2 * b - d) * w := by
    simp only [q2, p, q, r, w, M2, Mat2.r, Mat2.p, Mat2.q, Mat2.w, Mat2.mulRight]; ring
  set wr := d - a
  set wp := 2 * c + a - d
  set wq := a - 2 * b - d
  -- The Three Miracle Identities (proved by pure ring + hdet):
  have id1 : wp * r2 - wr * p2 = (a ^ 2 - 1) * p + c ^ 2 * q + ((a + c) ^ 2 - 1) * r := by
    have hmul : 2 * (wp * r2 - wr * p2) =
        2 * ((a ^ 2 - 1) * p + c ^ 2 * q + ((a + c) ^ 2 - 1) * r) := by
      calc 2 * (wp * r2 - wr * p2) = wp * (2 * r2) - wr * (2 * p2) := by ring
        _ = wp * (b * p + c * q + (a + b + c + d) * r + (d - a) * w) -
            wr * ((2 * a - b) * p - c * q + (a - b + c - d) * r + (2 * c + a - d) * w) := by
              rw [h2r2, h2p2]
        _ = 2 * ((a ^ 2 - (a * d - b * c)) * p + c ^ 2 * q +
              ((a + c) ^ 2 - (a * d - b * c)) * r) := by dsimp only [wr, wp]; ring
        _ = 2 * ((a ^ 2 - 1) * p + c ^ 2 * q + ((a + c) ^ 2 - 1) * r) := by rw [hdet]
    linarith only [hmul]
  have id2 : -wq * r2 + wr * q2 = b ^ 2 * p + (d ^ 2 - 1) * q + ((b + d) ^ 2 - 1) * r := by
    have hmul : 2 * (-wq * r2 + wr * q2) =
        2 * (b ^ 2 * p + (d ^ 2 - 1) * q + ((b + d) ^ 2 - 1) * r) := by
      calc 2 * (-wq * r2 + wr * q2) = -wq * (2 * r2) + wr * (2 * q2) := by ring
        _ = -wq * (b * p + c * q + (a + b + c + d) * r + (d - a) * w) +
            wr * (-b * p + (2 * d - c) * q + (-a + b - c + d) * r + (a - 2 * b - d) * w) := by
              rw [h2r2, h2q2]
        _ = 2 * (b ^ 2 * p + (d ^ 2 - (a * d - b * c)) * q +
              ((b + d) ^ 2 - (a * d - b * c)) * r) := by dsimp only [wr, wq]; ring
        _ = 2 * (b ^ 2 * p + (d ^ 2 - 1) * q + ((b + d) ^ 2 - 1) * r) := by rw [hdet]
    linarith only [hmul]
  have id3 : wq * p2 - wp * q2 = ((a - b) ^ 2 - 1) * p + ((c - d) ^ 2 - 1) * q + (a - b + c - d) ^ 2 * r := by
    have hmul : 2 * (wq * p2 - wp * q2) =
        2 * (((a - b) ^ 2 - 1) * p + ((c - d) ^ 2 - 1) * q + (a - b + c - d) ^ 2 * r) := by
      calc 2 * (wq * p2 - wp * q2) = wq * (2 * p2) - wp * (2 * q2) := by ring
        _ = wq * ((2 * a - b) * p - c * q + (a - b + c - d) * r + (2 * c + a - d) * w) -
            wp * (-b * p + (2 * d - c) * q + (-a + b - c + d) * r + (a - 2 * b - d) * w) := by
              rw [h2p2, h2q2]
        _ = 2 * (((a - b) ^ 2 - (a * d - b * c)) * p + ((c - d) ^ 2 - (a * d - b * c)) * q +
              (a - b + c - d) ^ 2 * r) := by dsimp only [wp, wq]; ring
        _ = 2 * (((a - b) ^ 2 - 1) * p + ((c - d) ^ 2 - 1) * q + (a - b + c - d) ^ 2 * r) := by
              rw [hdet]
    linarith only [hmul]
  have sq_ge_one : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := fun x hx => by
    have : 1 ≤ x ∨ x ≤ -1 := by omega
    rcases this with h | h <;> nlinarith only [h]
  have ha2 : 1 ≤ a ^ 2 := sq_ge_one a (by omega)
  have hd2 : 1 ≤ d ^ 2 := sq_ge_one d (by omega)
  have hac2 : 1 ≤ (a + c) ^ 2 := sq_ge_one (a + c) (by omega)
  have hbd2 : 1 ≤ (b + d) ^ 2 := sq_ge_one (b + d) (by omega)
  have hab2 : 1 ≤ (a - b) ^ 2 := sq_ge_one (a - b) (by omega)
  have hcd2 : 1 ≤ (c - d) ^ 2 := sq_ge_one (c - d) (by omega)
  -- Case 1: wr ≥ 0 ∧ wp ≤ 0
  by_cases hA : 0 ≤ wr ∧ wp ≤ 0
  · have hle : wp * r2 - wr * p2 ≤ 0 := by nlinarith only [hA.1, hA.2, hr2, hp2]
    have hge1 : 0 ≤ (a ^ 2 - 1) * p := by nlinarith only [ha2, hp]
    have hge2 : 0 ≤ c ^ 2 * q := by nlinarith only [hq]
    have hge3 : 0 ≤ ((a + c) ^ 2 - 1) * r := by nlinarith only [hac2, hr]
    have hc0 : c = 0 := by nlinarith only [id1, hle, hge1, hge2, hge3, hq]
    subst hc0
    have had1 : a * d = 1 := by linarith only [hdet]
    have ha_pm : a = 1 ∨ a = -1 := by
      have : a ^ 2 = 1 := by nlinarith only [id1, hle, hge1, hge2, hge3, hp]
      have : (a - 1) * (a + 1) = 0 := by linarith only [this]
      rcases mul_eq_zero.mp this with h | h
      · left; linarith only [h]
      · right; linarith only [h]
    rcases ha_pm with rfl | rfl
    · have hd1 : d = 1 := by linarith only [had1]
      subst hd1
      have hp2' : 0 < (2 - b) * p - b * r := by
        have h : 2 * p2 = (2 - b) * p - b * r := by rw [h2p2]; dsimp only [wp]; ring
        linarith only [hp2, h]
      have hr2' : 0 < b * p + (2 + b) * r := by
        have h : 2 * r2 = b * p + (2 + b) * r := by rw [h2r2]; dsimp only [wr]; ring
        linarith only [hr2, h]
      have hb0 : b = 0 := by
        by_contra hne
        have : b ≤ -2 ∨ 2 ≤ b := by omega
        rcases this with hle' | hge'
        · nlinarith only [hr2', hle', hp, hr]
        · nlinarith only [hp2', hge', hp, hr]
      exact ⟨rfl, hb0, rfl, rfl⟩
    · have hd1 : d = -1 := by linarith only [had1]
      subst hd1
      have hsum_pr : 2 * p2 + 2 * r2 = -2 * p - 2 * r := by
        rw [h2p2, h2r2]; dsimp only [wp, wr]; ring
      linarith only [hp, hr, hp2, hr2, hsum_pr]
  -- Case 2: wr ≤ 0 ∧ wq ≥ 0
  · by_cases hB : wr ≤ 0 ∧ 0 ≤ wq
    · have hle : -wq * r2 + wr * q2 ≤ 0 := by nlinarith only [hB.1, hB.2, hr2, hq2]
      have hge1 : 0 ≤ b ^ 2 * p := by nlinarith only [hp]
      have hge2 : 0 ≤ (d ^ 2 - 1) * q := by nlinarith only [hd2, hq]
      have hge3 : 0 ≤ ((b + d) ^ 2 - 1) * r := by nlinarith only [hbd2, hr]
      have hb0 : b = 0 := by nlinarith only [id2, hle, hge1, hge2, hge3, hp]
      subst hb0
      have had1 : a * d = 1 := by linarith only [hdet]
      have hd_pm : d = 1 ∨ d = -1 := by
        have : d ^ 2 = 1 := by nlinarith only [id2, hle, hge1, hge2, hge3, hq]
        have : (d - 1) * (d + 1) = 0 := by linarith only [this]
        rcases mul_eq_zero.mp this with h | h
        · left; linarith only [h]
        · right; linarith only [h]
      rcases hd_pm with rfl | rfl
      · have ha1 : a = 1 := by linarith only [had1]
        subst ha1
        have hq2' : 0 < (2 - c) * q - c * r := by
          have h : 2 * q2 = (2 - c) * q - c * r := by rw [h2q2]; dsimp only [wq]; ring
          linarith only [hq2, h]
        have hr2' : 0 < c * q + (2 + c) * r := by
          have h : 2 * r2 = c * q + (2 + c) * r := by rw [h2r2]; dsimp only [wr]; ring
          linarith only [hr2, h]
        have hc0 : c = 0 := by
          by_contra hne
          have : c ≤ -2 ∨ 2 ≤ c := by omega
          rcases this with hle' | hge'
          · nlinarith only [hr2', hle', hq, hr]
          · nlinarith only [hq2', hge', hq, hr]
        exact ⟨rfl, rfl, hc0, rfl⟩
      · have ha1 : a = -1 := by linarith only [had1]
        subst ha1
        have hsum_qr : 2 * q2 + 2 * r2 = -2 * q - 2 * r := by
          rw [h2q2, h2r2]; dsimp only [wq, wr]; ring
        linarith only [hq, hr, hq2, hr2, hsum_qr]
    -- Case 3: wp ≥ 0 ∧ wq ≤ 0
    · by_cases hC : 0 ≤ wp ∧ wq ≤ 0
      · have hle : wq * p2 - wp * q2 ≤ 0 := by nlinarith only [hC.1, hC.2, hp2, hq2]
        have hge1 : 0 ≤ ((a - b) ^ 2 - 1) * p := by nlinarith only [hab2, hp]
        have hge2 : 0 ≤ ((c - d) ^ 2 - 1) * q := by nlinarith only [hcd2, hq]
        have hge3 : 0 ≤ (a - b + c - d) ^ 2 * r := by nlinarith only [hr]
        have hzero : a - b + c - d = 0 := by nlinarith only [id3, hle, hge1, hge2, hge3, hr]
        have hab1 : (a - b) ^ 2 = 1 := by nlinarith only [id3, hle, hge1, hge2, hge3, hp]
        have heps : a - b = 1 ∨ a - b = -1 := by
          have : (a - b - 1) * (a - b + 1) = 0 := by linarith only [hab1]
          rcases mul_eq_zero.mp this with h | h
          · left; linarith only [h]
          · right; linarith only [h]
        rcases heps with he | he
        · have hae : a = b + 1 := by linarith only [he]
          have hde : d = c + 1 := by linarith only [he, hzero]
          have hbc : b + c = 0 := by
            have : (b + 1) * (c + 1) - b * c = 1 := by rw [← hae, ← hde]; exact hdet
            linarith only [this]
          have hce : c = -b := by linarith only [hbc]
          have hde' : d = -b + 1 := by linarith only [hde, hce]
          have h2p2' : 2 * p2 = (b + 2) * p + b * q := by
            calc 2 * p2 = (2 * a - b) * p - c * q + (a - b + c - d) * r + (2 * c + a - d) * w := h2p2
              _ = (b + 2) * p + b * q := by rw [hae, hce, hde']; ring
          have h2q2' : 2 * q2 = -b * p + (2 - b) * q := by
            calc 2 * q2 = -b * p + (2 * d - c) * q + (-a + b - c + d) * r + (a - 2 * b - d) * w := h2q2
              _ = -b * p + (2 - b) * q := by rw [hae, hce, hde']; ring
          have hb0 : b = 0 := by
            by_contra hne
            have : b ≤ -2 ∨ 2 ≤ b := by omega
            rcases this with hle' | hge'
            · nlinarith only [hp2, h2p2', hle', hp, hq]
            · nlinarith only [hq2, h2q2', hge', hp, hq]
          exact ⟨by omega, hb0, by omega, by omega⟩
        · have hae : a = b - 1 := by linarith only [he]
          have hde : d = c - 1 := by linarith only [he, hzero]
          have hbc : b + c = 0 := by
            have : (b - 1) * (c - 1) - b * c = 1 := by rw [← hae, ← hde]; exact hdet
            linarith only [this]
          have hce : c = -b := by linarith only [hbc]
          have hde' : d = -b - 1 := by linarith only [hde, hce]
          have hsum : 2 * (p2 + q2) = -2 * (p + q) := by
            calc 2 * (p2 + q2) = 2 * p2 + 2 * q2 := by ring
              _ = ((2 * a - b) * p - c * q + (a - b + c - d) * r + (2 * c + a - d) * w) +
                  (-b * p + (2 * d - c) * q + (-a + b - c + d) * r + (a - 2 * b - d) * w) := by
                    rw [h2p2, h2q2]
              _ = -2 * (p + q) := by rw [hae, hce, hde']; ring
          linarith only [hp, hq, hp2, hq2, hsum]
      -- Remaining cases: wr, wp, wq all > 0 or all < 0 — impossible in SL_2(Z) with a,d odd!
      · exfalso
        have hsign : (0 < wr ∧ 0 < wp ∧ 0 < wq) ∨ (wr < 0 ∧ wp < 0 ∧ wq < 0) := by omega
        rcases hsign with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩
        · have hc' : wr < 2 * c := by dsimp only [wr, wp] at *; omega
          have hb' : wr < -2 * b := by dsimp only [wr, wq] at *; omega
          have hbc : wr ^ 2 < 4 * (-b * c) := by nlinarith only [hs1, hc', hb']
          have had : (a + d) ^ 2 < 4 := by
            have hsq : (a + d) ^ 2 = wr ^ 2 + 4 * (a * d) := by dsimp only [wr]; ring
            linarith only [hsq, hbc, hdet]
          have haed : a + d = 0 := by
            by_contra hne
            have : 2 ≤ a + d ∨ a + d ≤ -2 := by omega
            rcases this with h | h <;> nlinarith only [had, h]
          have hdpos : 0 < d := by dsimp only [wr] at hs1; omega
          have hcge : d + 1 ≤ c := by dsimp only [wr, wp] at hs2; omega
          have hbge : d + 1 ≤ -b := by dsimp only [wr, wq] at hs3; omega
          have ha_eq : a = -d := by omega
          nlinarith only [hdet, ha_eq, hdpos, hcge, hbge]
        · have hc' : -wr < -2 * c := by dsimp only [wr, wp] at *; omega
          have hb' : -wr < 2 * b := by dsimp only [wr, wq] at *; omega
          have hbc : wr ^ 2 < 4 * (-b * c) := by nlinarith only [hs1, hc', hb']
          have had : (a + d) ^ 2 < 4 := by
            have hsq : (a + d) ^ 2 = wr ^ 2 + 4 * (a * d) := by dsimp only [wr]; ring
            linarith only [hsq, hbc, hdet]
          have haed : a + d = 0 := by
            by_contra hne
            have : 2 ≤ a + d ∨ a + d ≤ -2 := by omega
            rcases this with h | h <;> nlinarith only [had, h]
          have hdneg : d < 0 := by dsimp only [wr] at hs1; omega
          have hcge : -d + 1 ≤ -c := by dsimp only [wr, wp] at hs2; omega
          have hbge : -d + 1 ≤ b := by dsimp only [wr, wq] at hs3; omega
          have ha_eq : a = -d := by omega
          nlinarith only [hdet, ha_eq, hdneg, hcge, hbge]

private lemma poly_neg_neg {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hac : a + c < 0) (hbc : b + c < 0) :
    let U := -(a * b + a * c + b * c)
    0 < 4 * c ^ 2 * U - (U - a * c) ^ 2 := by
  dsimp only
  by_cases hab : b ≤ a
  · set x := b; set y := a - b; set z := -c - a
    have hx : 0 < x := by omega
    have hy : 0 ≤ y := by omega
    have hz : 0 < z := by omega
    have ha_e : a = x + y := by omega
    have hc_e : c = -(x + y + z) := by omega
    have hexp : 4 * c ^ 2 * -(a * b + a * c + b * c) - (-(a * b + a * c + b * c) - a * c) ^ 2 =
        4 * x ^ 3 * z + 12 * x ^ 2 * y * z + 11 * x ^ 2 * z ^ 2 + 12 * x * y ^ 2 * z +
        20 * x * y * z ^ 2 + 8 * x * z ^ 3 + 4 * y ^ 3 * z + 8 * y ^ 2 * z ^ 2 + 4 * y * z ^ 3 := by
      rw [ha_e, hc_e]; ring
    rw [hexp]; positivity
  · set x := a; set y := b - a; set z := -c - b
    have hx : 0 < x := by omega
    have hy : 0 < y := by omega
    have hz : 0 < z := by omega
    have hb_e : b = x + y := by omega
    have hc_e : c = -(x + y + z) := by omega
    have hexp : 4 * c ^ 2 * -(a * b + a * c + b * c) - (-(a * b + a * c + b * c) - a * c) ^ 2 =
        4 * x ^ 3 * y + 4 * x ^ 3 * z + 11 * x ^ 2 * y ^ 2 + 22 * x ^ 2 * y * z +
        11 * x ^ 2 * z ^ 2 + 10 * x * y ^ 3 + 28 * x * y ^ 2 * z + 26 * x * y * z ^ 2 +
        8 * x * z ^ 3 + 3 * y ^ 4 + 10 * y ^ 3 * z + 11 * y ^ 2 * z ^ 2 + 4 * y * z ^ 3 := by
      rw [hb_e, hc_e]; ring
    rw [hexp]; positivity

private lemma poly_pos_neg {a b c : ℤ} (hb : 0 < b) (hac : 0 < a + c) (hbc : b + c < 0) :
    let U := -(a * b + a * c + b * c)
    0 < 4 * a ^ 2 * U - (U - a * c) ^ 2 := by
  dsimp only
  set x := b; set y := -c - b; set z := a + c
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have ha_e : a = x + y + z := by omega
  have hc_e : c = -(x + y) := by omega
  have hexp : 4 * a ^ 2 * -(a * b + a * c + b * c) - (-(a * b + a * c + b * c) - a * c) ^ 2 =
      4 * x ^ 3 * z + 12 * x ^ 2 * y * z + 3 * x ^ 2 * z ^ 2 + 12 * x * y ^ 2 * z +
      12 * x * y * z ^ 2 + 4 * y ^ 3 * z + 8 * y ^ 2 * z ^ 2 + 4 * y * z ^ 3 := by
    rw [ha_e, hc_e]; ring
  rw [hexp]; positivity

/-- Abstract single-step descent lemma on `(a, b, c, w)` with `a > 0, b > 0, c < 0, w < 0`. -/
private lemma abstract_descent {a b c w : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : c < 0) (hw : w < 0)
    (hdet : 0 < w ^ 2 + a * b + a * c + b * c)
    (hac : a + c ≠ 0) (hbc : b + c ≠ 0)
    (ha_odd : a % 2 = 1) (hb_odd : b % 2 = 1) (hc_odd : c % 2 = 1)
    (hac_ev : (a + c) % 2 = 0) :
    ∃ k : ℤ,
      let a' := a - k * (a + c)
      let b' := b + k * (c - a - 2 * w)
      let c' := c + k * (a + c)
      ((0 < a' ∧ 0 < b' ∧ 0 < c') ∨ (a' < 0 ∧ b' < 0 ∧ c' < 0)) ∨
        |a' + c'| + |b' + c'| + |a' + b'| < |a + c| + |b + c| + |a + b| := by
  rcases lt_or_gt_of_ne hac with hac_neg | hac_pos
  · -- Case a + c < 0
    let d : ℤ := -(a + c)
    have hd : 0 < d := by omega
    let m : ℤ := a / d + 1
    have hdiv_eq : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
    have hm1 : 1 ≤ m := by
      have : 0 ≤ a / d := Int.ediv_nonneg (by omega) (by omega)
      omega
    have hrem_nonneg : 0 ≤ a % d := Int.emod_nonneg a (by omega)
    have hrem_lt : a % d < d := Int.emod_lt_of_pos a hd
    have hrem_ne0 : a % d ≠ 0 := by
      intro h0
      have hd_ev : d % 2 = 0 := by omega
      have hdiv : d * (a / d) = a := by linarith only [hdiv_eq, h0]
      have : a % 2 = 0 := by rw [← hdiv, Int.mul_emod, hd_ev]; simp
      omega
    have hrem_pos : 0 < a % d := by omega
    refine ⟨-m, ?_⟩
    dsimp only
    set a' := a - (-m) * (a + c)
    set b' := b + (-m) * (c - a - 2 * w)
    set c' := c + (-m) * (a + c)
    have hmd_eq : m * d = a - (a % d - d) := by
      dsimp only [m]; linarith only [hdiv_eq]
    have ha'_eq : a' = a % d - d := by dsimp only [a', m, d]; linarith only [hdiv_eq]
    have hc'_eq : c' = -(a % d) := by dsimp only [c', m, d]; linarith only [hdiv_eq]
    have ha'_neg : a' < 0 := by omega
    have hc'_neg : c' < 0 := by omega
    have ha'_gt : a + c < a' := by omega
    have hc'_gt : a + c < c' := by omega
    have hsum' : a' + c' = a + c := by dsimp only [a', c']; ring
    by_cases hb'_neg : b' < 0
    · left; right; exact ⟨ha'_neg, hb'_neg, hc'_neg⟩
    · right
      have hb'_nonneg : 0 ≤ b' := by omega
      rw [hsum']
      have hab_pos : 0 < a + b := by omega
      rcases lt_or_gt_of_ne hbc with hbc_neg | hbc_pos
      · -- Quadrant (-1, -1): a + c < 0, b + c < 0
        rw [abs_of_neg hbc_neg, abs_of_pos hab_pos]
        have hb'_lt : b' < -c := by
          by_cases hsign : 0 ≤ c - a - 2 * w
          · dsimp only [b']; nlinarith only [hm1, hsign, hbc_neg]
          · have hpos : 0 < a - c + 2 * w := by omega
            have hmd_lt : m * d < -c := by
              have h1 : m * d = -c - a % d := by dsimp only [d] at hmd_eq; linarith only [hmd_eq]
              linarith only [h1, hrem_pos]
            have hmul : a * b + 2 * a * c + b * c + 2 * c * w < (-c - b') * d := by
              have heq1 : (-c - b') * d = -(b + c) * d - (m * d) * (a - c + 2 * w) := by
                dsimp only [b', d]; ring
              have heq2 : -(b + c) * d - (-c) * (a - c + 2 * w) =
                  a * b + 2 * a * c + b * c + 2 * c * w := by
                dsimp only [d]; ring
              nlinarith only [heq1, heq2, hmd_lt, hpos]
            set U := -(a * b + a * c + b * c)
            have hU_lt : U < w ^ 2 := by dsimp only [U]; linarith only [hdet]
            have hpoly : 0 < 4 * c ^ 2 * U - (U - a * c) ^ 2 :=
              poly_neg_neg ha hb hac_neg hbc_neg
            have hcw : 0 < 2 * c * w - (U - a * c) := by
              have hc2 : 0 < 4 * c ^ 2 := by nlinarith only [hc]
              have hsq : (U - a * c) ^ 2 < (2 * c * w) ^ 2 := by
                have : (2 * c * w) ^ 2 = 4 * c ^ 2 * w ^ 2 := by ring
                nlinarith only [this, hU_lt, hpoly, hc2]
              have hpos_cw : 0 < 2 * c * w := by nlinarith only [hc, hw]
              nlinarith only [hsq, hpos_cw]
            have hgoal_mul : 0 < (-c - b') * d := by dsimp only [U] at hcw; linarith only [hmul, hcw]
            nlinarith only [hgoal_mul, hd]
        have h1 : (b' + c') + (a' + b') < a - c := by linarith only [hb'_lt, hsum']
        have h2 : (b' + c') - (a' + b') < a - c := by omega
        have h3 : -(b' + c') + (a' + b') < a - c := by omega
        have h4 : -(b' + c') - (a' + b') < a - c := by omega
        have hsum_abs : |b' + c'| + |a' + b'| < a - c := by
          rcases le_or_gt 0 (b' + c') with hbc1 | hbc1 <;>
          rcases le_or_gt 0 (a' + b') with hab1 | hab1
          · rw [abs_of_nonneg hbc1, abs_of_nonneg hab1]; exact h1
          · rw [abs_of_nonneg hbc1, abs_of_neg hab1]; exact h2
          · rw [abs_of_neg hbc1, abs_of_nonneg hab1]; exact h3
          · rw [abs_of_neg hbc1, abs_of_neg hab1]; exact h4
        linarith only [hsum_abs]
      · -- Quadrant (-1, +1): a + c < 0, b + c > 0
        rw [abs_of_pos hbc_pos, abs_of_pos hab_pos]
        have hw_big : 0 < c - a - 2 * w := by
          have hid : 4 * w ^ 2 - (a - c) ^ 2 =
              4 * (w ^ 2 + a * b + a * c + b * c) + (-(a + c)) * (3 * b + (b + c) + a) := by ring
          have hpos : 0 < 4 * w ^ 2 - (a - c) ^ 2 := by
            nlinarith only [hid, hdet, hac_neg, ha, hb, hbc_pos]
          nlinarith only [hpos, ha, hc, hw]
        have hb'_lt : b' < b := by dsimp only [b']; nlinarith only [hm1, hw_big]
        have h1 : (b' + c') + (a' + b') < (b + c) + (a + b) := by linarith only [hb'_lt, hsum']
        have h2 : (b' + c') - (a' + b') < (b + c) + (a + b) := by omega
        have h3 : -(b' + c') + (a' + b') < (b + c) + (a + b) := by omega
        have h4 : -(b' + c') - (a' + b') < (b + c) + (a + b) := by omega
        have hsum_abs : |b' + c'| + |a' + b'| < (b + c) + (a + b) := by
          rcases le_or_gt 0 (b' + c') with hbc1 | hbc1 <;>
          rcases le_or_gt 0 (a' + b') with hab1 | hab1
          · rw [abs_of_nonneg hbc1, abs_of_nonneg hab1]; exact h1
          · rw [abs_of_nonneg hbc1, abs_of_neg hab1]; exact h2
          · rw [abs_of_neg hbc1, abs_of_nonneg hab1]; exact h3
          · rw [abs_of_neg hbc1, abs_of_neg hab1]; exact h4
        linarith only [hsum_abs]
  · -- Case a + c > 0
    let d : ℤ := a + c
    have hd : 0 < d := hac_pos
    have hdiv_eq : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
    rcases lt_or_gt_of_ne hbc with hbc_neg | hbc_pos
    · -- Quadrant (+1, -1): a + c > 0, b + c < 0
      let k : ℤ := a / d
      have hrem_nonneg : 0 ≤ a % d := Int.emod_nonneg a (by omega)
      have hrem_lt : a % d < d := Int.emod_lt_of_pos a hd
      have hrem_ne0 : a % d ≠ 0 := by
        intro h0
        have hdiv : d * k = a := by linarith only [hdiv_eq, h0]
        have : a % 2 = 0 := by rw [← hdiv, Int.mul_emod, hac_ev]; simp
        omega
      have hrem_pos : 0 < a % d := by omega
      have hk1 : 1 ≤ k := by
        have hgt : d < a := by omega
        nlinarith only [hdiv_eq, hrem_lt, hgt, hd]
      refine ⟨k, ?_⟩
      dsimp only
      set a' := a - k * (a + c)
      set b' := b + k * (c - a - 2 * w)
      set c' := c + k * (a + c)
      have ha'_eq : a' = a % d := by dsimp only [a', k, d]; linarith only [hdiv_eq]
      have hc'_eq : c' = d - a % d := by dsimp only [c', k, d]; linarith only [hdiv_eq]
      have ha'_pos : 0 < a' := by omega
      have hc'_pos : 0 < c' := by omega
      have ha'_lt : a' < d := by omega
      have hc'_lt : c' < d := by omega
      have hsum' : a' + c' = a + c := by dsimp only [a', c']; ring
      by_cases hb'_pos : 0 < b'
      · left; left; exact ⟨ha'_pos, hb'_pos, hc'_pos⟩
      · right
        have hb'_nonpos : b' ≤ 0 := by omega
        rw [hsum', abs_of_neg hbc_neg, abs_of_pos (by omega : 0 < a + b)]
        have hb'_gt : -a < b' := by
          by_cases hsign : 0 ≤ c - a - 2 * w
          · dsimp only [b']; nlinarith only [hk1, hsign, ha, hb]
          · have hpos : 0 < a - c + 2 * w := by omega
            have hkd_lt : k * d < a := by dsimp only [k]; linarith only [hdiv_eq, hrem_pos]
            have hmul : a * b + 2 * a * c + b * c - 2 * a * w < (b' + a) * d := by
              have heq1 : (b' + a) * d = (a + b) * d - (k * d) * (a - c + 2 * w) := by
                dsimp only [b', d]; ring
              have heq2 : (a + b) * d - a * (a - c + 2 * w) =
                  a * b + 2 * a * c + b * c - 2 * a * w := by
                dsimp only [d]; ring
              nlinarith only [heq1, heq2, hkd_lt, hpos]
            set U := -(a * b + a * c + b * c)
            have hU_lt : U < w ^ 2 := by dsimp only [U]; linarith only [hdet]
            have hpoly : 0 < 4 * a ^ 2 * U - (U - a * c) ^ 2 :=
              poly_pos_neg hb hac_pos hbc_neg
            have haw : 0 < -2 * a * w - (U - a * c) := by
              have ha2 : 0 < 4 * a ^ 2 := by nlinarith only [ha]
              have hsq : (U - a * c) ^ 2 < (-2 * a * w) ^ 2 := by
                have : (-2 * a * w) ^ 2 = 4 * a ^ 2 * w ^ 2 := by ring
                nlinarith only [this, hU_lt, hpoly, ha2]
              have hpos_aw : 0 < -2 * a * w := by nlinarith only [ha, hw]
              nlinarith only [hsq, hpos_aw]
            have hgoal_mul : 0 < (b' + a) * d := by dsimp only [U] at haw; linarith only [hmul, haw]
            nlinarith only [hgoal_mul, hd]
        have h1 : (b' + c') + (a' + b') < a - c := by omega
        have h2 : (b' + c') - (a' + b') < a - c := by omega
        have h3 : -(b' + c') + (a' + b') < a - c := by omega
        have h4 : -(b' + c') - (a' + b') < a - c := by linarith only [hb'_gt, hsum']
        have hsum_abs : |b' + c'| + |a' + b'| < a - c := by
          rcases le_or_gt 0 (b' + c') with hbc1 | hbc1 <;>
          rcases le_or_gt 0 (a' + b') with hab1 | hab1
          · rw [abs_of_nonneg hbc1, abs_of_nonneg hab1]; exact h1
          · rw [abs_of_nonneg hbc1, abs_of_neg hab1]; exact h2
          · rw [abs_of_neg hbc1, abs_of_nonneg hab1]; exact h3
          · rw [abs_of_neg hbc1, abs_of_neg hab1]; exact h4
        linarith only [hsum_abs]
    · -- Quadrant (+1, +1): a + c > 0, b + c > 0
      by_cases hsign : 0 ≤ c - a - 2 * w
      · let k : ℤ := a / d
        have hrem_nonneg : 0 ≤ a % d := Int.emod_nonneg a (by omega)
        have hrem_lt : a % d < d := Int.emod_lt_of_pos a hd
        have hrem_ne0 : a % d ≠ 0 := by
          intro h0
          have hdiv : d * k = a := by linarith only [hdiv_eq, h0]
          have : a % 2 = 0 := by rw [← hdiv, Int.mul_emod, hac_ev]; simp
          omega
        have hrem_pos : 0 < a % d := by omega
        have hk1 : 1 ≤ k := by
          have hgt : d < a := by omega
          nlinarith only [hdiv_eq, hrem_lt, hgt, hd]
        refine ⟨k, ?_⟩
        dsimp only
        left; left
        refine ⟨by dsimp only [k, d]; linarith only [hdiv_eq, hrem_pos],
          by nlinarith only [hk1, hsign, hb],
          by dsimp only [k, d]; linarith only [hdiv_eq, hrem_lt]⟩
      · refine ⟨1, ?_⟩
        dsimp only
        right
        rw [show a - 1 * (a + c) + (c + 1 * (a + c)) = a + c by ring,
            abs_of_pos hbc_pos, abs_of_pos (by omega : 0 < a + b)]
        set y' := b + 1 * (c - a - 2 * w) + (c + 1 * (a + c))
        set z' := a - 1 * (a + c) + (b + 1 * (c - a - 2 * w))
        have h1 : y' + z' < (b + c) + (a + b) := by dsimp only [y', z']; omega
        have h2 : y' - z' < (b + c) + (a + b) := by dsimp only [y', z']; omega
        have h3 : -y' + z' < (b + c) + (a + b) := by dsimp only [y', z']; omega
        have h4 : -y' - z' < (b + c) + (a + b) := by dsimp only [y', z']; omega
        have hsum_abs : |y'| + |z'| < (b + c) + (a + b) := by
          rcases le_or_gt 0 y' with hy1 | hy1 <;> rcases le_or_gt 0 z' with hz1 | hz1
          · rw [abs_of_nonneg hy1, abs_of_nonneg hz1]; exact h1
          · rw [abs_of_nonneg hy1, abs_of_neg hz1]; exact h2
          · rw [abs_of_neg hy1, abs_of_nonneg hz1]; exact h3
          · rw [abs_of_neg hy1, abs_of_neg hz1]; exact h4
        linarith only [hsum_abs]

private def Mat2.measure (M : Mat2) : ℕ :=
  (M.p + M.r).natAbs + (M.q + M.r).natAbs + (M.p + M.q).natAbs

private lemma Mat2.measure_cast (M : Mat2) :
    (M.measure : ℤ) = |M.p + M.r| + |M.q + M.r| + |M.p + M.q| := by
  unfold Mat2.measure
  simp

/-- Existence: every odd-state matrix can be right-multiplied by `γ ∈ Γ(2)` to a reduced one. -/
private lemma existence_gamma2 {N : ℕ} (hN : N % 2 = 1) (M : Mat2) (hM : M.isOddState N) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧
      a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 1 ∧
      (M.mulRight a b c d).isReduced := by
  suffices h : ∀ n : ℕ, ∀ M : Mat2, M.isOddState N → M.measure = n →
      ∃ a b c d : ℤ, a * d - b * c = 1 ∧
        a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 1 ∧
        (M.mulRight a b c d).isReduced by
    exact h M.measure M hM rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hM hmeas
    -- Check if already reduced or negated is reduced
    by_cases hred : M.isReduced
    · exact ⟨1, 0, 0, 1, by ring, by omega, by omega, by omega, by omega, by
        simpa [Mat2.mulRight] using hred⟩
    by_cases hneg_red : (M.mulRight (-1) 0 0 (-1)).isReduced
    · exact ⟨-1, 0, 0, -1, by ring, by omega, by omega, by omega, by omega, hneg_red⟩
    -- Helper: lift a single Γ(2)-step to the full result via strong induction
    have hlift : ∀ (a1 b1 c1 d1 : ℤ),
        a1 * d1 - b1 * c1 = 1 → a1 % 2 = 1 → b1 % 2 = 0 → c1 % 2 = 0 → d1 % 2 = 1 →
        let M1 := M.mulRight a1 b1 c1 d1
        (M1.isReduced ∨ (M1.mulRight (-1) 0 0 (-1)).isReduced ∨ M1.measure < n) →
        ∃ a b c d : ℤ, a * d - b * c = 1 ∧
          a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 1 ∧
          (M.mulRight a b c d).isReduced := by
      intro a1 b1 c1 d1 hdet1 ha1 hb1 hc1 hd1 M1 hgoal
      have hM1 : M1.isOddState N := Mat2.oddState_mulRight_gamma2 hM hdet1 ha1 hb1 hc1 hd1
      rcases hgoal with h1 | h2 | hlt
      · exact ⟨a1, b1, c1, d1, hdet1, ha1, hb1, hc1, hd1, h1⟩
      · refine ⟨-a1, -b1, -c1, -d1, by nlinarith, by omega, by omega, by omega, by omega, ?_⟩
        rw [show M.mulRight (-a1) (-b1) (-c1) (-d1) = M1.mulRight (-1) 0 0 (-1) by
          dsimp only [M1]; rw [Mat2.mulRight_mulRight]; congr 1 <;> ring]
        exact h2
      · obtain ⟨a2, b2, c2, d2, hdet2, ha2, hb2, hc2, hd2, hred2⟩ := ih M1.measure hlt M1 hM1 rfl
        refine ⟨a1 * a2 + b1 * c2, a1 * b2 + b1 * d2, c1 * a2 + d1 * c2, c1 * b2 + d1 * d2,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · calc (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) -
              (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)
              = (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) := by ring
            _ = 1 * 1 := by rw [hdet1, hdet2]
            _ = 1 := one_mul 1
        · rw [(int_mod2_lin ha1 hb1 ha2 hc2).1]; decide
        · rw [(int_mod2_lin ha1 hb1 hb2 hd2).1]; decide
        · rw [(int_mod2_lin hc1 hd1 ha2 hc2).1]; decide
        · rw [(int_mod2_lin hc1 hd1 hb2 hd2).1]; decide
        · rw [← Mat2.mulRight_mulRight]; exact hred2
    -- Basic parity facts for M.p, M.q, M.r, M.w
    rcases hM with ⟨hdetN, hP, hC, hA, hS⟩
    have hp_odd : M.p % 2 = 1 := by unfold Mat2.p; omega
    have hq_odd : M.q % 2 = 1 := by unfold Mat2.q; omega
    have hr_odd : M.r % 2 = 1 := by unfold Mat2.r; omega
    have hw_odd : M.w % 2 = 1 := by unfold Mat2.w; omega
    have hpr_ne : M.p + M.r ≠ 0 := by unfold Mat2.p Mat2.r; omega
    have hqr_ne : M.q + M.r ≠ 0 := by unfold Mat2.q Mat2.r; omega
    have hpq_ne : M.p + M.q ≠ 0 := by unfold Mat2.p Mat2.q; omega
    have hdet4 : 0 < M.w ^ 2 + M.p * M.q + M.p * M.r + M.q * M.r := by
      rw [Mat2.pqr_identity, hdetN]; omega
    -- WLOG reduce to a matrix M0 (either M or -M) with two of (p,q,r) > 0 and one < 0
    have hneg_pqr : (M.mulRight (-1) 0 0 (-1)).p = -M.p ∧
        (M.mulRight (-1) 0 0 (-1)).q = -M.q ∧
        (M.mulRight (-1) 0 0 (-1)).r = -M.r ∧
        (M.mulRight (-1) 0 0 (-1)).w = -M.w := by
      unfold Mat2.p Mat2.q Mat2.r Mat2.w Mat2.mulRight; refine ⟨by ring, by ring, by ring, by ring⟩
    -- Helper: given a matrix M0 with two positive and one negative among (p,q,r), take one step
    have hstep_two_pos : ∀ M0 : Mat2, M0.isOddState N → M0.measure = n →
        ((0 < M0.p ∧ 0 < M0.q ∧ M0.r < 0) ∨
         (0 < M0.r ∧ 0 < M0.q ∧ M0.p < 0) ∨
         (0 < M0.p ∧ 0 < M0.r ∧ M0.q < 0)) →
        ∃ a1 b1 c1 d1 : ℤ, a1 * d1 - b1 * c1 = 1 ∧
          a1 % 2 = 1 ∧ b1 % 2 = 0 ∧ c1 % 2 = 0 ∧ d1 % 2 = 1 ∧
          let M1 := M0.mulRight a1 b1 c1 d1
          (M1.isReduced ∨ (M1.mulRight (-1) 0 0 (-1)).isReduced ∨ M1.measure < n) := by
      intro M0 hM0 hmeas0 hcases
      rcases hM0 with ⟨hdet0, hP0, hC0, hA0, hS0⟩
      have hp0 : M0.p % 2 = 1 := by unfold Mat2.p; omega
      have hq0 : M0.q % 2 = 1 := by unfold Mat2.q; omega
      have hr0 : M0.r % 2 = 1 := by unfold Mat2.r; omega
      have hw0 : M0.w % 2 = 1 := by unfold Mat2.w; omega
      have hpr0 : M0.p + M0.r ≠ 0 := by unfold Mat2.p Mat2.r; omega
      have hqr0 : M0.q + M0.r ≠ 0 := by unfold Mat2.q Mat2.r; omega
      have hpq0 : M0.p + M0.q ≠ 0 := by unfold Mat2.p Mat2.q; omega
      have hd0 : 0 < M0.w ^ 2 + M0.p * M0.q + M0.p * M0.r + M0.q * M0.r := by
        rw [Mat2.pqr_identity, hdet0]; omega
      have hw_ne0 : M0.w ≠ 0 := by omega
      -- Six symmetry cases corresponding to T1(k), T2(k), T1(-k), P(-k), P(k), T2(-k):
      rcases hcases with ⟨hp, hq, hr⟩ | ⟨hr, hq, hp⟩ | ⟨hp, hr, hq⟩
      · rcases lt_or_gt_of_ne hw_ne0 with hw_neg | hw_pos
        · -- Case 1: r < 0, w < 0 -> T1(k) = (1, 2k, 0, 1)
          obtain ⟨k, hk⟩ := abstract_descent hp hq hr hw_neg hd0 hpr0 hqr0 hp0 hq0 hr0 (by omega)
          refine ⟨1, 2 * k, 0, 1, by ring, by omega, by omega, by omega, by omega, ?_⟩
          set M1 := M0.mulRight 1 (2 * k) 0 1
          have hp1 : M1.p = M0.p - k * (M0.p + M0.r) := by
            simp only [M1, Mat2.p, Mat2.r, Mat2.mulRight]; ring
          have hq1 : M1.q = M0.q + k * (M0.r - M0.p - 2 * M0.w) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.r, Mat2.w, Mat2.mulRight]; ring
          have hr1 : M1.r = M0.r + k * (M0.p + M0.r) := by
            simp only [M1, Mat2.p, Mat2.r, Mat2.mulRight]; ring
          rcases hk with (hpos | hneg) | hlt
          · left; rw [Mat2.isReduced_iff, hp1, hq1, hr1]; exact hpos
          · right; left
            rw [Mat2.isReduced_iff]
            have hp' : (M1.mulRight (-1) 0 0 (-1)).p = -M1.p := by
              unfold Mat2.p Mat2.mulRight; ring
            have hq' : (M1.mulRight (-1) 0 0 (-1)).q = -M1.q := by
              unfold Mat2.q Mat2.mulRight; ring
            have hr' : (M1.mulRight (-1) 0 0 (-1)).r = -M1.r := by
              unfold Mat2.r Mat2.mulRight; ring
            rw [hp', hq', hr', hp1, hq1, hr1]; omega
          · right; right
            have h1 : (M1.measure : ℤ) < (M0.measure : ℤ) := by
              rw [Mat2.measure_cast, Mat2.measure_cast, hp1, hq1, hr1]
              linarith
            omega
        · -- Case 2: r < 0, w > 0 -> T2(k) = (1, 0, 2k, 1) with (a,b,c,w) = (q,p,r,-w)
          obtain ⟨k, hk⟩ := abstract_descent hq hp hr (by omega : -M0.w < 0)
            (by linarith) hqr0 hpr0 hq0 hp0 hr0 (by omega)
          refine ⟨1, 0, 2 * k, 1, by ring, by omega, by omega, by omega, by omega, ?_⟩
          set M1 := M0.mulRight 1 0 (2 * k) 1
          have hq1 : M1.q = M0.q - k * (M0.q + M0.r) := by
            simp only [M1, Mat2.q, Mat2.r, Mat2.mulRight]; ring
          have hp1 : M1.p = M0.p + k * (M0.r - M0.q - 2 * (-M0.w)) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.r, Mat2.w, Mat2.mulRight]; ring
          have hr1 : M1.r = M0.r + k * (M0.q + M0.r) := by
            simp only [M1, Mat2.q, Mat2.r, Mat2.mulRight]; ring
          rcases hk with (hpos | hneg) | hlt
          · left; rw [Mat2.isReduced_iff, hp1, hq1, hr1]; exact ⟨hpos.2.1, hpos.1, hpos.2.2⟩
          · right; left
            rw [Mat2.isReduced_iff]
            have hp' : (M1.mulRight (-1) 0 0 (-1)).p = -M1.p := by unfold Mat2.p Mat2.mulRight; ring
            have hq' : (M1.mulRight (-1) 0 0 (-1)).q = -M1.q := by unfold Mat2.q Mat2.mulRight; ring
            have hr' : (M1.mulRight (-1) 0 0 (-1)).r = -M1.r := by unfold Mat2.r Mat2.mulRight; ring
            rw [hp', hq', hr', hp1, hq1, hr1]; omega
          · right; right
            have h1 : (M1.measure : ℤ) < (M0.measure : ℤ) := by
              rw [Mat2.measure_cast, Mat2.measure_cast, hp1, hq1, hr1]
              have e1 : M0.p + M0.q = M0.q + M0.p := add_comm _ _
              have e2 : (M0.p + k * (M0.r - M0.q - 2 * -M0.w)) + (M0.q - k * (M0.q + M0.r)) =
                  (M0.q - k * (M0.q + M0.r)) + (M0.p + k * (M0.r - M0.q - 2 * -M0.w)) := add_comm _ _
              rw [e1, e2]; linarith
            omega
      · rcases lt_or_gt_of_ne hw_ne0 with hw_neg | hw_pos
        · -- Case 4: p < 0, w < 0 -> P(-k) = (1+2k, 2k, -2k, 1-2k) with (a,b,c,w) = (q,r,p,w)
          obtain ⟨k, hk⟩ := abstract_descent hq hr hp hw_neg (by linarith)
            (by omega) (by omega) hq0 hr0 hp0 (by omega)
          refine ⟨1 + 2 * k, 2 * k, -2 * k, 1 - 2 * k, by ring,
            by omega, by omega, by omega, by omega, ?_⟩
          set M1 := M0.mulRight (1 + 2 * k) (2 * k) (-2 * k) (1 - 2 * k)
          have hq1 : M1.q = M0.q - k * (M0.q + M0.p) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.mulRight]; ring
          have hr1 : M1.r = M0.r + k * (M0.p - M0.q - 2 * M0.w) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.r, Mat2.w, Mat2.mulRight]; ring
          have hp1 : M1.p = M0.p + k * (M0.q + M0.p) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.mulRight]; ring
          rcases hk with (hpos | hneg) | hlt
          · left; rw [Mat2.isReduced_iff, hp1, hq1, hr1]; exact ⟨hpos.2.2, hpos.1, hpos.2.1⟩
          · right; left
            rw [Mat2.isReduced_iff]
            have hp' : (M1.mulRight (-1) 0 0 (-1)).p = -M1.p := by unfold Mat2.p Mat2.mulRight; ring
            have hq' : (M1.mulRight (-1) 0 0 (-1)).q = -M1.q := by unfold Mat2.q Mat2.mulRight; ring
            have hr' : (M1.mulRight (-1) 0 0 (-1)).r = -M1.r := by unfold Mat2.r Mat2.mulRight; ring
            rw [hp', hq', hr', hp1, hq1, hr1]; omega
          · right; right
            have h1 : (M1.measure : ℤ) < (M0.measure : ℤ) := by
              rw [Mat2.measure_cast, Mat2.measure_cast, hp1, hq1, hr1]
              have e1 : M0.p + M0.q = M0.q + M0.p := add_comm _ _
              have e2 : M0.p + M0.r = M0.r + M0.p := add_comm _ _
              have e3 : M0.q + M0.r = M0.q + M0.r := rfl
              have e4 : M0.p + k * (M0.q + M0.p) + (M0.r + k * (M0.p - M0.q - 2 * M0.w)) =
                  (M0.r + k * (M0.p - M0.q - 2 * M0.w)) + (M0.p + k * (M0.q + M0.p)) := add_comm _ _
              have e5 : M0.p + k * (M0.q + M0.p) + (M0.q - k * (M0.q + M0.p)) =
                  (M0.q - k * (M0.q + M0.p)) + (M0.p + k * (M0.q + M0.p)) := add_comm _ _
              rw [e1, e2, e4, e5]; linarith
            omega
        · -- Case 3: p < 0, w > 0 -> T1(-k) = (1, -2k, 0, 1) with (a,b,c,w) = (r,q,p,-w)
          obtain ⟨k, hk⟩ := abstract_descent hr hq hp (by omega : -M0.w < 0) (by linarith)
            (by omega) (by omega) hr0 hq0 hp0 (by omega)
          refine ⟨1, -2 * k, 0, 1, by ring, by omega, by omega, by omega, by omega, ?_⟩
          set M1 := M0.mulRight 1 (-2 * k) 0 1
          have hr1 : M1.r = M0.r - k * (M0.r + M0.p) := by
            simp only [M1, Mat2.p, Mat2.r, Mat2.mulRight]; ring
          have hq1 : M1.q = M0.q + k * (M0.p - M0.r - 2 * (-M0.w)) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.r, Mat2.w, Mat2.mulRight]; ring
          have hp1 : M1.p = M0.p + k * (M0.r + M0.p) := by
            simp only [M1, Mat2.p, Mat2.r, Mat2.mulRight]; ring
          rcases hk with (hpos | hneg) | hlt
          · left; rw [Mat2.isReduced_iff, hp1, hq1, hr1]; exact ⟨hpos.2.2, hpos.2.1, hpos.1⟩
          · right; left
            rw [Mat2.isReduced_iff]
            have hp' : (M1.mulRight (-1) 0 0 (-1)).p = -M1.p := by unfold Mat2.p Mat2.mulRight; ring
            have hq' : (M1.mulRight (-1) 0 0 (-1)).q = -M1.q := by unfold Mat2.q Mat2.mulRight; ring
            have hr' : (M1.mulRight (-1) 0 0 (-1)).r = -M1.r := by unfold Mat2.r Mat2.mulRight; ring
            rw [hp', hq', hr', hp1, hq1, hr1]; omega
          · right; right
            have h1 : (M1.measure : ℤ) < (M0.measure : ℤ) := by
              rw [Mat2.measure_cast, Mat2.measure_cast, hp1, hq1, hr1]
              have e1 : M0.p + M0.r = M0.r + M0.p := add_comm _ _
              have e2 : M0.q + M0.r = M0.r + M0.q := add_comm _ _
              have e3 : M0.p + M0.q = M0.q + M0.p := add_comm _ _
              have e4 : M0.p + k * (M0.r + M0.p) + (M0.r - k * (M0.r + M0.p)) =
                  (M0.r - k * (M0.r + M0.p)) + (M0.p + k * (M0.r + M0.p)) := add_comm _ _
              have e5 : M0.q + k * (M0.p - M0.r - 2 * (-M0.w)) + (M0.r - k * (M0.r + M0.p)) =
                  (M0.r - k * (M0.r + M0.p)) + (M0.q + k * (M0.p - M0.r - 2 * (-M0.w))) := add_comm _ _
              have e6 : M0.p + k * (M0.r + M0.p) + (M0.q + k * (M0.p - M0.r - 2 * (-M0.w))) =
                  (M0.q + k * (M0.p - M0.r - 2 * (-M0.w))) + (M0.p + k * (M0.r + M0.p)) := add_comm _ _
              rw [e1, e2, e3, e4, e5, e6]; linarith
            omega
      · rcases lt_or_gt_of_ne hw_ne0 with hw_neg | hw_pos
        · -- Case 6: q < 0, w < 0 -> T2(-k) = (1, 0, -2k, 1) with (a,b,c,w) = (r,p,q,w)
          obtain ⟨k, hk⟩ := abstract_descent hr hp hq hw_neg (by linarith)
            (by omega) (by omega) hr0 hp0 hq0 (by omega)
          refine ⟨1, 0, -2 * k, 1, by ring, by omega, by omega, by omega, by omega, ?_⟩
          set M1 := M0.mulRight 1 0 (-2 * k) 1
          have hr1 : M1.r = M0.r - k * (M0.r + M0.q) := by
            simp only [M1, Mat2.q, Mat2.r, Mat2.mulRight]; ring
          have hp1 : M1.p = M0.p + k * (M0.q - M0.r - 2 * M0.w) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.r, Mat2.w, Mat2.mulRight]; ring
          have hq1 : M1.q = M0.q + k * (M0.r + M0.q) := by
            simp only [M1, Mat2.q, Mat2.r, Mat2.mulRight]; ring
          rcases hk with (hpos | hneg) | hlt
          · left; rw [Mat2.isReduced_iff, hp1, hq1, hr1]; exact ⟨hpos.2.1, hpos.2.2, hpos.1⟩
          · right; left
            rw [Mat2.isReduced_iff]
            have hp' : (M1.mulRight (-1) 0 0 (-1)).p = -M1.p := by unfold Mat2.p Mat2.mulRight; ring
            have hq' : (M1.mulRight (-1) 0 0 (-1)).q = -M1.q := by unfold Mat2.q Mat2.mulRight; ring
            have hr' : (M1.mulRight (-1) 0 0 (-1)).r = -M1.r := by unfold Mat2.r Mat2.mulRight; ring
            rw [hp', hq', hr', hp1, hq1, hr1]; omega
          · right; right
            have h1 : (M1.measure : ℤ) < (M0.measure : ℤ) := by
              rw [Mat2.measure_cast, Mat2.measure_cast, hp1, hq1, hr1]
              have e1 : M0.p + M0.r = M0.r + M0.p := add_comm _ _
              have e2 : M0.q + M0.r = M0.r + M0.q := add_comm _ _
              have e3 : M0.p + k * (M0.q - M0.r - 2 * M0.w) + (M0.r - k * (M0.r + M0.q)) =
                  (M0.r - k * (M0.r + M0.q)) + (M0.p + k * (M0.q - M0.r - 2 * M0.w)) := add_comm _ _
              have e4 : M0.q + k * (M0.r + M0.q) + (M0.r - k * (M0.r + M0.q)) =
                  (M0.r - k * (M0.r + M0.q)) + (M0.q + k * (M0.r + M0.q)) := add_comm _ _
              rw [e1, e2, e3, e4]; linarith
            omega
        · -- Case 5: q < 0, w > 0 -> P(k) = (1-2k, -2k, 2k, 1+2k) with (a,b,c,w) = (p,r,q,-w)
          obtain ⟨k, hk⟩ := abstract_descent hp hr hq (by omega : -M0.w < 0) (by linarith)
            (by omega) (by omega) hp0 hr0 hq0 (by omega)
          refine ⟨1 - 2 * k, -2 * k, 2 * k, 1 + 2 * k, by ring,
            by omega, by omega, by omega, by omega, ?_⟩
          set M1 := M0.mulRight (1 - 2 * k) (-2 * k) (2 * k) (1 + 2 * k)
          have hp1 : M1.p = M0.p - k * (M0.p + M0.q) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.mulRight]; ring
          have hr1 : M1.r = M0.r + k * (M0.q - M0.p - 2 * (-M0.w)) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.r, Mat2.w, Mat2.mulRight]; ring
          have hq1 : M1.q = M0.q + k * (M0.p + M0.q) := by
            simp only [M1, Mat2.p, Mat2.q, Mat2.mulRight]; ring
          rcases hk with (hpos | hneg) | hlt
          · left; rw [Mat2.isReduced_iff, hp1, hq1, hr1]; exact ⟨hpos.1, hpos.2.2, hpos.2.1⟩
          · right; left
            rw [Mat2.isReduced_iff]
            have hp' : (M1.mulRight (-1) 0 0 (-1)).p = -M1.p := by unfold Mat2.p Mat2.mulRight; ring
            have hq' : (M1.mulRight (-1) 0 0 (-1)).q = -M1.q := by unfold Mat2.q Mat2.mulRight; ring
            have hr' : (M1.mulRight (-1) 0 0 (-1)).r = -M1.r := by unfold Mat2.r Mat2.mulRight; ring
            rw [hp', hq', hr', hp1, hq1, hr1]; omega
          · right; right
            have h1 : (M1.measure : ℤ) < (M0.measure : ℤ) := by
              rw [Mat2.measure_cast, Mat2.measure_cast, hp1, hq1, hr1]
              have e1 : M0.q + M0.r = M0.r + M0.q := add_comm _ _
              have e2 : M0.q + k * (M0.p + M0.q) + (M0.r + k * (M0.q - M0.p - 2 * (-M0.w))) =
                  (M0.r + k * (M0.q - M0.p - 2 * (-M0.w))) + (M0.q + k * (M0.p + M0.q)) := add_comm _ _
              rw [e1, e2]; linarith
            omega
    -- Split by whether M already has two positives, or -M has two positives
    have hnot_all_pos : ¬ (0 < M.p ∧ 0 < M.q ∧ 0 < M.r) := by
      rwa [← Mat2.isReduced_iff]
    have hnot_all_neg : ¬ (M.p < 0 ∧ M.q < 0 ∧ M.r < 0) := by
      intro h
      apply hneg_red
      rw [Mat2.isReduced_iff, hneg_pqr.1, hneg_pqr.2.1, hneg_pqr.2.2.1]
      omega
    have hsigns : ((0 < M.p ∧ 0 < M.q ∧ M.r < 0) ∨
        (0 < M.r ∧ 0 < M.q ∧ M.p < 0) ∨ (0 < M.p ∧ 0 < M.r ∧ M.q < 0)) ∨
        ((0 < -M.p ∧ 0 < -M.q ∧ -M.r < 0) ∨
        (0 < -M.r ∧ 0 < -M.q ∧ -M.p < 0) ∨ (0 < -M.p ∧ 0 < -M.r ∧ -M.q < 0)) := by
      have : M.p ≠ 0 ∧ M.q ≠ 0 ∧ M.r ≠ 0 := ⟨by omega, by omega, by omega⟩
      omega
    rcases hsigns with hM_pos | hM_neg
    · obtain ⟨a1, b1, c1, d1, hdet1, ha1, hb1, hc1, hd1, hgoal⟩ :=
        hstep_two_pos M ⟨hdetN, hP, hC, hA, hS⟩ hmeas hM_pos
      exact hlift a1 b1 c1 d1 hdet1 ha1 hb1 hc1 hd1 hgoal
    · set M0 := M.mulRight (-1) 0 0 (-1)
      have hM0 : M0.isOddState N :=
        Mat2.oddState_mulRight_gamma2 ⟨hdetN, hP, hC, hA, hS⟩ (by ring)
          (by omega) (by omega) (by omega) (by omega)
      have hmeas0 : M0.measure = n := by
        rw [← hmeas]
        have : (M0.measure : ℤ) = (M.measure : ℤ) := by
          rw [Mat2.measure_cast, Mat2.measure_cast, hneg_pqr.1, hneg_pqr.2.1, hneg_pqr.2.2.1]
          rw [show -M.p + -M.r = -(M.p + M.r) by ring,
              show -M.q + -M.r = -(M.q + M.r) by ring,
              show -M.p + -M.q = -(M.p + M.q) by ring, abs_neg, abs_neg, abs_neg]
        exact_mod_cast this
      have hM0_pos : (0 < M0.p ∧ 0 < M0.q ∧ M0.r < 0) ∨
          (0 < M0.r ∧ 0 < M0.q ∧ M0.p < 0) ∨ (0 < M0.p ∧ 0 < M0.r ∧ M0.q < 0) := by
        rwa [hneg_pqr.1, hneg_pqr.2.1, hneg_pqr.2.2.1]
      obtain ⟨a1, b1, c1, d1, hdet1, ha1, hb1, hc1, hd1, hgoal⟩ :=
        hstep_two_pos M0 hM0 hmeas0 hM0_pos
      refine hlift (-a1) (-b1) (-c1) (-d1) (by nlinarith)
        (by omega) (by omega) (by omega) (by omega) ?_
      have heqM : M.mulRight (-a1) (-b1) (-c1) (-d1) = M0.mulRight a1 b1 c1 d1 := by
        dsimp only [M0]; rw [Mat2.mulRight_mulRight]; congr 1 <;> ring
      rw [heqM]; exact hgoal

/-- Right `SL_2(Z)`-coset representative `(d1, β)` with `d1 ∣ N` and `β < d1`. -/
private def CosetReps (N : ℕ) : Finset (ℕ × ℕ) :=
  N.divisors.biUnion (fun d1 => (range d1).map ⟨fun β => (d1, β), fun _ _ h => (Prod.mk.inj h).2⟩)

private lemma card_CosetReps (N : ℕ) : (CosetReps N).card = ∑ d ∈ N.divisors, d := by
  unfold CosetReps
  rw [Finset.card_biUnion]
  · simp
  · intro d1 _ d2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_map, mem_range] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private lemma mem_CosetReps {N : ℕ} {x : ℕ × ℕ} :
    x ∈ CosetReps N ↔ x.1 ∈ N.divisors ∧ x.2 < x.1 := by
  unfold CosetReps
  simp only [mem_biUnion, mem_map, mem_range]
  constructor
  · rintro ⟨d1, hd1, β, hβ, rfl⟩; exact ⟨hd1, hβ⟩
  · rintro ⟨hd1, hβ⟩; exact ⟨x.1, hd1, x.2, hβ, rfl⟩

/-- Canonical right `SL_2(Z)`-coset of a matrix `M` with `det M = N > 0`. -/
private def Mat2.toCoset (N : ℕ) (M : Mat2) : ℕ × ℕ :=
  let d2 : ℕ := Int.gcd M.A M.S
  let d1 : ℕ := N / d2
  let u : ℤ := Int.gcdA M.A M.S
  let v : ℤ := Int.gcdB M.A M.S
  let β : ℤ := (M.P * u - M.C * v) % (d1 : ℤ)
  (d1, β.toNat)

private lemma Mat2.toCoset_spec {N : ℕ} (hN : 0 < N) {M : Mat2} (hdet : M.det = N) :
    let rep := M.toCoset N
    rep ∈ CosetReps N ∧
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧
      M = (⟨(rep.1 : ℤ), -(rep.2 : ℤ), 0, ((N / rep.1 : ℕ) : ℤ)⟩ : Mat2).mulRight a b c d := by
  set d2 : ℕ := Int.gcd M.A M.S
  have hd2_A : (d2 : ℤ) ∣ M.A := Int.gcd_dvd_left M.A M.S
  have hd2_S : (d2 : ℤ) ∣ M.S := Int.gcd_dvd_right M.A M.S
  have hd2_N : d2 ∣ N := by
    have : (d2 : ℤ) ∣ (N : ℤ) := by
      rw [← hdet, Mat2.det]
      exact dvd_add (dvd_mul_of_dvd_right hd2_S _) (dvd_mul_of_dvd_left hd2_A _)
    exact_mod_cast this
  have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2_N hN
  set d1 : ℕ := N / d2
  have hd12 : d1 * d2 = N := Nat.div_mul_cancel hd2_N
  have hd1_pos : 0 < d1 := by nlinarith
  have hd1_div : d1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨⟨d2, hd12.symm⟩, by omega⟩
  set u : ℤ := Int.gcdA M.A M.S
  set v : ℤ := Int.gcdB M.A M.S
  have hbez : (d2 : ℤ) = M.A * u + M.S * v := Int.gcd_eq_gcd_ab M.A M.S
  set c : ℤ := M.A / (d2 : ℤ)
  set d : ℤ := M.S / (d2 : ℤ)
  have hA_eq : M.A = (d2 : ℤ) * c := (Int.mul_ediv_cancel' hd2_A).symm
  have hS_eq : M.S = (d2 : ℤ) * d := (Int.mul_ediv_cancel' hd2_S).symm
  have hcd_bez : c * u + d * v = 1 := by
    have : (d2 : ℤ) * (c * u + d * v) = (d2 : ℤ) * 1 := by
      calc (d2 : ℤ) * (c * u + d * v) = ((d2 : ℤ) * c) * u + ((d2 : ℤ) * d) * v := by ring
        _ = M.A * u + M.S * v := by rw [← hA_eq, ← hS_eq]
        _ = (d2 : ℤ) := hbez.symm
        _ = (d2 : ℤ) * 1 := (mul_one _).symm
    exact mul_left_cancel₀ (by positivity) this
  set raw : ℤ := M.P * u - M.C * v
  set βZ : ℤ := raw % (d1 : ℤ)
  set q : ℤ := raw / (d1 : ℤ)
  have hβ_nn : 0 ≤ βZ := Int.emod_nonneg raw (by positivity)
  have hβ_lt : βZ < (d1 : ℤ) := Int.emod_lt_of_pos raw (by positivity)
  have hraw : (d1 : ℤ) * q + βZ = raw := Int.mul_ediv_add_emod raw (d1 : ℤ)
  have hβ_toNat : (βZ.toNat : ℤ) = βZ := Int.toNat_of_nonneg hβ_nn
  have hd2_eq : N / d1 = d2 := by
    rw [← hd12, Nat.mul_div_cancel_left d2 hd1_pos]
  refine ⟨?_, ?_⟩
  · rw [mem_CosetReps]
    refine ⟨hd1_div, ?_⟩
    change βZ.toNat < d1
    omega
  · refine ⟨v + q * c, -u + q * d, c, d, ?_, ?_⟩
    · calc (v + q * c) * d - (-u + q * d) * c = c * u + d * v := by ring
        _ = 1 := hcd_bez
    · have htop1 : M.P * d + M.C * c = (d1 : ℤ) := by
        have : (d2 : ℤ) * (M.P * d + M.C * c) = (d2 : ℤ) * (d1 : ℤ) := by
          calc (d2 : ℤ) * (M.P * d + M.C * c) = M.P * ((d2 : ℤ) * d) + ((d2 : ℤ) * c) * M.C := by ring
            _ = M.P * M.S + M.A * M.C := by rw [← hA_eq, ← hS_eq]
            _ = (N : ℤ) := hdet
            _ = (d2 : ℤ) * (d1 : ℤ) := by rw [← hd12]; push_cast; ring
        exact mul_left_cancel₀ (by positivity) this
      have hP_eq : M.P = (v + q * c) * (d1 : ℤ) - c * -βZ := by
        calc M.P = M.P * (c * u + d * v) := by rw [hcd_bez, mul_one]
          _ = (M.P * u - M.C * v) * c + (M.P * d + M.C * c) * v := by ring
          _ = ((d1 : ℤ) * q + βZ) * c + (d1 : ℤ) * v := by rw [hraw, htop1]
          _ = (v + q * c) * (d1 : ℤ) - c * -βZ := by ring
      have hC_eq : M.C = d * -βZ - (-u + q * d) * (d1 : ℤ) := by
        calc M.C = M.C * (c * u + d * v) := by rw [hcd_bez, mul_one]
          _ = u * (M.P * d + M.C * c) - d * (M.P * u - M.C * v) := by ring
          _ = u * (d1 : ℤ) - d * ((d1 : ℤ) * q + βZ) := by rw [hraw, htop1]
          _ = d * -βZ - (-u + q * d) * (d1 : ℤ) := by ring
      change M = ({ P := (d1 : ℤ), C := -(βZ.toNat : ℤ), A := 0, S := ((N / d1 : ℕ) : ℤ) } : Mat2).mulRight
        (v + q * c) (-u + q * d) c d
      rw [hβ_toNat, hd2_eq]
      unfold Mat2.mulRight
      cases M with
      | mk MP MC MA MS =>
        dsimp only at hP_eq hC_eq hA_eq hS_eq ⊢
        congr 1
        · rw [hA_eq]; ring
        · rw [hS_eq]; ring

private lemma Mat2.upper_eq_of_mulRight {N d1 d1' β β' : ℕ}
    (h1 : (d1, β) ∈ CosetReps N) (h2 : (d1', β') ∈ CosetReps N) (hN : 0 < N)
    {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (heq : (⟨(d1' : ℤ), -(β' : ℤ), 0, ((N / d1' : ℕ) : ℤ)⟩ : Mat2) =
      (⟨(d1 : ℤ), -(β : ℤ), 0, ((N / d1 : ℕ) : ℤ)⟩ : Mat2).mulRight a b c d) :
    (d1, β) = (d1', β') := by
  rw [mem_CosetReps] at h1 h2
  have hd1_dvd : d1 ∣ N := (Nat.mem_divisors.mp h1.1).1
  have hd1'_dvd : d1' ∣ N := (Nat.mem_divisors.mp h2.1).1
  have hd2_pos : 0 < N / d1 := Nat.div_pos (Nat.le_of_dvd hN hd1_dvd) (Nat.pos_of_dvd_of_pos hd1_dvd hN)
  have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1_dvd hN
  have hd1'_pos : 0 < d1' := Nat.pos_of_dvd_of_pos hd1'_dvd hN
  have hP := congrArg Mat2.P heq
  have hC := congrArg Mat2.C heq
  have hA := congrArg Mat2.A heq
  have hS := congrArg Mat2.S heq
  dsimp [Mat2.mulRight] at hP hC hA hS
  have hc0 : c = 0 := by nlinarith only [hA, hd2_pos]
  subst hc0
  have had1 : a * d = 1 := by linarith only [hdet]
  have ha_pos : 0 < a := by
    have : (d1' : ℤ) = a * (d1 : ℤ) := by linarith only [hP]
    nlinarith only [this, hd1_pos, hd1'_pos]
  have ha1 : a = 1 := by
    have : a = 1 ∨ a = -1 := by
      have h1' : a ∣ 1 := ⟨d, had1.symm⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1') with h | h <;> [left; right] <;> exact h
    omega
  subst ha1
  have hd1_eq : d = 1 := by linarith only [had1]
  subst hd1_eq
  have hd_eq : d1 = d1' := by
    have : (d1' : ℤ) = (d1 : ℤ) := by linarith only [hP]
    exact_mod_cast this.symm
  subst hd_eq
  have hβ_eq : (β' : ℤ) = (β : ℤ) + b * (d1 : ℤ) := by linarith only [hC]
  have hb0 : b = 0 := by
    have hlt1 : (β : ℤ) < (d1 : ℤ) := by exact_mod_cast h1.2
    have hlt2 : (β' : ℤ) < (d1 : ℤ) := by exact_mod_cast h2.2
    have hnn1 : (0 : ℤ) ≤ (β : ℤ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℤ) ≤ (β' : ℤ) := Nat.cast_nonneg _
    by_contra hne
    have : b ≤ -1 ∨ 1 ≤ b := by omega
    rcases this with hle | hge
    · nlinarith only [hβ_eq, hlt1, hlt2, hnn1, hnn2, hle, hd1_pos]
    · nlinarith only [hβ_eq, hlt1, hlt2, hnn1, hnn2, hge, hd1_pos]
  subst hb0
  have hβ_nat : β = β' := by exact_mod_cast (show (β : ℤ) = (β' : ℤ) by linarith only [hβ_eq])
  exact Prod.ext rfl hβ_nat

private lemma Mat2.toCoset_mulRight {N : ℕ} (hN : 0 < N) {M : Mat2} (hdet : M.det = N)
    {a b c d : ℤ} (hγ : a * d - b * c = 1) :
    (M.mulRight a b c d).toCoset N = M.toCoset N := by
  have hdet' : (M.mulRight a b c d).det = N := by rw [Mat2.det_mulRight M hγ, hdet]
  obtain ⟨hmem1, a1, b1, c1, d1, h1, hM1⟩ := Mat2.toCoset_spec hN hdet
  obtain ⟨hmem2, a2, b2, c2, d2, h2, hM2⟩ := Mat2.toCoset_spec hN hdet'
  set U1 : Mat2 := ⟨(M.toCoset N).1, -((M.toCoset N).2 : ℤ), 0, ((N / (M.toCoset N).1 : ℕ) : ℤ)⟩
  set U2 : Mat2 := ⟨((M.mulRight a b c d).toCoset N).1, -(((M.mulRight a b c d).toCoset N).2 : ℤ),
      0, ((N / ((M.mulRight a b c d).toCoset N).1 : ℕ) : ℤ)⟩
  have hchain : U2 = (U1.mulRight (a1 * a + b1 * c) (a1 * b + b1 * d)
      (c1 * a + d1 * c) (c1 * b + d1 * d)).mulRight d2 (-b2) (-c2) a2 := by
    rw [← Mat2.mulRight_mulRight, ← hM1, hM2, Mat2.mulRight_mulRight]
    have e1 : a2 * d2 + b2 * -c2 = 1 := by linarith only [h2]
    have e2 : a2 * -b2 + b2 * a2 = 0 := by ring
    have e3 : c2 * d2 + d2 * -c2 = 0 := by ring
    have e4 : c2 * -b2 + d2 * a2 = 1 := by linarith only [h2]
    rw [e1, e2, e3, e4]
    unfold Mat2.mulRight
    cases U2; congr 1 <;> ring
  rw [Mat2.mulRight_mulRight] at hchain
  have hdet_tot :
      ((a1 * a + b1 * c) * d2 + (a1 * b + b1 * d) * -c2) *
        ((c1 * a + d1 * c) * -b2 + (c1 * b + d1 * d) * a2) -
      ((a1 * a + b1 * c) * -b2 + (a1 * b + b1 * d) * a2) *
        ((c1 * a + d1 * c) * d2 + (c1 * b + d1 * d) * -c2) = 1 := by
    calc _ = (a1 * d1 - b1 * c1) * (a * d - b * c) * (a2 * d2 - b2 * c2) := by ring
      _ = 1 * 1 * 1 := by rw [h1, hγ, h2]
      _ = 1 := by norm_num
  exact (Mat2.upper_eq_of_mulRight hmem1 hmem2 hN hdet_tot hchain).symm

/-- RHS_conv(N): odd positive `(p, q, r, w)` with `p ≡ q ≡ r (mod 4)` and `pq+pr+qr+w^2 = 4N`. -/
private def RHS4 (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range (4 * N + 1) ×ˢ range (4 * N + 1)) ×ˢ (range (4 * N + 1) ×ˢ range (4 * N + 1))).filter
    (fun v => v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
      v.1.1 % 4 = v.1.2 % 4 ∧ v.1.2 % 4 = v.2.1 % 4 ∧
      v.1.1 * v.1.2 + v.1.1 * v.2.1 + v.1.2 * v.2.1 + v.2.2 ^ 2 = 4 * N)

private def toMat2 (v : (ℕ × ℕ) × (ℕ × ℕ)) : Mat2 :=
  let p : ℤ := v.1.1
  let q : ℤ := v.1.2
  let r : ℤ := v.2.1
  let w : ℤ := if v.2.2 % 4 = v.2.1 % 4 then (v.2.2 : ℤ) else -(v.2.2 : ℤ)
  ⟨(w - r) / 2, (q + r) / 2, (p + r) / 2, (w + r) / 2⟩

private lemma toMat2_props {N : ℕ} {v : (ℕ × ℕ) × (ℕ × ℕ)} (hv : v ∈ RHS4 N) :
    (toMat2 v).isOddState N ∧ (toMat2 v).isReduced ∧
    (toMat2 v).p = v.1.1 ∧ (toMat2 v).q = v.1.2 ∧ (toMat2 v).r = v.2.1 ∧
    ((toMat2 v).w).natAbs = v.2.2 := by
  simp only [RHS4, mem_filter] at hv
  obtain ⟨_, hp1, hq1, hr1, hw1, hmod1, hmod2, hsum⟩ := hv
  set w : ℤ := if v.2.2 % 4 = v.2.1 % 4 then (v.2.2 : ℤ) else -(v.2.2 : ℤ)
  have hw_mod : (w - (v.2.1 : ℤ)) % 4 = 0 := by
    dsimp only [w]; split_ifs with h <;> omega
  have hqr_mod : ((v.1.2 : ℤ) + (v.2.1 : ℤ)) % 4 = 2 := by omega
  have hpr_mod : ((v.1.1 : ℤ) + (v.2.1 : ℤ)) % 4 = 2 := by omega
  have hwr_mod : (w + (v.2.1 : ℤ)) % 4 = 2 := by omega
  have hw_sq : w ^ 2 = ((v.2.2 : ℤ)) ^ 2 := by
    dsimp only [w]; split_ifs <;> ring
  have hw_abs : w.natAbs = v.2.2 := by
    dsimp only [w]; split_ifs <;> simp
  have hP2 : 2 * ((w - v.2.1) / 2) = w - v.2.1 := by omega
  have hC2 : 2 * (((v.1.2 : ℤ) + v.2.1) / 2) = v.1.2 + v.2.1 := by omega
  have hA2 : 2 * (((v.1.1 : ℤ) + v.2.1) / 2) = v.1.1 + v.2.1 := by omega
  have hS2 : 2 * ((w + v.2.1) / 2) = w + v.2.1 := by omega
  have hMp : (toMat2 v).p = v.1.1 := by unfold toMat2 Mat2.p; dsimp only; omega
  have hMq : (toMat2 v).q = v.1.2 := by unfold toMat2 Mat2.q; dsimp only; omega
  have hMr : (toMat2 v).r = v.2.1 := by unfold toMat2 Mat2.r; dsimp only; omega
  have hMw : (toMat2 v).w = w := by unfold toMat2 Mat2.w; dsimp only; omega
  have hdet : (toMat2 v).det = N := by
    have h4 := Mat2.pqr_identity (toMat2 v)
    rw [hMp, hMq, hMr, hMw, hw_sq] at h4
    have hsumZ : (v.1.1 : ℤ) * v.1.2 + v.1.1 * v.2.1 + v.1.2 * v.2.1 + (v.2.2 : ℤ) ^ 2 = 4 * N := by
      exact_mod_cast hsum
    linarith
  refine ⟨⟨hdet, ?_, ?_, ?_, ?_⟩, ?_, hMp, hMq, hMr, by rw [hMw, hw_abs]⟩
  · unfold toMat2; dsimp only; omega
  · unfold toMat2; dsimp only; omega
  · unfold toMat2; dsimp only; omega
  · unfold toMat2; dsimp only; omega
  · rw [Mat2.isReduced_iff, hMp, hMq, hMr]; omega

private lemma card_RHS4_eq_sigma {N : ℕ} (hN : N % 2 = 1) :
    ((RHS4 N).card : ℤ) = ∑ d ∈ N.divisors, (d : ℤ) := by
  have hN_pos : 0 < N := by omega
  rw [← Nat.cast_sum, ← card_CosetReps]
  congr 1
  refine Finset.card_bij (fun v _ => (toMat2 v).toCoset N) ?_ ?_ ?_
  · intro v hv
    have hprops := toMat2_props hv
    exact (Mat2.toCoset_spec hN_pos hprops.1.1).1
  · intro v1 hv1 v2 hv2 hcos
    have hp1 := toMat2_props hv1
    have hp2 := toMat2_props hv2
    set M1 := toMat2 v1
    set M2 := toMat2 v2
    obtain ⟨_, a1, b1, c1, d1, h1, hM1⟩ := Mat2.toCoset_spec hN_pos hp1.1.1
    obtain ⟨_, a2, b2, c2, d2, h2, hM2⟩ := Mat2.toCoset_spec hN_pos hp2.1.1
    rw [← hcos] at hM2
    -- M2 = M1 * (γ1⁻¹ * γ2)
    set a := d1 * a2 - b1 * c2
    set b := d1 * b2 - b1 * d2
    set c := -c1 * a2 + a1 * c2
    set d := -c1 * b2 + a1 * d2
    have hdetγ : a * d - b * c = 1 := by
      calc a * d - b * c = (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) := by
            dsimp only [a, b, c, d]; ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := one_mul 1
    have hM2_eq : M2 = M1.mulRight a b c d := by
      rw [hM1, hM2, Mat2.mulRight_mulRight]
      have e1 : a1 * a + b1 * c = a2 := by
        calc a1 * a + b1 * c = (a1 * d1 - b1 * c1) * a2 := by dsimp only [a, c]; ring
          _ = 1 * a2 := by rw [h1]
          _ = a2 := one_mul _
      have e2 : a1 * b + b1 * d = b2 := by
        calc a1 * b + b1 * d = (a1 * d1 - b1 * c1) * b2 := by dsimp only [b, d]; ring
          _ = 1 * b2 := by rw [h1]
          _ = b2 := one_mul _
      have e3 : c1 * a + d1 * c = c2 := by
        calc c1 * a + d1 * c = (a1 * d1 - b1 * c1) * c2 := by dsimp only [a, c]; ring
          _ = 1 * c2 := by rw [h1]
          _ = c2 := one_mul _
      have e4 : c1 * b + d1 * d = d2 := by
        calc c1 * b + d1 * d = (a1 * d1 - b1 * c1) * d2 := by dsimp only [b, d]; ring
          _ = 1 * d2 := by rw [h1]
          _ = d2 := one_mul _
      rw [e1, e2, e3, e4]
    -- Since M1 ≡ M2 ≡ [[0,1],[1,1]] (mod 2) and det M1 = N is odd, γ ∈ Γ(2)
    have hP1 := hp1.1.2.1; have hC1 := hp1.1.2.2.1; have hA1 := hp1.1.2.2.2.1; have hS1 := hp1.1.2.2.2.2
    have hP2 := hp2.1.2.1; have hC2 := hp2.1.2.2.1; have hA2 := hp2.1.2.2.2.1; have hS2 := hp2.1.2.2.2.2
    have hPm := congrArg Mat2.P hM2_eq
    have hCm := congrArg Mat2.C hM2_eq
    have hAm := congrArg Mat2.A hM2_eq
    have hSm := congrArg Mat2.S hM2_eq
    dsimp [Mat2.mulRight] at hPm hCm hAm hSm
    have hc_ev : c % 2 = 0 := by
      have hm := congrArg (· % 2) hPm
      rw [hP2, Int.sub_emod, Int.mul_emod a M1.P, Int.mul_emod c M1.C, hP1, hC1] at hm
      omega
    have ha_od : a % 2 = 1 := by
      have hm := congrArg (· % 2) hAm
      rw [hA2, Int.add_emod, Int.mul_emod a M1.A, Int.mul_emod c M1.S, hA1, hc_ev, hS1] at hm
      omega
    have hd_od : d % 2 = 1 := by
      have hm := congrArg (· % 2) hCm
      rw [hC2, Int.sub_emod, Int.mul_emod d M1.C, Int.mul_emod b M1.P, hC1, hP1] at hm
      omega
    have hb_ev : b % 2 = 0 := by
      have hm := congrArg (· % 2) hSm
      rw [hS2, Int.add_emod, Int.mul_emod b M1.A, Int.mul_emod d M1.S, hA1, hd_od, hS1] at hm
      omega
    obtain ⟨ha1, hb0, hc0, hd1⟩ :=
      uniqueness_gamma2 hp1.2.1 (hM2_eq ▸ hp2.2.1) hdetγ ha_od hb_ev hc_ev hd_od
    have hMeq : M1 = M2 := by
      rw [hM2_eq, ha1, hb0, hc0, hd1]; unfold Mat2.mulRight; cases M1; congr 1 <;> ring
    have heqp : v1.1.1 = v2.1.1 := by
      have := congrArg Mat2.p hMeq; rw [hp1.2.2.1, hp2.2.2.1] at this; exact_mod_cast this
    have heqq : v1.1.2 = v2.1.2 := by
      have := congrArg Mat2.q hMeq; rw [hp1.2.2.2.1, hp2.2.2.2.1] at this; exact_mod_cast this
    have heqr : v1.2.1 = v2.2.1 := by
      have := congrArg Mat2.r hMeq; rw [hp1.2.2.2.2.1, hp2.2.2.2.2.1] at this; exact_mod_cast this
    have heqw : v1.2.2 = v2.2.2 := by
      have := congrArg (fun M => M.w.natAbs) hMeq
      rw [hp1.2.2.2.2.2, hp2.2.2.2.2.2] at this; exact this
    exact Prod.ext (Prod.ext heqp heqq) (Prod.ext heqr heqw)
  · intro rep hrep
    rw [mem_CosetReps] at hrep
    set d1 := rep.1
    set β := rep.2
    have hd1_dvd : d1 ∣ N := (Nat.mem_divisors.mp hrep.1).1
    set d2 := N / d1
    have hd12 : d1 * d2 = N := Nat.mul_div_cancel' hd1_dvd
    have hd1_odd : d1 % 2 = 1 := odd_of_dvd_odd hd1_dvd hN
    have hd2_odd : d2 % 2 = 1 := odd_of_dvd_odd ⟨d1, by linarith⟩ hN
    let k0 : ℤ := if β % 2 = 0 then 0 else 1
    let U0 : Mat2 := ⟨(d1 : ℤ), -(β : ℤ), 0, (d2 : ℤ)⟩
    have hU0_det : U0.det = N := by unfold U0 Mat2.det; norm_cast; linarith
    have hU0_coset : U0.toCoset N = rep := by
      obtain ⟨hmem_u, a0, b0, c0, d0, hdet0, hU0_eq⟩ := Mat2.toCoset_spec hN_pos hU0_det
      exact Mat2.upper_eq_of_mulRight hmem_u (mem_CosetReps.mpr hrep) hN_pos hdet0
        (show (⟨(rep.1 : ℤ), -(rep.2 : ℤ), 0, ((N / rep.1 : ℕ) : ℤ)⟩ : Mat2) = _ from hU0_eq)
    let Minit := U0.mulRight k0 (k0 - 1) 1 1
    have hMinit_det : Minit.det = N := by
      rw [Mat2.det_mulRight U0 (by ring), hU0_det]
    have hMinit_odd : Minit.isOddState N := by
      refine ⟨hMinit_det, ?_, ?_, ?_, ?_⟩
      · unfold Minit U0 Mat2.mulRight; dsimp only [k0]; split_ifs <;> omega
      · unfold Minit U0 Mat2.mulRight; dsimp only [k0]; split_ifs <;> omega
      · unfold Minit U0 Mat2.mulRight; dsimp only; omega
      · unfold Minit U0 Mat2.mulRight; dsimp only; omega
    obtain ⟨a, b, c, d, hdetγ, ha, hb, hc, hd, hred⟩ := existence_gamma2 hN Minit hMinit_odd
    set M := Minit.mulRight a b c d
    have hM_odd : M.isOddState N := Mat2.oddState_mulRight_gamma2 hMinit_odd hdetγ ha hb hc hd
    have hM_coset : M.toCoset N = rep := by
      rw [Mat2.toCoset_mulRight hN_pos hMinit_det hdetγ,
          Mat2.toCoset_mulRight hN_pos hU0_det (by ring), hU0_coset]
    have hp_pos : 0 < M.p := (Mat2.isReduced_iff M).mp hred |>.1
    have hq_pos : 0 < M.q := (Mat2.isReduced_iff M).mp hred |>.2.1
    have hr_pos : 0 < M.r := (Mat2.isReduced_iff M).mp hred |>.2.2
    have hsumZ : M.p * M.q + M.p * M.r + M.q * M.r + M.w ^ 2 = 4 * N := by
      have := Mat2.pqr_identity M; rw [hM_odd.1] at this; linarith
    let v : (ℕ × ℕ) × (ℕ × ℕ) := ((M.p.toNat, M.q.toNat), (M.r.toNat, M.w.natAbs))
    have hv_mem : v ∈ RHS4 N := by
      simp only [RHS4, mem_filter, mem_product, mem_range]
      rcases hM_odd with ⟨_, hP, hC, hA, hS⟩
      have hpe : (M.p.toNat : ℤ) = M.p := Int.toNat_of_nonneg (by omega)
      have hqe : (M.q.toNat : ℤ) = M.q := Int.toNat_of_nonneg (by omega)
      have hre : (M.r.toNat : ℤ) = M.r := Int.toNat_of_nonneg (by omega)
      have hwe : ((M.w.natAbs : ℤ)) ^ 2 = M.w ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      have hsumN : v.1.1 * v.1.2 + v.1.1 * v.2.1 + v.1.2 * v.2.1 + v.2.2 ^ 2 = 4 * N := by
        zify; dsimp only [v]; rw [hpe, hqe, hre, hwe]; exact hsumZ
      have hp_mod : M.p % 4 = M.r % 4 := by unfold Mat2.p Mat2.r; omega
      have hq_mod : M.q % 4 = M.r % 4 := by unfold Mat2.q Mat2.r; omega
      have hr_odd : M.r % 2 = 1 := by unfold Mat2.r; omega
      have hw_odd : M.w % 2 = 1 := by unfold Mat2.w; omega
      have h1 : 1 ≤ v.1.1 := by dsimp only [v]; omega
      have h2 : 1 ≤ v.1.2 := by dsimp only [v]; omega
      have h3 : 1 ≤ v.2.1 := by dsimp only [v]; omega
      have h4 : v.2.2 ≤ v.2.2 ^ 2 := Nat.le_self_pow (by decide) _
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, hsumN⟩
      · nlinarith only [hsumN, h1, h2, h3]
      · nlinarith only [hsumN, h1, h2, h3]
      · nlinarith only [hsumN, h1, h2, h3]
      · omega
      · dsimp only [v]; omega
      · dsimp only [v]; omega
      · dsimp only [v]; omega
      · dsimp only [v]; omega
      · dsimp only [v]; omega
      · dsimp only [v]; omega
    have htoMat_eq : toMat2 v = M := by
      rcases hM_odd with ⟨_, hP, hC, hA, hS⟩
      have hpe : (M.p.toNat : ℤ) = M.p := Int.toNat_of_nonneg (by omega)
      have hqe : (M.q.toNat : ℤ) = M.q := Int.toNat_of_nonneg (by omega)
      have hre : (M.r.toNat : ℤ) = M.r := Int.toNat_of_nonneg (by omega)
      have hw_mod : M.w % 4 = M.r % 4 := by unfold Mat2.w Mat2.r; omega
      have hw_choice : (if M.w.natAbs % 4 = M.r.toNat % 4 then (M.w.natAbs : ℤ)
          else -(M.w.natAbs : ℤ)) = M.w := by
        by_cases hpos : 0 ≤ M.w
        · have habs : (M.w.natAbs : ℤ) = M.w := by rw [Int.natCast_natAbs, abs_of_nonneg hpos]
          rw [if_pos (by omega), habs]
        · have habs : (M.w.natAbs : ℤ) = -M.w := by rw [Int.natCast_natAbs, abs_of_neg (by omega)]
          have hr_odd : M.r % 2 = 1 := by unfold Mat2.r; omega
          have hne : M.w.natAbs % 4 ≠ M.r.toNat % 4 := by omega
          rw [if_neg hne, habs, neg_neg]
      unfold toMat2
      dsimp only [v]
      rw [hpe, hqe, hre, hw_choice]
      unfold Mat2.p Mat2.q Mat2.r Mat2.w
      cases M
      congr 1 <;> dsimp <;> omega
    exact ⟨v, hv_mem, by rw [htoMat_eq, hM_coset]⟩

/- ### Section 5: Convolution equivalence & strong induction concluding H2 -/

private def coneA (v : ℕ × ℕ × ℕ) : ℕ :=
  2 * (v.1 * v.2.1 + v.1 * v.2.2 + v.2.1 * v.2.2) + v.1 + v.2.1 + v.2.2

private def coneB (v : ℕ × ℕ × ℕ) : ℕ :=
  2 * (v.1 * v.2.1 + v.1 * v.2.2 + v.2.1 * v.2.2) + 3 * (v.1 + v.2.1 + v.2.2) + 3

private def gCone (m : ℕ) : ℕ :=
  ((range (m + 1) ×ˢ (range (m + 1) ×ˢ range (m + 1))).filter (fun v => coneA v = m)).card +
  ((range (m + 1) ×ˢ (range (m + 1) ×ˢ range (m + 1))).filter (fun v => coneB v = m)).card

private lemma conv_fTri (n : ℕ) :
    (∑ k ∈ (range (n + 1)).filter (fun k => Tr k ≤ n), fTri (n - Tr k)) =
      (LHS4 (2 * n + 1)).card := by
  have hpart : (LHS4 (2 * n + 1)).card =
      ∑ k ∈ (range (n + 1)).filter (fun k => Tr k ≤ n),
        ((LHS4 (2 * n + 1)).filter (fun v => v.2.2 = 2 * k + 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [mem_biUnion, mem_filter, mem_range]
      constructor
      · intro hv
        have h1 := hv
        simp only [LHS4, mem_filter] at h1
        obtain ⟨_, ho1, ho2, ho3, ho4, hsum⟩ := h1
        let k := v.2.2 / 2
        have hk_eq : v.2.2 = 2 * k + 1 := by omega
        have hsq1 := sq_two_mul_add_one (v.1.1 / 2)
        have hsq2 := sq_two_mul_add_one (v.1.2 / 2)
        have hsq3 := sq_two_mul_add_one (v.2.1 / 2)
        have hsq4 := sq_two_mul_add_one k
        rw [show 2 * (v.1.1 / 2) + 1 = v.1.1 by omega] at hsq1
        rw [show 2 * (v.1.2 / 2) + 1 = v.1.2 by omega] at hsq2
        rw [show 2 * (v.2.1 / 2) + 1 = v.2.1 by omega] at hsq3
        rw [← hk_eq] at hsq4
        have htr : Tr k ≤ n := by omega
        have hle := le_Tr k
        exact ⟨k, ⟨by omega, htr⟩, hv, hk_eq⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_filter] at h1 h2; omega
  rw [hpart]
  refine sum_congr rfl (fun k hk => ?_)
  simp only [mem_filter, mem_range] at hk
  unfold fTri
  refine Finset.card_bij
    (fun v _ => ((2 * v.1 + 1, 2 * v.2.1 + 1), (2 * v.2.2 + 1, 2 * k + 1))) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_product, mem_range] at hv
    obtain ⟨⟨_, _, _⟩, hsum⟩ := hv
    have hsq1 := sq_two_mul_add_one v.1
    have hsq2 := sq_two_mul_add_one v.2.1
    have hsq3 := sq_two_mul_add_one v.2.2
    have hsq4 := sq_two_mul_add_one k
    have h4 : (2 * v.1 + 1) ^ 2 + (2 * v.2.1 + 1) ^ 2 + (2 * v.2.2 + 1) ^ 2 + (2 * k + 1) ^ 2 =
        4 * (2 * n + 1) := by omega
    have hl1 := le_Tr v.1; have hl2 := le_Tr v.2.1; have hl3 := le_Tr v.2.2; have hl4 := le_Tr k
    simp only [LHS4, mem_filter, mem_product, mem_range]
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      by omega, by omega, by omega, by omega, h4⟩, trivial⟩
  · intro v1 _ v2 _ heq
    have h1 := congrArg (fun x => x.1.1) heq
    have h2 := congrArg (fun x => x.1.2) heq
    have h3 := congrArg (fun x => x.2.1) heq
    dsimp at h1 h2 h3
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · intro v hv
    simp only [LHS4, mem_filter, mem_product, mem_range] at hv
    obtain ⟨⟨_, ho1, ho2, ho3, ho4, hsum⟩, hk_eq⟩ := hv
    have hsq1 := sq_two_mul_add_one (v.1.1 / 2)
    have hsq2 := sq_two_mul_add_one (v.1.2 / 2)
    have hsq3 := sq_two_mul_add_one (v.2.1 / 2)
    have hsq4 := sq_two_mul_add_one k
    rw [show 2 * (v.1.1 / 2) + 1 = v.1.1 by omega] at hsq1
    rw [show 2 * (v.1.2 / 2) + 1 = v.1.2 by omega] at hsq2
    rw [show 2 * (v.2.1 / 2) + 1 = v.2.1 by omega] at hsq3
    rw [← hk_eq] at hsq4
    have htr : Tr (v.1.1 / 2) + Tr (v.1.2 / 2) + Tr (v.2.1 / 2) = n - Tr k := by omega
    have hl1 := le_Tr (v.1.1 / 2)
    have hl2 := le_Tr (v.1.2 / 2)
    have hl3 := le_Tr (v.2.1 / 2)
    refine ⟨(v.1.1 / 2, (v.1.2 / 2, v.2.1 / 2)), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega, by omega⟩, htr⟩
    · ext <;> dsimp <;> omega

private lemma conv_gCone (n : ℕ) :
    (∑ k ∈ (range (n + 1)).filter (fun k => Tr k ≤ n), gCone (n - Tr k)) =
      (RHS4 (2 * n + 1)).card := by
  have hpart : (RHS4 (2 * n + 1)).card =
      ∑ k ∈ (range (n + 1)).filter (fun k => Tr k ≤ n),
        ((RHS4 (2 * n + 1)).filter (fun v => v.2.2 = 2 * k + 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [mem_biUnion, mem_filter, mem_range]
      constructor
      · intro hv
        have h1 := hv
        simp only [RHS4, mem_filter] at h1
        obtain ⟨_, ho1, ho2, ho3, ho4, _, _, hsum⟩ := h1
        let k := v.2.2 / 2
        have hk_eq : v.2.2 = 2 * k + 1 := by omega
        have hsq4 := sq_two_mul_add_one k
        rw [← hk_eq] at hsq4
        have hpq : 3 ≤ v.1.1 * v.1.2 + v.1.1 * v.2.1 + v.1.2 * v.2.1 := by
          have : 1 ≤ v.1.1 := by omega
          have : 1 ≤ v.1.2 := by omega
          have : 1 ≤ v.2.1 := by omega
          nlinarith
        have htr : Tr k ≤ n := by omega
        have hle := le_Tr k
        exact ⟨k, ⟨by omega, htr⟩, hv, hk_eq⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_filter] at h1 h2; omega
  rw [hpart]
  refine sum_congr rfl (fun k hk => ?_)
  simp only [mem_filter, mem_range] at hk
  set m := n - Tr k
  have hm_eq : m + Tr k = n := Nat.sub_add_cancel hk.2
  unfold gCone
  have hsq4 := sq_two_mul_add_one k
  -- Split the fiber at w = 2k+1 into p % 4 = 1 (coneA) and p % 4 = 3 (coneB)
  have hsplit : ((RHS4 (2 * n + 1)).filter (fun v => v.2.2 = 2 * k + 1)).card =
      (((RHS4 (2 * n + 1)).filter (fun v => v.2.2 = 2 * k + 1)).filter (fun v => v.1.1 % 4 = 1)).card +
      (((RHS4 (2 * n + 1)).filter (fun v => v.2.2 = 2 * k + 1)).filter (fun v => v.1.1 % 4 = 3)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [RHS4, mem_filter, mem_union]
      constructor
      · rintro ⟨⟨hm, ho1, hrest⟩, hk_eq⟩
        have h4 : v.1.1 % 4 = 1 ∨ v.1.1 % 4 = 3 := by omega
        rcases h4 with h | h
        · exact Or.inl ⟨⟨⟨hm, ho1, hrest⟩, hk_eq⟩, h⟩
        · exact Or.inr ⟨⟨⟨hm, ho1, hrest⟩, hk_eq⟩, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_filter] at h1 h2; omega
  rw [hsplit]
  congr 1
  · -- coneA ↔ p % 4 = 1
    refine Finset.card_bij
      (fun v _ => ((4 * v.1 + 1, 4 * v.2.1 + 1), (4 * v.2.2 + 1, 2 * k + 1))) ?_ ?_ ?_
    · intro v hv
      have hmem := (Finset.mem_filter.mp hv).1
      have hA : coneA v = m := (Finset.mem_filter.mp hv).2
      have hv1 : v.1 < m + 1 := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
      have hv2 : v.2.1 < m + 1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
      have hv3 : v.2.2 < m + 1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
      unfold coneA at hA
      have h4 : (4 * v.1 + 1) * (4 * v.2.1 + 1) + (4 * v.1 + 1) * (4 * v.2.2 + 1) +
          (4 * v.2.1 + 1) * (4 * v.2.2 + 1) + (2 * k + 1) ^ 2 = 4 * (2 * n + 1) := by
        nlinarith only [hA, hsq4, hm_eq]
      simp only [RHS4, mem_filter, mem_product, mem_range]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        by omega, by omega, by omega, by omega, by omega, by omega, h4⟩, trivial⟩, by omega⟩
    · intro v1 _ v2 _ heq
      have h1 := congrArg (fun x => x.1.1) heq
      have h2 := congrArg (fun x => x.1.2) heq
      have h3 := congrArg (fun x => x.2.1) heq
      dsimp at h1 h2 h3
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    · intro v hv
      simp only [RHS4, mem_filter, mem_product, mem_range] at hv
      obtain ⟨⟨⟨_, ho1, ho2, ho3, ho4, hmod1, hmod2, hsum⟩, hk_eq⟩, hp4⟩ := hv
      rw [hk_eq, hsq4] at hsum
      have hA : coneA (v.1.1 / 4, (v.1.2 / 4, v.2.1 / 4)) = m := by
        unfold coneA; dsimp only
        have e1 : v.1.1 = 4 * (v.1.1 / 4) + 1 := by omega
        have e2 : v.1.2 = 4 * (v.1.2 / 4) + 1 := by omega
        have e3 : v.2.1 = 4 * (v.2.1 / 4) + 1 := by omega
        rw [e1, e2, e3] at hsum
        nlinarith only [hsum, hm_eq]
      refine ⟨(v.1.1 / 4, (v.1.2 / 4, v.2.1 / 4)), ?_, ?_⟩
      · simp only [mem_filter, mem_product, mem_range]
        have hA' := hA
        unfold coneA at hA'; dsimp only at hA'
        exact ⟨⟨by omega, by omega, by omega⟩, hA⟩
      · ext <;> dsimp <;> omega
  · -- coneB ↔ p % 4 = 3
    refine Finset.card_bij
      (fun v _ => ((4 * v.1 + 3, 4 * v.2.1 + 3), (4 * v.2.2 + 3, 2 * k + 1))) ?_ ?_ ?_
    · intro v hv
      have hmem := (Finset.mem_filter.mp hv).1
      have hB : coneB v = m := (Finset.mem_filter.mp hv).2
      have hv1 : v.1 < m + 1 := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
      have hv2 : v.2.1 < m + 1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
      have hv3 : v.2.2 < m + 1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
      unfold coneB at hB
      have h4 : (4 * v.1 + 3) * (4 * v.2.1 + 3) + (4 * v.1 + 3) * (4 * v.2.2 + 3) +
          (4 * v.2.1 + 3) * (4 * v.2.2 + 3) + (2 * k + 1) ^ 2 = 4 * (2 * n + 1) := by
        nlinarith only [hB, hsq4, hm_eq]
      simp only [RHS4, mem_filter, mem_product, mem_range]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        by omega, by omega, by omega, by omega, by omega, by omega, h4⟩, trivial⟩, by omega⟩
    · intro v1 _ v2 _ heq
      have h1 := congrArg (fun x => x.1.1) heq
      have h2 := congrArg (fun x => x.1.2) heq
      have h3 := congrArg (fun x => x.2.1) heq
      dsimp at h1 h2 h3
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    · intro v hv
      simp only [RHS4, mem_filter, mem_product, mem_range] at hv
      obtain ⟨⟨⟨_, ho1, ho2, ho3, ho4, hmod1, hmod2, hsum⟩, hk_eq⟩, hp4⟩ := hv
      rw [hk_eq, hsq4] at hsum
      have hB : coneB (v.1.1 / 4, (v.1.2 / 4, v.2.1 / 4)) = m := by
        unfold coneB; dsimp only
        have e1 : v.1.1 = 4 * (v.1.1 / 4) + 3 := by omega
        have e2 : v.1.2 = 4 * (v.1.2 / 4) + 3 := by omega
        have e3 : v.2.1 = 4 * (v.2.1 / 4) + 3 := by omega
        rw [e1, e2, e3] at hsum
        nlinarith only [hsum, hm_eq]
      refine ⟨(v.1.1 / 4, (v.1.2 / 4, v.2.1 / 4)), ?_, ?_⟩
      · simp only [mem_filter, mem_product, mem_range]
        have hB' := hB
        unfold coneB at hB'; dsimp only at hB'
        exact ⟨⟨by omega, by omega, by omega⟩, hB⟩
      · ext <;> dsimp <;> omega

private lemma fTri_eq_gCone (m : ℕ) : fTri m = gCone m := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    have hconv : (∑ k ∈ (range (n + 1)).filter (fun k => Tr k ≤ n), fTri (n - Tr k)) =
        ∑ k ∈ (range (n + 1)).filter (fun k => Tr k ≤ n), gCone (n - Tr k) := by
      rw [conv_fTri, conv_gCone]
      have h1 := card_LHS4_eq_sigma (N := 2 * n + 1) (by omega)
      have h2 := card_RHS4_eq_sigma (N := 2 * n + 1) (by omega)
      exact_mod_cast h1.trans h2.symm
    have h0mem : (0 : ℕ) ∈ (range (n + 1)).filter (fun k => Tr k ≤ n) := by
      simp [Tr_zero]
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem] at hconv
    have hrest : (∑ k ∈ ((range (n + 1)).filter (fun k => Tr k ≤ n)).erase 0, fTri (n - Tr k)) =
        ∑ k ∈ ((range (n + 1)).filter (fun k => Tr k ≤ n)).erase 0, gCone (n - Tr k) := by
      refine sum_congr rfl (fun k hk => ?_)
      simp only [mem_erase, mem_filter, mem_range] at hk
      have hpos : 0 < Tr k := Tr_pos (by omega)
      exact ih (n - Tr k) (by omega)
    simp only [Tr_zero, Nat.sub_zero] at hconv
    omega

theorem main (m : ℕ) :
    let E := ∏ i ∈ Icc 1 m, ((1 + Polynomial.X ^ i) * (1 - Polynomial.X ^ (2 * i)) : Polynomial ℤ)
    let U := (range (m + 1)) ×ˢ ((range (m + 1)) ×ˢ (range (m + 1)))
    let A := fun v : ℕ × ℕ × ℕ =>
      2 * (v.1 * v.2.1 + v.1 * v.2.2 + v.2.1 * v.2.2) + v.1 + v.2.1 + v.2.2
    let B := fun v : ℕ × ℕ × ℕ =>
      2 * (v.1 * v.2.1 + v.1 * v.2.2 + v.2.1 * v.2.2) + 3 * (v.1 + v.2.1 + v.2.2) + 3
    (E ^ 3).coeff m =
      ((U.filter (fun v => A v = m)).card : ℤ) + ((U.filter (fun v => B v = m)).card : ℤ) := by
  dsimp only
  rw [coeff_E_cube m, fTri_eq_gCone m]
  unfold gCone coneA coneB
  push_cast
  rfl

end

end OMA.Mortenson112

theorem OMA.solution :
    OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro m
  exact OMA.Mortenson112.main m
