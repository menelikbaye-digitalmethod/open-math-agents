import OMAStatements.S_mo_488757
import Mathlib

/-!
Proof of the three conjectures of MathOverflow question 488757 on the coefficients T(n,k) of
exp(t A(x)) and on the reversion B of A.

Put beta(x) = Sum_{j>=2} (b(j-1) / a(1)^(j-1)) x^j / j!. The recursion that defines b says
exactly that

  (x - beta(x)) A'(x) = A(x)                                           (`gen_g`, `b_rec`).

(1) Multiplying by k A^(k-1) gives x (A^k)' - k A^k = beta (A^k)', and comparing the coefficients
    of x^n gives the recursion for T(n,k) in n (`gen_T`).
(2) Substituting B into the equation and using the chain rule A'(B(x)) B'(x) = 1 gives
    beta(B(x)) = B(x) - x B'(x) (`subst_g`). Hence x (B^k)' - k B^k = -k B^(k-1) beta(B), and the
    coefficients of x^n give a recursion in k for U(n,k) = n! [x^n] B^k / k! (`gen_U`). It is the
    recursion that defines R up to the sign (-1)^(n-k), so R(n,k) = (-1)^(n-k) U(n,k) (`R_eq`).
    For k = 1 this is (-1)^(n-1) R(n,1) = c(n), so C(x) = -B(-x), and C^k / k! has the
    coefficients (-1)^(n-k) U(n,k) = R(n,k).
(3) If a(1) = 1, the recursion that defines e says that (x - gamma(x)) B'(x) = B(x) with
    gamma(x) = Sum_{j>=2} (-1)^(j+1) e(j-1) x^j / j! (`e_rec`). Since B(A(x)) = x as well, the
    argument of (2) with A and B exchanged gives the recursion for T(n,k) in k.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_488757

open Finset PowerSeries

/-- The series `Sum_{j>=2} β(j) x^j / j!`. -/
noncomputable def betaS (β : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => if 2 ≤ j then β j / (j.factorial : ℚ) else 0

/-- A sum over `2 ≤ j ≤ d + 1` as a sum over `i < d`, with `j = i + 2`. -/
lemma sum_Icc_two (F : ℕ → ℚ) (d : ℕ) :
    ∑ j ∈ Icc 2 (d + 1), F j = ∑ i ∈ range d, F (i + 2) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- A sum over `1 ≤ j ≤ d` as a sum over `i < d`, with `j = i + 1`. -/
lemma sum_Icc_one (F : ℕ → ℚ) (d : ℕ) :
    ∑ j ∈ Icc 1 d, F j = ∑ i ∈ range d, F (i + 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma coeff_X_mul_derivative (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ F) = (n : ℚ) * coeff n F := by
  cases n with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- A power of a series without constant term has no terms of low degree. -/
lemma coeff_pow_of_lt (F : PowerSeries ℚ) (hF : constantCoeff F = 0) (k m : ℕ) (h : m < k) :
    coeff m (F ^ k) = 0 := by
  obtain ⟨G, rfl⟩ := X_dvd_iff.mpr hF
  rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]

lemma coeff_pow_self (F : PowerSeries ℚ) (hF : constantCoeff F = 0) (k : ℕ) :
    coeff k (F ^ k) = (coeff 1 F) ^ k := by
  obtain ⟨G, rfl⟩ := X_dvd_iff.mpr hF
  have h1 : coeff 1 (X * G) = constantCoeff G := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_pow, h1]

/-- The coefficients of a product with `betaS β`. -/
lemma coeff_betaS_mul (β : ℕ → ℚ) (G : PowerSeries ℚ) (n : ℕ) :
    coeff n (betaS β * G) = ∑ i ∈ Icc 2 n, β i / (i.factorial : ℚ) * coeff (n - i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Icc 2 n ⊆ range (n + 1) := by
    intro i hi
    rw [mem_Icc] at hi
    rw [mem_range]; omega
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    simp only [betaS, coeff_mk, if_pos hi.1]
  · intro i _ hni
    have hi2 : ¬ 2 ≤ i := by
      intro h2
      apply hni
      rw [mem_Icc]
      rename_i hi
      rw [mem_range] at hi
      omega
    simp only [betaS, coeff_mk, if_neg hi2, zero_mul]

lemma coeff_egf (s : ℕ → ℚ) (n : ℕ) : coeff n (egf s) = s n / (n.factorial : ℚ) := by
  simp [egf, coeff_mk]

/-- `binomial(i + m, i) (m + 1)! = (i + m)! (m + 1) / i!`, in a form without division. -/
lemma choose_fact (i m : ℕ) :
    ((i + m).choose i : ℚ) * (i.factorial : ℚ) * (m.factorial : ℚ) = ((i + m).factorial : ℚ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial i m
  rw [← Nat.choose_symm_add] at h
  exact_mod_cast h

/-- The differential equation `(x - β(x)) A'(x) = A(x)` from the recursion for `β`. -/
lemma gen_g (α β : ℕ → ℚ) (h0 : α 0 = 0)
    (hrec : ∀ n : ℕ, 2 ≤ n →
      ∑ i ∈ Icc 2 n, (n.choose i : ℚ) * β i * α (n - i + 1) = ((n : ℚ) - 1) * α n) :
    (X - betaS β) * derivative ℚ (egf α) = egf α := by
  ext n
  rw [sub_mul, map_sub, coeff_X_mul_derivative, coeff_betaS_mul, coeff_egf]
  have hterm : ∀ i ∈ Icc 2 n, β i / (i.factorial : ℚ) * coeff (n - i) (derivative ℚ (egf α)) =
      ((n.choose i : ℚ) * β i * α (n - i + 1)) / (n.factorial : ℚ) := by
    intro i hi
    rw [mem_Icc] at hi
    obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
    rw [Nat.add_sub_cancel_left, coeff_derivative, coeff_egf, ← choose_fact i m,
      Nat.factorial_succ]
    have hi0 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hm0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hC : ((i + m).choose i : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right i m)).ne'
    push_cast
    field_simp
  rw [sum_congr rfl hterm, ← sum_div]
  have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hempty : Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, sum_empty]
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · simp [h0]
    · simp
  · rw [hrec n hge]
    field_simp
    ring

/-- Conjecture (1) in general form: the column recursion follows from the differential
equation. -/
lemma gen_T (P : PowerSeries ℚ) (β : ℕ → ℚ) (hP : constantCoeff P = 0)
    (hg : (X - betaS β) * derivative ℚ P = P) (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ((n : ℚ) - (k : ℚ)) * expCoeff P n k =
      ∑ j ∈ Icc 2 (n - k + 1), β j * (n.choose j : ℚ) * expCoeff P (n - j + 1) k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hD : derivative ℚ (P ^ (k + 1)) =
      C ((k : ℚ) + 1) * (P ^ k * derivative ℚ P) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
    have hC : (C ((k : ℚ) + 1) : PowerSeries ℚ) = ((k + 1 : ℕ) : PowerSeries ℚ) := by
      rw [map_add, map_one, map_natCast]; push_cast; rfl
    rw [hC]
  have hstar : X * derivative ℚ (P ^ (k + 1)) - C ((k : ℚ) + 1) * P ^ (k + 1) =
      betaS β * derivative ℚ (P ^ (k + 1)) := by
    rw [hD]
    linear_combination (C ((k : ℚ) + 1) * P ^ k) * hg
  have hc := congrArg (coeff n) hstar
  rw [map_sub, coeff_X_mul_derivative, coeff_C_mul, coeff_betaS_mul] at hc
  -- extend the sum to `2 ≤ j ≤ n`
  have hsub : Icc 2 (n - (k + 1) + 1) ⊆ Icc 2 n := by
    intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  rw [sum_subset hsub (by
    intro j hj hnj
    rw [mem_Icc] at hj hnj
    have hlt : n - j + 1 < k + 1 := by omega
    simp only [expCoeff, coeff_pow_of_lt P hP (k + 1) (n - j + 1) hlt]
    ring)]
  have hterm : ∀ j ∈ Icc 2 n, β j * (n.choose j : ℚ) * expCoeff P (n - j + 1) (k + 1) =
      ((n.factorial : ℚ) / ((k + 1).factorial : ℚ)) *
        (β j / (j.factorial : ℚ) * coeff (n - j) (derivative ℚ (P ^ (k + 1)))) := by
    intro j hj
    rw [mem_Icc] at hj
    obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
    rw [Nat.add_sub_cancel_left, coeff_derivative, ← choose_fact j m]
    simp only [expCoeff]
    rw [Nat.factorial_succ m]
    have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hk0 : ((k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
    push_cast
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum, ← hc]
  simp only [expCoeff]
  have hk0 : ((k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
  push_cast
  field_simp

/-- The recursion for `b`, over the rationals and in terms of `b(i-1) / a(1)^(i-1)`. -/
lemma b_rec (a b : ℕ → ℤ) (ha1 : a 1 ≠ 0)
    (hb : ∀ n : ℕ, 1 ≤ n → b n = (n : ℤ) * a (n + 1) * a 1 ^ (n - 1) -
      ∑ j ∈ Icc 1 (n - 1),
        ((n + 1).choose (j + 1) : ℤ) * a (n - j + 1) * a 1 ^ (n - j - 1) * b j)
    (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Icc 2 n, (n.choose i : ℚ) * ((b (i - 1) : ℚ) / (a 1 : ℚ) ^ (i - 1)) *
        (a (n - i + 1) : ℚ) = ((n : ℚ) - 1) * (a n : ℚ) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  have hA : (a 1 : ℚ) ≠ 0 := by exact_mod_cast ha1
  have h := hb (p + 1) (by omega)
  have hq : (b (p + 1) : ℚ) = ((p + 1 : ℕ) : ℚ) * (a (p + 1 + 1) : ℚ) * (a 1 : ℚ) ^ (p + 1 - 1) -
      ∑ j ∈ Icc 1 (p + 1 - 1), ((p + 1 + 1).choose (j + 1) : ℚ) * (a (p + 1 - j + 1) : ℚ) *
        (a 1 : ℚ) ^ (p + 1 - j - 1) * (b j : ℚ) := by
    exact_mod_cast h
  rw [Nat.add_sub_cancel, sum_Icc_one] at hq
  rw [sum_Icc_two, sum_range_succ]
  have e1 : ∀ i ∈ range p, ((p + 2).choose (i + 2) : ℚ) *
      ((b (i + 2 - 1) : ℚ) / (a 1 : ℚ) ^ (i + 2 - 1)) * (a (p + 2 - (i + 2) + 1) : ℚ) =
      ((p + 2).choose (i + 2) : ℚ) * (a (p - i + 1) : ℚ) * (b (i + 1) : ℚ) /
        (a 1 : ℚ) ^ (i + 1) := by
    intro i _
    rw [show i + 2 - 1 = i + 1 from rfl, show p + 2 - (i + 2) + 1 = p - i + 1 from by omega]
    ring
  have e2 : ∀ i ∈ range p, ((p + 1 + 1).choose (i + 1 + 1) : ℚ) *
      (a (p + 1 - (i + 1) + 1) : ℚ) * (a 1 : ℚ) ^ (p + 1 - (i + 1) - 1) * (b (i + 1) : ℚ) =
      (a 1 : ℚ) ^ p * (((p + 2).choose (i + 2) : ℚ) * (a (p - i + 1) : ℚ) * (b (i + 1) : ℚ) /
        (a 1 : ℚ) ^ (i + 1)) := by
    intro i hi
    rw [mem_range] at hi
    have hp : (a 1 : ℚ) ^ p = (a 1 : ℚ) ^ (p - i - 1) * (a 1 : ℚ) ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [show p + 1 - (i + 1) + 1 = p - i + 1 from by omega,
      show p + 1 - (i + 1) - 1 = p - i - 1 from by omega, hp]
    field_simp
  rw [sum_congr rfl e2, ← mul_sum] at hq
  rw [sum_congr rfl e1]
  rw [show p + 2 - 1 = p + 1 from rfl, show p + 2 - (p + 2) + 1 = 1 from by omega,
    Nat.choose_self]
  have hpow : (a 1 : ℚ) ^ (p + 1) = (a 1 : ℚ) ^ p * (a 1 : ℚ) := pow_succ _ _
  have hAp : (a 1 : ℚ) ^ p ≠ 0 := pow_ne_zero _ hA
  rw [hpow, hq]
  push_cast
  field_simp
  ring

/-- If `P(Q(x)) = x` and `g P' = P`, then `g(Q(x)) = x Q'(x)`. -/
lemma subst_g (P Q g : PowerSeries ℚ) (hQ : constantCoeff Q = 0)
    (hPQ : PowerSeries.subst Q P = X) (hg : g * derivative ℚ P = P) :
    PowerSeries.subst Q g = X * derivative ℚ Q := by
  have hs : HasSubst Q := HasSubst.of_constantCoeff_zero' hQ
  have h1 : PowerSeries.subst Q (derivative ℚ P) * derivative ℚ Q = 1 := by
    rw [← derivative_subst hs, hPQ, derivative_X]
  have h2 : PowerSeries.subst Q g * PowerSeries.subst Q (derivative ℚ P) = X := by
    rw [← subst_mul hs, hg, hPQ]
  calc PowerSeries.subst Q g
      = PowerSeries.subst Q g * (PowerSeries.subst Q (derivative ℚ P) * derivative ℚ Q) := by
        rw [h1, mul_one]
    _ = X * derivative ℚ Q := by rw [← mul_assoc, h2]

/-- The coefficients of a composition, as a finite sum. -/
lemma coeff_subst_range (Q f : PowerSeries ℚ) (hQ : constantCoeff Q = 0) (n : ℕ) :
    coeff n (PowerSeries.subst Q f) = ∑ d ∈ range (n + 1), coeff d f * coeff n (Q ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hQ),
    finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rfl
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    rw [coeff_pow_of_lt Q hQ d n (by omega)]
    simp

lemma derivative_pow_succ (P : PowerSeries ℚ) (k : ℕ) :
    derivative ℚ (P ^ (k + 1)) = C ((k : ℚ) + 1) * (P ^ k * derivative ℚ P) := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
  have hC : (C ((k : ℚ) + 1) : PowerSeries ℚ) = ((k + 1 : ℕ) : PowerSeries ℚ) := by
    rw [map_add, map_one, map_natCast]; push_cast; rfl
  rw [hC]

/-- The row recursion for the coefficients of `exp(t Q(x))` when `P(Q(x)) = x`. -/
lemma gen_U (P Q : PowerSeries ℚ) (β : ℕ → ℚ) (hQ : constantCoeff Q = 0)
    (hPQ : PowerSeries.subst Q P = X) (hg : (X - betaS β) * derivative ℚ P = P)
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ((n : ℚ) - (k : ℚ)) * expCoeff Q n k =
      -∑ j ∈ Icc 2 (n - k + 1),
        β j * ((k + j - 1).choose j : ℚ) * expCoeff Q n (k + j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 2 + m := ⟨n - (k + 2), by omega⟩
  have hs : HasSubst Q := HasSubst.of_constantCoeff_zero' hQ
  have hgQ := subst_g P Q (X - betaS β) hQ hPQ hg
  rw [subst_sub hs, subst_X hs] at hgQ
  have hstar : X * derivative ℚ (Q ^ (k + 1)) - C ((k : ℚ) + 1) * Q ^ (k + 1) =
      -(C ((k : ℚ) + 1) * PowerSeries.subst Q (X ^ k * betaS β)) := by
    rw [derivative_pow_succ, subst_mul hs, subst_pow hs, subst_X hs]
    linear_combination (-(C ((k : ℚ) + 1) * Q ^ k)) * hgQ
  have hc := congrArg (coeff (k + 2 + m)) hstar
  rw [map_sub, coeff_X_mul_derivative, coeff_C_mul, map_neg, coeff_C_mul,
    coeff_subst_range Q _ hQ] at hc
  -- the finite sum, reindexed
  have hsum : ∑ d ∈ range (k + 2 + m + 1), coeff d (X ^ k * betaS β) *
      coeff (k + 2 + m) (Q ^ d) =
      ∑ i ∈ range (m + 1), β (i + 2) / ((i + 2).factorial : ℚ) *
        coeff (k + 2 + m) (Q ^ (k + (i + 2))) := by
    rw [show k + 2 + m + 1 = (k + 2) + (m + 1) from by omega, sum_range_add]
    have hz : ∑ d ∈ range (k + 2), coeff d (X ^ k * betaS β) *
        coeff (k + 2 + m) (Q ^ d) = 0 := by
      apply sum_eq_zero
      intro d hd
      rw [mem_range] at hd
      rw [coeff_X_pow_mul']
      split_ifs with hkd
      · have h2 : ¬ 2 ≤ d - k := by omega
        simp only [betaS, coeff_mk, if_neg h2, zero_mul]
      · rw [zero_mul]
    rw [hz, zero_add]
    apply sum_congr rfl
    intro i _
    rw [coeff_X_pow_mul', if_pos (by omega),
      show k + 2 + i - k = i + 2 from by omega, show k + 2 + i = k + (i + 2) from by omega]
    simp only [betaS, coeff_mk, if_pos (show 2 ≤ i + 2 from by omega)]
  rw [hsum] at hc
  rw [show k + 2 + m - (k + 1) + 1 = (m + 1) + 1 from by omega, sum_Icc_two]
  have hterm : ∀ i ∈ range (m + 1), β (i + 2) * ((k + 1 + (i + 2) - 1).choose (i + 2) : ℚ) *
      expCoeff Q (k + 2 + m) (k + 1 + (i + 2) - 1) =
      (((k + 2 + m).factorial : ℚ) / (k.factorial : ℚ)) *
        (β (i + 2) / ((i + 2).factorial : ℚ) * coeff (k + 2 + m) (Q ^ (k + (i + 2)))) := by
    intro i _
    rw [show k + 1 + (i + 2) - 1 = k + (i + 2) from by omega]
    simp only [expCoeff]
    have hcf := choose_fact (i + 2) k
    rw [show i + 2 + k = k + (i + 2) from by omega] at hcf
    rw [← hcf]
    have hi0 : ((i + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i + 2)
    have hk0 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hC : ((k + (i + 2)).choose (i + 2) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left (i + 2) k)).ne'
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  simp only [expCoeff]
  rw [Nat.factorial_succ k]
  have hk0 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  generalize (∑ i ∈ range (m + 1), β (i + 2) / ((i + 2).factorial : ℚ) *
    coeff (k + 2 + m) (Q ^ (k + (i + 2)))) = S at hc ⊢
  generalize coeff (k + 2 + m) (Q ^ (k + 1)) = cn at hc ⊢
  generalize ((k + 2 + m).factorial : ℚ) = N
  push_cast at hc ⊢
  have hS : S = -(((k : ℚ) + 2 + m) - ((k : ℚ) + 1)) * cn / ((k : ℚ) + 1) := by
    rw [eq_div_iff hk1]
    linear_combination hc
  rw [hS]
  field_simp

/-- The generalized binomial coefficient at a negative integer. -/
lemma gchoose_neg (k j : ℕ) :
    gchoose (-((k + 1 : ℕ) : ℤ)) j = (-1) ^ j * ((k + j).choose j : ℚ) := by
  induction j with
  | zero => simp [gchoose]
  | succ j ih =>
    have hstep : gchoose (-((k + 1 : ℕ) : ℤ)) (j + 1) =
        gchoose (-((k + 1 : ℕ) : ℤ)) j * (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) - (j : ℚ)) /
          ((j : ℚ) + 1) := by
      unfold gchoose
      rw [prod_range_succ, Nat.factorial_succ]
      have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    have hc : ((k + (j + 1)).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
        ((k : ℚ) + j + 1) * ((k + j).choose j : ℚ) := by
      have h2 := Nat.add_one_mul_choose_eq (k + j) j
      have h3 : ((k + j + 1 : ℕ) : ℚ) * ((k + j).choose j : ℚ) =
          ((k + j + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by exact_mod_cast h2
      rw [show k + (j + 1) = k + j + 1 from by omega]
      push_cast at h3
      linear_combination -h3
    have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
    rw [hstep, ih, div_eq_iff hj1, pow_succ]
    push_cast
    linear_combination ((-1 : ℚ) ^ j) * hc

/-- A solution of the recursion for `R` is the signed array of coefficients of `exp(t Q(x))`. -/
lemma R_eq (β : ℕ → ℚ) (Q : PowerSeries ℚ) (R : ℕ → ℕ → ℚ)
    (hU : ∀ n k : ℕ, 1 ≤ k → k < n → ((n : ℚ) - (k : ℚ)) * expCoeff Q n k =
      -∑ j ∈ Icc 2 (n - k + 1),
        β j * ((k + j - 1).choose j : ℚ) * expCoeff Q n (k + j - 1))
    (hdiag : ∀ n : ℕ, R n n = expCoeff Q n n)
    (hR : ∀ n k : ℕ, 1 ≤ k → k < n → R n k = 1 / ((n : ℚ) - (k : ℚ)) *
      ∑ j ∈ Icc 2 (n - k + 1), β j * gchoose (-(k : ℤ)) j * R n (k + j - 1)) :
    ∀ m n k : ℕ, 1 ≤ k → n = k + m → R n k = (-1) ^ m * expCoeff Q n k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n k hk hn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.add_zero] at hn
      subst hn
      rw [hdiag, pow_zero, one_mul]
    · have hkn : k < n := by omega
      have hne : (n : ℚ) - (k : ℚ) ≠ 0 := by
        have hlt : (k : ℚ) < (n : ℚ) := by exact_mod_cast hkn
        exact sub_ne_zero.mpr (ne_of_gt hlt)
      rw [hR n k hk hkn]
      have hterm : ∀ j ∈ Icc 2 (n - k + 1), β j * gchoose (-(k : ℤ)) j * R n (k + j - 1) =
          (-1) ^ (m + 1) * (β j * ((k + j - 1).choose j : ℚ) * expCoeff Q n (k + j - 1)) := by
        intro j hj
        rw [mem_Icc] at hj
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [ih (m - (j - 1)) (by omega) n (k' + 1 + j - 1) (by omega) (by omega), gchoose_neg,
          show k' + 1 + j - 1 = k' + j from by omega]
        have hpow : (-1 : ℚ) ^ j * (-1) ^ (m - (j - 1)) = (-1) ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (β j * ((k' + j).choose j : ℚ) * expCoeff Q n (k' + j)) * hpow
      rw [sum_congr rfl hterm, ← mul_sum]
      have h := hU n k hk hkn
      rw [pow_succ, one_div, inv_mul_eq_iff_eq_mul₀ hne]
      linear_combination (-(-1 : ℚ) ^ m) * h

/-- The recursion for `e`, in terms of `(-1)^(i+1) e(i-1)` and the sequence `c`. -/
lemma e_rec (c e : ℕ → ℚ) (hc1 : c 1 = 1)
    (he : ∀ n : ℕ, 1 ≤ n → e n = (n : ℚ) * ((-1 : ℚ) ^ n * c (n + 1)) -
      ∑ j ∈ Icc 1 (n - 1),
        ((n + 1).choose (j + 1) : ℚ) * ((-1 : ℚ) ^ (n - j) * c (n - j + 1)) * e j)
    (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Icc 2 n, (n.choose i : ℚ) * ((-1 : ℚ) ^ (i + 1) * e (i - 1)) * c (n - i + 1) =
      ((n : ℚ) - 1) * c n := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  have hq := he (p + 1) (by omega)
  rw [Nat.add_sub_cancel, sum_Icc_one] at hq
  rw [sum_Icc_two, sum_range_succ]
  have e1 : ∀ i ∈ range p, ((p + 2).choose (i + 2) : ℚ) *
      ((-1 : ℚ) ^ (i + 2 + 1) * e (i + 2 - 1)) * c (p + 2 - (i + 2) + 1) =
      (-1 : ℚ) ^ (i + 1) * (((p + 2).choose (i + 2) : ℚ) * c (p - i + 1) * e (i + 1)) := by
    intro i _
    have h3 : (-1 : ℚ) ^ (i + 2 + 1) = (-1) ^ (i + 1) := by
      rw [show i + 2 + 1 = i + 1 + 2 from by omega, pow_add]; norm_num
    rw [show i + 2 - 1 = i + 1 from rfl, show p + 2 - (i + 2) + 1 = p - i + 1 from by omega, h3]
    ring
  have e2 : ∀ i ∈ range p, ((p + 1 + 1).choose (i + 1 + 1) : ℚ) *
      ((-1 : ℚ) ^ (p + 1 - (i + 1)) * c (p + 1 - (i + 1) + 1)) * e (i + 1) =
      (-1 : ℚ) ^ (p + 1) *
        ((-1 : ℚ) ^ (i + 1) * (((p + 2).choose (i + 2) : ℚ) * c (p - i + 1) * e (i + 1))) := by
    intro i hi
    rw [mem_range] at hi
    have hpow : (-1 : ℚ) ^ (p - i) = (-1) ^ (p + 1) * (-1) ^ (i + 1) := by
      rw [← pow_add, show p + 1 + (i + 1) = (p - i) + 2 * (i + 1) from by omega, pow_add, pow_mul]
      norm_num
    rw [show p + 1 - (i + 1) = p - i from by omega, hpow]
    ring
  rw [sum_congr rfl e2, ← mul_sum] at hq
  rw [sum_congr rfl e1, show p + 2 - 1 = p + 1 from rfl,
    show p + 2 - (p + 2) + 1 = 1 from by omega, Nat.choose_self, hc1]
  generalize (∑ i ∈ range p, (-1 : ℚ) ^ (i + 1) *
    (((p + 2).choose (i + 2) : ℚ) * c (p - i + 1) * e (i + 1))) = S at hq ⊢
  have hsq : (-1 : ℚ) ^ (p + 1) * (-1) ^ (p + 1) = 1 := by rw [← mul_pow]; norm_num
  have hp3 : (-1 : ℚ) ^ (p + 2 + 1) = (-1) ^ (p + 1) := by
    rw [show p + 2 + 1 = p + 1 + 2 from by omega, pow_add]; norm_num
  rw [hp3]
  rw [show p + 1 + 1 = p + 2 from rfl] at hq
  push_cast at hq ⊢
  linear_combination ((-1 : ℚ) ^ (p + 1)) * hq + (((p : ℚ) + 1) * c (p + 2) - S) * hsq

end OMA.S_mo_488757

open OMA.S_mo_488757 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_488757.main := by
  intro a b c R ha0 ha1 hb hc0 hAB hRdiag hR
  have hA1 : (a 1 : ℚ) ≠ 0 := by exact_mod_cast ha1
  have hA0 : constantCoeff (egf fun n => (a n : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]; simp [ha0]
  have hB0 : constantCoeff (egf c) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]; simp [hc0]
  have hA1c : coeff 1 (egf fun n => (a n : ℚ)) = (a 1 : ℚ) := by
    rw [coeff_egf]; simp
  have hne : ∀ n k : ℕ, k < n → (n : ℚ) - (k : ℚ) ≠ 0 := by
    intro n k hkn
    have hlt : (k : ℚ) < (n : ℚ) := by exact_mod_cast hkn
    exact sub_ne_zero.mpr (ne_of_gt hlt)
  -- the differential equation for A
  have hgA := gen_g (fun n => (a n : ℚ)) (fun j => (b (j - 1) : ℚ) / (a 1 : ℚ) ^ (j - 1))
    (by simp [ha0]) (fun n hn => b_rec a b ha1 hb n hn)
  -- the linear coefficient of B
  have hB1 : coeff 1 (egf c) = 1 / (a 1 : ℚ) := by
    have h := congrArg (coeff 1) hAB
    rw [coeff_subst_range _ _ hB0, coeff_one_X, sum_range_succ, sum_range_one,
      coeff_zero_eq_constantCoeff_apply, hA0, zero_mul, zero_add, pow_one, hA1c] at h
    rw [eq_div_iff hA1]
    linear_combination h
  -- conjecture (1)
  have C1 : ∀ n k : ℕ, 1 ≤ k → k < n →
      expCoeff (egf fun n => (a n : ℚ)) n k = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Icc 2 (n - k + 1),
          (b (j - 1) : ℚ) / (a 1 : ℚ) ^ (j - 1) * (n.choose j : ℚ) *
            expCoeff (egf fun n => (a n : ℚ)) (n - j + 1) k := by
    intro n k hk hkn
    have h := gen_T _ _ hA0 hgA n k hk hkn
    rw [one_div, eq_inv_mul_iff_mul_eq₀ (hne n k hkn)]
    exact h
  have C1b : ∀ n : ℕ, expCoeff (egf fun n => (a n : ℚ)) n n = (a 1 : ℚ) ^ n := by
    intro n
    simp only [expCoeff]
    rw [coeff_pow_self _ hA0, hA1c]
    have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  -- R is the signed array of coefficients of exp(t B(x))
  have hRU := R_eq (fun j => (b (j - 1) : ℚ) / (a 1 : ℚ) ^ (j - 1)) (egf c) R
    (fun n k hk hkn => gen_U _ _ _ hB0 hAB hgA n k hk hkn)
    (by
      intro n
      rw [hRdiag]
      simp only [expCoeff]
      rw [coeff_pow_self _ hB0, hB1, one_div_pow]
      have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp)
    hR
  -- conjecture (2), first part
  have C2a : ∀ n : ℕ, 1 ≤ n → (-1 : ℚ) ^ (n - 1) * R n 1 = c n := by
    intro n hn
    rw [hRU (n - 1) n 1 le_rfl (by omega)]
    simp only [expCoeff, pow_one, coeff_egf]
    have hsq : (-1 : ℚ) ^ (n - 1) * (-1) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
    have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [Nat.factorial_one, Nat.cast_one, div_one, ← mul_assoc, hsq, one_mul]
    field_simp
  -- conjecture (2), second part
  have hCs : (egf fun m => if m = 0 then 0 else R m 1) = -(rescale (-1 : ℚ) (egf c)) := by
    ext m
    rw [coeff_egf, map_neg, coeff_rescale, coeff_egf]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hc0]
    · rw [if_neg (by omega), ← C2a m hm]
      have hpm : (-1 : ℚ) ^ m * (-1) ^ (m - 1) = -1 := by
        rw [← pow_add, show m + (m - 1) = 2 * (m - 1) + 1 from by omega, pow_succ, pow_mul]
        norm_num
      linear_combination (R m 1 / (m.factorial : ℚ)) * hpm
  have C2b : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      R n k = expCoeff (egf fun m => if m = 0 then 0 else R m 1) n k := by
    intro n k hk hkn
    rw [hCs, hRU (n - k) n k hk (by omega)]
    simp only [expCoeff]
    have hneg : ((-1 : PowerSeries ℚ)) ^ k = C ((-1 : ℚ) ^ k) := by simp
    rw [neg_pow (rescale (-1 : ℚ) (egf c)) k, hneg, coeff_C_mul, ← map_pow, coeff_rescale]
    have hpow : (-1 : ℚ) ^ k * (-1) ^ n = (-1) ^ (n - k) := by
      rw [← pow_add, show k + n = (n - k) + 2 * k from by omega, pow_add, pow_mul]
      norm_num
    rw [← hpow]
    ring
  -- conjecture (3)
  have C3 : a 1 = 1 → ∀ e : ℕ → ℚ,
      (∀ n : ℕ, 1 ≤ n → e n = (n : ℚ) * ((-1 : ℚ) ^ n * c (n + 1)) -
        ∑ j ∈ Icc 1 (n - 1),
          ((n + 1).choose (j + 1) : ℚ) * ((-1 : ℚ) ^ (n - j) * c (n - j + 1)) * e j) →
      (∀ n k : ℕ, 1 ≤ k → k < n →
        expCoeff (egf fun n => (a n : ℚ)) n k = 1 / ((n : ℚ) - (k : ℚ)) *
          ∑ j ∈ Icc 2 (n - k + 1),
            e (j - 1) * gchoose (-(k : ℤ)) j *
              expCoeff (egf fun n => (a n : ℚ)) n (k + j - 1)) ∧
      (∀ n : ℕ, expCoeff (egf fun n => (a n : ℚ)) n n = 1) := by
    intro ha11 e he
    refine ⟨?_, fun n => by rw [C1b n, ha11]; simp⟩
    intro n k hk hkn
    have hc1 : c 1 = 1 := by
      have h := hB1
      rw [coeff_egf, ha11] at h
      simpa using h
    have hsA : HasSubst (egf fun n => (a n : ℚ)) := HasSubst.of_constantCoeff_zero' hA0
    have hsB : HasSubst (egf c) := HasSubst.of_constantCoeff_zero' hB0
    -- B is also a left inverse of A
    have hunit : IsUnit (coeff 1 (egf fun n => (a n : ℚ))) := by
      rw [hA1c]; exact isUnit_iff_ne_zero.mpr hA1
    have hl : PowerSeries.subst (egf fun n => (a n : ℚ))
        (substInvOfIsUnit (egf fun n => (a n : ℚ)) hunit) = X :=
      subst_substInvOfIsUnit_left _ hA0 hunit
    have hBQ : egf c = substInvOfIsUnit (egf fun n => (a n : ℚ)) hunit := by
      have h1 := subst_comp_subst_apply hsA hsB
        (substInvOfIsUnit (egf fun n => (a n : ℚ)) hunit)
      rw [hl, hAB, subst_X hsB, X_subst] at h1
      exact h1
    have hBA : PowerSeries.subst (egf fun n => (a n : ℚ)) (egf c) = X := by
      rw [hBQ]; exact hl
    -- the differential equation for B and the row recursion for T
    have hgB := gen_g c (fun j => (-1 : ℚ) ^ (j + 1) * e (j - 1)) hc0
      (fun n hn => e_rec c e hc1 he n hn)
    have hT := gen_U _ _ _ hA0 hBA hgB n k hk hkn
    rw [one_div, eq_inv_mul_iff_mul_eq₀ (hne n k hkn), hT, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [gchoose_neg, show k' + 1 + j - 1 = k' + j from by omega, pow_succ]
    ring
  exact ⟨⟨C1, C1b⟩, C2a, C2b, C3⟩
