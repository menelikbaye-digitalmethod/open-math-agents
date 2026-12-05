import OMAStatements.S_oeis_a026735

/-!
OEIS A026735 (Clark Kimberling): a(n) = Sum_{k=0..floor(n/2)} T(n-k,k), T given by A026725.
Conjecture: G.f.:-1/2*(2*x^6-5*x^4+8*x^3+x-2+x*(x-1)*(x^2+x+1)*(1-4*x^3)^(1/2))/(x^6+4*x^3-1)/(x^2+x-1). - Maksym Voznyy (voznyy(AT)mail.ru), Aug 11 2009

Proof. With D(r) = T(2r+1, r), the entries that the extra term adds, induction on n gives the
explicit formula T(n, k) = C(n, k) + sum_r D(r) C(n-2r-3, k-r-1) (`expl`), so D(m) = C(2m+1, m) +
sum_(r<m) D(r) C(2(m-1-r), m-1-r) (`D_conv`). In series of w this is D = F + w D L with L = sum_m
C(2m, m) w^m, L^2 (1 - 4w) = 1 and 2w F = L - 1 (`Dw_eq`, `Lw_sq`, `Fw_eq`), whence 2w(1 - 4w - w^2)
D = (1 - w)(1 - 4w) L - 1 + 5w (`Dw_closed`). Summing the antidiagonals, a(n+2) = a(n+1) + a(n) +
D((n-2)/3) for n = 2 mod 3 (`anti_rec`), so (1 - X - X^2) A = 1 + X^4 D(X^3) (`anti_eq`). At w =
X^3, L(X^3) is the inverse of the square root S = (1 - 4X^3)^(1/2) of the block (`S_sq`, `L3S`), and
the block's identity follows by algebra (`key`, `gf`).
-/

namespace OMA.S_oeis_a026735

open Finset PowerSeries


/-! ### The operator θ = X d/dX on rational power series -/

/-- θ multiplies the n-th coefficient by n. -/
noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_sub (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by
  ext n
  simp [coeff_θ, mul_sub]

lemma θ_mul (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n
  simp only [coeff_θ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma θ_C (c : ℚ) : θ (C c) = 0 := by
  ext n
  rw [coeff_θ, coeff_C]
  split_ifs with h <;> simp [h]

lemma θ_one : θ 1 = 0 := by
  rw [← map_one C, θ_C]

lemma θ_ofNat (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C c, θ_C]

lemma θ_X : θ X = X := by
  ext n
  rw [coeff_θ, coeff_X]
  split_ifs with h <;> simp [h]

lemma θ_sq (F : ℚ⟦X⟧) : θ (F ^ 2) = 2 * F * θ F := by
  rw [pow_two, θ_mul]
  ring



lemma ne_zero_of_constantCoeff {G : ℚ⟦X⟧} (h : constantCoeff G ≠ 0) : G ≠ 0 := by
  intro hG
  rw [hG, map_zero] at h
  exact h rfl

lemma cc_ofNat (c : ℕ) [c.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = OfNat.ofNat c := by
  rw [← map_ofNat C c, constantCoeff_C]

/-! ### The array A026725 -/

lemma T_big (n k : ℕ) (h : n < k) : T n k = 0 := by
  rcases n with _ | _ | n
  · simp only [T]
    rw [if_neg (by omega)]
  · simp only [T]
    rw [if_neg (by omega)]
  · rw [T, if_pos h]

lemma T_zero (n : ℕ) : T n 0 = 1 := by
  rcases n with _ | _ | n
  · simp [T]
  · simp [T]
  · rw [T, if_neg (by omega), if_pos (Or.inl rfl)]

lemma T_diag (n : ℕ) : T n n = 1 := by
  rcases n with _ | _ | n
  · simp [T]
  · simp [T]
  · rw [T, if_neg (by omega), if_pos (Or.inr rfl)]

lemma T_rec (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n + 1) :
    T (n + 2) k = T (n + 1) (k - 1) + T (n + 1) k +
      (if n % 2 = 1 ∧ 2 * k = n + 1 then T n (k - 1) else 0) := by
  rw [T, if_neg (by omega), if_neg (by omega)]
  split_ifs <;> ring

/-- D(r) = T(2r + 1, r): the entries that the extra term adds, along the subdiagonal. -/
def D (r : ℕ) : ℕ := T (2 * r + 1) r

/-- What the extra terms contribute to T(n, k): sum_r D(r) C(n - 2r - 3, k - r - 1). -/
def ds (n k : ℕ) : ℕ :=
  ∑ r ∈ range n, if 2 * r + 3 ≤ n ∧ r + 1 ≤ k then D r * (n - 2 * r - 3).choose (k - r - 1) else 0

lemma ds_zero_right (n : ℕ) : ds n 0 = 0 := by
  unfold ds
  exact sum_eq_zero (fun r _ => if_neg (by omega))

lemma ds_big (n k : ℕ) (h : n ≤ k + 1) : ds n k = 0 := by
  unfold ds
  refine sum_eq_zero (fun r _ => ?_)
  split_ifs with hc
  · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  · rfl

lemma ds_succ (n k : ℕ) (hk : 1 ≤ k) :
    ds (n + 2) k = ds (n + 1) (k - 1) + ds (n + 1) k +
      (if n % 2 = 1 ∧ 2 * k = n + 1 then D (k - 1) else 0) := by
  unfold ds
  rw [sum_range_succ, if_neg (by omega), add_zero]
  have key : ∀ r ∈ range (n + 1),
      (if 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k then D r * (n + 2 - 2 * r - 3).choose (k - r - 1) else 0) =
      (if 2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k - 1 then
          D r * (n + 1 - 2 * r - 3).choose (k - 1 - r - 1) else 0) +
        (if 2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k then D r * (n + 1 - 2 * r - 3).choose (k - r - 1)
          else 0) +
        (if r = k - 1 ∧ n % 2 = 1 ∧ 2 * k = n + 1 then D r else 0) := by
    intro r _
    rcases (show (2 * r + 3 ≤ n + 1 ∧ r + 2 ≤ k) ∨ (2 * r + 3 ≤ n + 1 ∧ k = r + 1) ∨ k ≤ r ∨
      (2 * r + 3 = n + 2 ∧ k = r + 1) ∨ (2 * r + 3 = n + 2 ∧ r + 2 ≤ k) ∨
      (n + 2 < 2 * r + 3 ∧ r + 1 ≤ k) by omega) with h | h | h | h | h | h
    · have c1 : 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k := by omega
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero,
        show n + 2 - 2 * r - 3 = (n + 1 - 2 * r - 3) + 1 by omega,
        show k - r - 1 = (k - 1 - r - 1) + 1 by omega, Nat.choose_succ_succ',
        show k - 1 - r - 1 + 1 = k - r - 1 by omega]
      ring
    · have c1 : 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k := by omega
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), show k - r - 1 = 0 by omega,
        Nat.choose_zero_right, Nat.choose_zero_right]
      ring
    · have c1 : ¬ (2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k) := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · have c1 : 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k := by omega
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show n + 2 - 2 * r - 3 = 0 by omega,
        show k - r - 1 = 0 by omega, Nat.choose_zero_right]
      ring
    · have c1 : 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k := by omega
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show n + 2 - 2 * r - 3 = 0 by omega,
        Nat.choose_eq_zero_of_lt (by omega)]
      ring
    · have c1 : ¬ (2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k) := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [sum_congr rfl key, sum_add_distrib, sum_add_distrib]
  congr 1
  by_cases hP : n % 2 = 1 ∧ 2 * k = n + 1
  · rw [if_pos hP, sum_eq_single (k - 1)]
    · rw [if_pos ⟨rfl, hP⟩]
    · intro r _ hr
      rw [if_neg (by tauto)]
    · intro h
      rw [mem_range] at h
      omega
  · rw [if_neg hP]
    exact sum_eq_zero (fun r _ => if_neg (by tauto))

/-- The explicit formula: T(n, k) = C(n, k) + sum_r D(r) C(n - 2r - 3, k - r - 1). -/
theorem expl (n k : ℕ) : T n k = n.choose k + ds n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | _ | n
    · rcases k with _ | k <;> simp [T, ds]
    · rcases k with _ | _ | k
      · simp [T, ds]
      · simp [T, ds]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp [T, ds]
    · rcases (show k = 0 ∨ (1 ≤ k ∧ k ≤ n + 1) ∨ n + 2 ≤ k by omega) with hk | hk | hk
      · subst hk
        rw [T_zero, Nat.choose_zero_right, ds_zero_right]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hr := T_rec n (j + 1) (by omega) hk.2
        have hs := ds_succ n (j + 1) (by omega)
        rw [show j + 1 - 1 = j by omega] at hr hs
        rw [hr, ih (n + 1) (by omega) j, ih (n + 1) (by omega) (j + 1), hs,
          Nat.choose_succ_succ (n + 1) j]
        split_ifs with hc
        · have hD : T n j = D j := by
            rw [show n = 2 * j + 1 by omega]
            rfl
          rw [hD]
          ring
        · ring
      · rw [ds_big (n + 2) k (by omega), add_zero]
        rcases (show k = n + 2 ∨ n + 2 < k by omega) with h | h
        · subst h
          rw [T_diag, Nat.choose_self]
        · rw [T_big _ _ h, Nat.choose_eq_zero_of_lt h]

/-- The subdiagonal: D(m) = C(2m + 1, m) + sum_(r < m) D(r) C(2(m - 1 - r), m - 1 - r). -/
lemma D_conv (m : ℕ) : (D m : ℚ) = ((2 * m + 1).choose m : ℚ) +
    ∑ r ∈ range m, (D r : ℚ) * ((m - 1 - r).centralBinom : ℚ) := by
  have h := expl (2 * m + 1) m
  rw [show T (2 * m + 1) m = D m from rfl] at h
  rw [h, ds]
  push_cast
  congr 1
  rw [← sum_subset (range_subset_range.mpr (show m ≤ 2 * m + 1 by omega))]
  · refine sum_congr rfl (fun r hr => ?_)
    rw [mem_range] at hr
    rw [if_pos (by omega), Nat.centralBinom_eq_two_mul_choose,
      show 2 * m + 1 - 2 * r - 3 = 2 * (m - 1 - r) by omega,
      show m - r - 1 = m - 1 - r by omega]
  · intro r _ hr
    rw [mem_range] at hr
    rw [if_neg (by omega)]

/-! ### The subdiagonal series in w -/

noncomputable def Dw : ℚ⟦X⟧ := PowerSeries.mk fun m => (D m : ℚ)

noncomputable def Lw : ℚ⟦X⟧ := PowerSeries.mk fun m => (m.centralBinom : ℚ)

noncomputable def Fw : ℚ⟦X⟧ := PowerSeries.mk fun m => ((2 * m + 1).choose m : ℚ)

lemma Dw_eq : Dw = Fw + X * (Dw * Lw) := by
  ext m
  rw [map_add]
  rcases m with _ | m
  · simp only [Dw, Fw, coeff_mk, coeff_zero_X_mul, add_zero]
    rw [D_conv 0]
    simp
  · rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Dw, Fw, Lw, coeff_mk]
    rw [D_conv (m + 1)]
    congr 1

lemma Fw_eq : 2 * X * Fw = Lw - 1 := by
  ext m
  rcases m with _ | m
  · simp [Fw, Lw]
  · rw [mul_assoc, show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, coeff_succ_X_mul,
      map_sub, coeff_one, if_neg (by omega), sub_zero]
    simp only [Fw, Lw, coeff_mk]
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Nat.choose_succ_succ, Nat.choose_symm_half]
    push_cast
    ring

lemma θ_const (F : ℚ⟦X⟧) : constantCoeff (θ F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_θ]
  simp

lemma θLw : (1 - 4 * X) * θ Lw = 2 * X * Lw := by
  ext m
  rcases m with _ | m
  · simp [θ_const]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
      coeff_C_mul, coeff_succ_X_mul, mul_assoc,
      show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, coeff_succ_X_mul, coeff_θ,
      coeff_θ]
    simp only [Lw, coeff_mk]
    have h := Nat.succ_mul_centralBinom_succ m
    have hq : ((m + 1 : ℕ) : ℚ) * ((m + 1).centralBinom : ℚ) =
        2 * (2 * m + 1) * (m.centralBinom : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢
    linear_combination hq

lemma θ_const_eq {F : ℚ⟦X⟧} (h : θ F = 0) : F = C (constantCoeff F) := by
  ext n
  rcases n with _ | n
  · simp
  · have := congrArg (coeff (n + 1)) h
    rw [coeff_θ, map_zero] at this
    rw [coeff_C, if_neg (by omega)]
    have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left h1

lemma Lw_const : constantCoeff Lw = 1 := by
  simp [Lw, ← coeff_zero_eq_constantCoeff_apply]

/-- Lw = 1/sqrt(1 - 4w): Lw^2 (1 - 4w) = 1. -/
lemma Lw_sq : Lw ^ 2 * (1 - 4 * X) = 1 := by
  have h : θ (Lw ^ 2 * (1 - 4 * X)) = 0 := by
    rw [θ_mul, θ_sq, θ_sub, θ_one, θ_mul, θ_ofNat, θ_X]
    linear_combination (2 * Lw) * θLw
  rw [θ_const_eq h]
  simp [Lw_const]

/-- The closed form of the subdiagonal series. -/
lemma Dw_closed : 2 * X * (1 - 4 * X - X ^ 2) * Dw = (1 - X) * (1 - 4 * X) * Lw - 1 + 5 * X := by
  linear_combination (2 * X * (1 + X * Lw) * (1 - 4 * X)) * Dw_eq + (2 * X ^ 3 * Dw + X) * Lw_sq +
    ((1 + X * Lw) * (1 - 4 * X)) * Fw_eq

lemma coeff_sub_X_pow (q : ℕ) (hq : q ≠ 0) (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X ^ q : ℚ⟦X⟧)) = if q ∣ n then coeff (n / q) F else 0 := by
  rw [coeff_subst_X_pow hq]
  simp

/-- The closed form at w = X^q. -/
lemma Dq_closed (q : ℕ) (hq : q ≠ 0) :
    2 * X ^ q * (1 - 4 * X ^ q - (X ^ q) ^ 2) * Dw.subst (X ^ q : ℚ⟦X⟧) =
      (1 - X ^ q) * (1 - 4 * X ^ q) * Lw.subst (X ^ q : ℚ⟦X⟧) - 1 + 5 * X ^ q := by
  have ha : HasSubst (X ^ q : ℚ⟦X⟧) := HasSubst.X_pow hq
  have h := congrArg (substAlgHom ha) Dw_closed
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, substAlgHom_X ha,
    coe_substAlgHom] at h
  exact h

/-- Lw^2 (1 - 4w) = 1 at w = X^q. -/
lemma Lq_sq (q : ℕ) (hq : q ≠ 0) :
    (Lw.subst (X ^ q : ℚ⟦X⟧)) ^ 2 * (1 - 4 * X ^ q) = 1 := by
  have ha : HasSubst (X ^ q : ℚ⟦X⟧) := HasSubst.X_pow hq
  have h := congrArg (substAlgHom ha) Lw_sq
  simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, substAlgHom_X ha,
    coe_substAlgHom] at h
  exact h

lemma Lq_const (q : ℕ) (hq : q ≠ 0) : constantCoeff (Lw.subst (X ^ q : ℚ⟦X⟧)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sub_X_pow q hq, if_pos (dvd_zero q),
    Nat.zero_div, coeff_zero_eq_constantCoeff_apply, Lw_const]

/-! ### The antidiagonal sums -/

/-- The array in coordinates P(i, j) = T(i + j, j). -/
lemma P_rec (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    T (i + j) j = T (i + j - 1) (j - 1) + T (i + j - 1) j + (if i = j + 1 then D (j - 1) else 0) := by
  obtain ⟨n, hn⟩ : ∃ n, i + j = n + 2 := ⟨i + j - 2, by omega⟩
  rw [hn, T_rec n j hj (by omega), show n + 2 - 1 = n + 1 by omega]
  by_cases h : i = j + 1
  · rw [if_pos (show n % 2 = 1 ∧ 2 * j = n + 1 by omega), if_pos h,
      show D (j - 1) = T (2 * (j - 1) + 1) (j - 1) from rfl, show 2 * (j - 1) + 1 = n by omega]
  · rw [if_neg (show ¬ (n % 2 = 1 ∧ 2 * j = n + 1) by omega), if_neg h]

lemma anti_term (n j : ℕ) (hj : j ≤ n + 1) :
    T (n + 1 - j) (j + 1) = T (n - j) j + T (n - j) (j + 1) + (if n = 3 * j + 2 then D j else 0) := by
  rcases (show 2 * j + 1 ≤ n ∨ n = 2 * j ∨ n < 2 * j by omega) with h | h | h
  · have hp := P_rec (n - 2 * j) (j + 1) (by omega) (by omega)
    rw [show n - 2 * j + (j + 1) = n + 1 - j by omega, show n + 1 - j - 1 = n - j by omega,
      show j + 1 - 1 = j by omega] at hp
    rw [hp]
    by_cases h3 : n = 3 * j + 2
    · rw [if_pos (by omega), if_pos h3]
    · rw [if_neg (by omega), if_neg h3]
  · subst h
    rw [show 2 * j + 1 - j = j + 1 by omega, T_diag, show 2 * j - j = j by omega, T_diag,
      T_big j (j + 1) (by omega), if_neg (by omega)]
  · rw [T_big _ _ (by omega), T_big (n - j) j (by omega), T_big (n - j) (j + 1) (by omega),
      if_neg (by omega)]

lemma a_eq' (n : ℕ) : a n = ∑ j ∈ range (n + 1), T (n - j) j := by
  unfold a
  apply sum_subset (range_subset_range.mpr (by omega))
  intro j hj hj'
  rw [mem_range] at hj hj'
  exact T_big _ _ (by omega)

lemma anti_rec (n : ℕ) : a (n + 2) = a (n + 1) + a n + (if n % 3 = 2 then D (n / 3) else 0) := by
  have s0 : a (n + 2) = (∑ j ∈ range (n + 2), T (n + 1 - j) (j + 1)) + 1 := by
    rw [a_eq', sum_range_succ', Nat.sub_zero, T_zero]
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    rw [show n + 2 - (j + 1) = n + 1 - j by omega]
  have s1 : ∑ j ∈ range (n + 2), T (n - j) j = a n := by
    rw [a_eq', sum_range_succ, show n - (n + 1) = 0 by omega, T_big 0 (n + 1) (by omega), add_zero]
  have s2 : (∑ j ∈ range (n + 2), T (n - j) (j + 1)) + 1 = a (n + 1) := by
    rw [a_eq', sum_range_succ' (fun j => T (n + 1 - j) j), Nat.sub_zero, T_zero,
      sum_range_succ (fun j => T (n - j) (j + 1)) (n + 1), show n - (n + 1) = 0 by omega,
      T_big 0 (n + 1 + 1) (by omega), add_zero]
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    rw [show n + 1 - (j + 1) = n - j by omega]
  have s3 : ∑ j ∈ range (n + 2), (if n = 3 * j + 2 then D j else 0) =
      if n % 3 = 2 then D (n / 3) else 0 := by
    by_cases h : n % 3 = 2
    · rw [if_pos h, sum_eq_single (n / 3)]
      · rw [if_pos (by omega)]
      · intro j _ hj
        rw [if_neg (by omega)]
      · intro hj
        rw [mem_range] at hj
        omega
    · rw [if_neg h]
      exact sum_eq_zero (fun j _ => if_neg (by omega))
  rw [s0, sum_congr rfl (fun j hj => anti_term n j (by rw [mem_range] at hj; omega)),
    sum_add_distrib, sum_add_distrib, s1, s3]
  omega

/-- The antidiagonal sums as a series, and the subdiagonal series and Lw at w = X^3. -/
noncomputable def Aser : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

noncomputable def D3 : ℚ⟦X⟧ := Dw.subst (X ^ 3 : ℚ⟦X⟧)

noncomputable def L3 : ℚ⟦X⟧ := Lw.subst (X ^ 3 : ℚ⟦X⟧)

lemma anti_eq : (1 - X - X ^ 2) * Aser = 1 + X ^ 4 * D3 := by
  have h0 : a 0 = 1 := by decide
  have h1 : a 1 = 1 := by decide
  have hc : ∀ m, coeff (m + 2) ((1 - X - X ^ 2) * Aser) =
      (a (m + 2) : ℚ) - a (m + 1) - a m := by
    intro m
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_succ_X_mul, coeff_X_pow_mul',
      if_pos (by omega), show m + 2 - 2 = m by omega]
    simp [Aser]
  ext n
  rcases n with _ | _ | m
  · simp [Aser, h0]
  · rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_succ_X_mul, coeff_X_pow_mul',
      if_neg (show ¬ (2 ≤ 0 + 1) by omega), map_add, coeff_one, if_neg (show ¬ (0 + 1 = 0) by omega),
      zero_add, coeff_X_pow_mul', if_neg (show ¬ (4 ≤ 0 + 1) by omega)]
    simp [Aser, h0, h1]
  · rw [hc m, anti_rec m, map_add, coeff_one, if_neg (show ¬ (m + 1 + 1 = 0) by omega), zero_add,
      coeff_X_pow_mul']
    by_cases hm : m % 3 = 2
    · rw [if_pos hm, if_pos (show 4 ≤ m + 1 + 1 by omega), D3, coeff_sub_X_pow 3 (by norm_num),
        if_pos (show 3 ∣ m + 1 + 1 - 4 by omega), Dw, coeff_mk,
        show (m + 1 + 1 - 4) / 3 = m / 3 by omega]
      push_cast
      ring
    · rw [if_neg hm]
      split_ifs with h4
      · rw [D3, coeff_sub_X_pow 3 (by norm_num), if_neg (show ¬ 3 ∣ m + 1 + 1 - 4 by omega)]
        push_cast
        ring
      · push_cast
        ring

/-! ### The square root -/

lemma rad_const : constantCoeff (-4 * X ^ 3 : PowerSeries ℚ) = 0 := by
  simp

lemma S_sq : S ^ 2 = 1 - 4 * X ^ 3 := by
  have ha : HasSubst (-4 * X ^ 3 : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' rad_const
  rw [S, ← subst_pow ha, pow_two (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)),
    ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, PowerSeries.binomialSeries_nat, pow_one,
    ← coe_substAlgHom ha, map_add, map_one, coe_substAlgHom ha, subst_X ha]
  ring

lemma S_const : constantCoeff S = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' rad_const
  have h := constantCoeff_subst ha (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  rw [finsum_eq_single _ 0] at h
  · refine h.trans ?_
    simp
  · intro d hd
    have h0 : MvPowerSeries.constantCoeff (-4 * X ^ 3 : PowerSeries ℚ) = 0 := rad_const
    rw [map_pow, h0, zero_pow hd, smul_zero]

/-- L3 = 1/sqrt(1 - 4X^3) is the inverse of S. -/
lemma L3S : L3 * S = 1 := by
  have hsq : L3 ^ 2 * (1 - 4 * X ^ 3) = 1 := Lq_sq 3 (by norm_num)
  have h1 : (L3 * S - 1) * (L3 * S + 1) = 0 := by
    linear_combination L3 ^ 2 * S_sq + hsq
  rcases mul_eq_zero.mp h1 with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    rw [map_add, map_mul, S_const, show L3 = Lw.subst (X ^ 3 : ℚ⟦X⟧) from rfl,
      Lq_const 3 (by norm_num)] at this
    norm_num at this

/-- The block's identity before the divisions. -/
lemma key : Aser * ((X ^ 6 + 4 * X ^ 3 - 1) * (X ^ 2 + X - 1)) = C (-1 / 2 : ℚ) * (2 * X ^ 6 - 5 * X ^ 4 + 8 * X ^ 3 + X - 2 + X * (X - 1) * (X ^ 2 + X + 1) * S) := by
  have hq : 2 * X ^ 3 * (1 - 4 * X ^ 3 - (X ^ 3) ^ 2) * D3 =
      (1 - X ^ 3) * (1 - 4 * X ^ 3) * L3 - 1 + 5 * X ^ 3 := Dq_closed 3 (by norm_num)
  have h2 : C (-1 / 2 : ℚ) * 2 = -1 := by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  have hX : (2 * X ^ 3 : ℚ⟦X⟧) ≠ 0 :=
    mul_ne_zero (ne_zero_of_constantCoeff (by simp [cc_ofNat])) (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ hX
  linear_combination (X ^ 4 * (1 - X ^ 3) * S) * L3S - (X ^ 4 * (1 - X ^ 3) * L3) * S_sq +
    X ^ 4 * hq + (2 * X ^ 3 * (1 - 4 * X ^ 3 - X ^ 6)) * anti_eq - (X ^ 3 * (2 * X ^ 6 - 5 * X ^ 4 + 8 * X ^ 3 + X - 2 + X * (X - 1) * (X ^ 2 + X + 1) * S)) * h2

/-- Voznyy's generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) =
      C (-1 / 2 : ℚ) * (2 * X ^ 6 - 5 * X ^ 4 + 8 * X ^ 3 + X - 2 +
        X * (X - 1) * (X ^ 2 + X + 1) * S) *
        (X ^ 6 + 4 * X ^ 3 - 1 : PowerSeries ℚ)⁻¹ * (X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ := by
  have hk := key
  have i1 : (X ^ 6 + 4 * X ^ 3 - 1 : ℚ⟦X⟧) * (X ^ 6 + 4 * X ^ 3 - 1 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have i2 : (X ^ 2 + X - 1 : ℚ⟦X⟧) * (X ^ 2 + X - 1 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  rw [show PowerSeries.mk (fun n => (a n : ℚ)) = Aser from rfl]
  linear_combination ((X ^ 6 + 4 * X ^ 3 - 1 : ℚ⟦X⟧)⁻¹ * (X ^ 2 + X - 1 : ℚ⟦X⟧)⁻¹) * hk -
    (Aser * ((X ^ 2 + X - 1) * (X ^ 2 + X - 1 : ℚ⟦X⟧)⁻¹)) * i1 - Aser * i2





/-- Voznyy's generating function. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      C (-1 / 2 : ℚ) * (2 * X ^ 6 - 5 * X ^ 4 + 8 * X ^ 3 + X - 2 +
        X * (X - 1) * (X ^ 2 + X + 1) * S) *
        (X ^ 6 + 4 * X ^ 3 - 1 : PowerSeries ℚ)⁻¹ * (X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ :=
  gf

end OMA.S_oeis_a026735

theorem OMA.solution : type_of% @OMA.S_oeis_a026735.main :=
  OMA.S_oeis_a026735.conjecture
