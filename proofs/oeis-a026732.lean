import OMAStatements.S_oeis_a026732

/-!
OEIS A026732 (Clark Kimberling): a(n) = Sum_{k=0..n} T(n,k), T given by A026725.
Conjecture: +(-n+1)*a(n) +2*a(n-1) +3*(3*n-7)*a(n-2) -10*a(n-3) +(-23*n+95)*a(n-4) +6*a(n-5) +(11*n-95)*a(n-6) +2*a(n-7) +4*(n-7)*a(n-8)=0.

Proof. With D(r) = T(2r+1, r), the entries that the extra term adds, induction on n gives the
explicit formula T(n, k) = C(n, k) + sum_r D(r) C(n-2r-3, k-r-1) (`expl`), so D(m) = C(2m+1, m) +
sum_(r<m) D(r) C(2(m-1-r), m-1-r) (`D_conv`). In series of w this is D = F + w D L with L = sum_m
C(2m, m) w^m, L^2 (1 - 4w) = 1 and 2w F = L - 1 (`Dw_eq`, `Lw_sq`, `Fw_eq`), whence 2w(1 - 4w - w^2)
D = (1 - w)(1 - 4w) L - 1 + 5w (`Dw_closed`). Summing the rows, a(n+2) = 2 a(n+1) + D((n-1)/2) for
odd n (`rowsum_rec`), so the row sums G satisfy (1 - 2X) G = 1 + X^3 D(X^2) and, at w = X^2, (2 -
4X)(1 - 4X^2 - X^4) G = P + Q L(X^2) (`hG`). L(X^2) satisfies a first-order equation in θ = X d/dX
(`ode0`), and Mathar's recurrence is the differential equation L G = B, an identity linear in L(X^2)
(`ode`); its coefficient of X^n is the recurrence (`recur`).
-/

namespace OMA.S_oeis_a026732

open Finset PowerSeries


/-! ### The operator θ = X d/dX on rational power series -/

/-- θ multiplies the n-th coefficient by n. -/
noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_add (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by
  ext n
  simp [coeff_θ, mul_add]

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

lemma θ_X_pow (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n
  rw [coeff_θ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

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

/-- The polynomial sum_i cs_i X^i. -/
noncomputable def pl (cs : List ℚ) : ℚ⟦X⟧ := ∑ i ∈ range cs.length, C (cs.getD i 0) * X ^ i

lemma coeff_pl_mul (cs : List ℚ) (G : ℚ⟦X⟧) (n : ℕ) (h : cs.length ≤ n + 1) :
    coeff n (pl cs * G) = ∑ i ∈ range cs.length, cs.getD i 0 * coeff (n - i) G := by
  unfold pl
  rw [sum_mul, map_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]

lemma coeff_pl_big (cs : List ℚ) (n : ℕ) (h : cs.length ≤ n) : coeff n (pl cs) = 0 := by
  unfold pl
  rw [map_sum]
  refine sum_eq_zero (fun i hi => ?_)
  rw [mem_range] at hi
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]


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
      have c2 : 2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k - 1 := by omega
      have c3 : 2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k := by omega
      have c4 : ¬ (r = k - 1 ∧ n % 2 = 1 ∧ 2 * k = n + 1) := by omega
      rw [if_pos c1, if_pos c2, if_pos c3, if_neg c4, add_zero,
        show n + 2 - 2 * r - 3 = (n + 1 - 2 * r - 3) + 1 by omega,
        show k - r - 1 = (k - 1 - r - 1) + 1 by omega, Nat.choose_succ_succ',
        show k - 1 - r - 1 + 1 = k - r - 1 by omega]
      ring
    · have c1 : 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k := by omega
      have c2 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k - 1) := by omega
      have c3 : 2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k := by omega
      have c4 : ¬ (r = k - 1 ∧ n % 2 = 1 ∧ 2 * k = n + 1) := by omega
      rw [if_pos c1, if_neg c2, if_pos c3, if_neg c4, show k - r - 1 = 0 by omega,
        Nat.choose_zero_right, Nat.choose_zero_right]
      ring
    · have c1 : ¬ (2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k) := by omega
      have c2 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k - 1) := by omega
      have c3 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k) := by omega
      have c4 : ¬ (r = k - 1 ∧ n % 2 = 1 ∧ 2 * k = n + 1) := by omega
      rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
    · have c1 : 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k := by omega
      have c2 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k - 1) := by omega
      have c3 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k) := by omega
      have c4 : r = k - 1 ∧ n % 2 = 1 ∧ 2 * k = n + 1 := by omega
      rw [if_pos c1, if_neg c2, if_neg c3, if_pos c4, show n + 2 - 2 * r - 3 = 0 by omega,
        show k - r - 1 = 0 by omega, Nat.choose_zero_right]
      ring
    · have c1 : 2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k := by omega
      have c2 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k - 1) := by omega
      have c3 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k) := by omega
      have c4 : ¬ (r = k - 1 ∧ n % 2 = 1 ∧ 2 * k = n + 1) := by omega
      rw [if_pos c1, if_neg c2, if_neg c3, if_neg c4, show n + 2 - 2 * r - 3 = 0 by omega,
        Nat.choose_eq_zero_of_lt (by omega)]
      ring
    · have c1 : ¬ (2 * r + 3 ≤ n + 2 ∧ r + 1 ≤ k) := by omega
      have c2 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k - 1) := by omega
      have c3 : ¬ (2 * r + 3 ≤ n + 1 ∧ r + 1 ≤ k) := by omega
      have c4 : ¬ (r = k - 1 ∧ n % 2 = 1 ∧ 2 * k = n + 1) := by omega
      rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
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

/-! ### The row sums -/

lemma rowsum_rec (n : ℕ) :
    (a (n + 2) : ℚ) = 2 * a (n + 1) + (if n % 2 = 1 then (D (n / 2) : ℚ) else 0) := by
  have e1 : (a (n + 2) : ℚ) = ∑ j ∈ range (n + 1), (T (n + 2) (j + 1) : ℚ) + 1 + 1 := by
    unfold a
    push_cast
    rw [sum_range_succ, sum_range_succ', T_zero, T_diag]
    push_cast
    ring
  have e2 : (a (n + 1) : ℚ) = ∑ j ∈ range (n + 1), (T (n + 1) j : ℚ) + 1 := by
    unfold a
    push_cast
    rw [sum_range_succ, T_diag]
    push_cast
    ring
  have e3 : (a (n + 1) : ℚ) = ∑ j ∈ range (n + 1), (T (n + 1) (j + 1) : ℚ) + 1 := by
    unfold a
    push_cast
    rw [sum_range_succ', T_zero]
    push_cast
    ring
  have e4 : ∑ j ∈ range (n + 1), (T (n + 2) (j + 1) : ℚ) =
      ∑ j ∈ range (n + 1), ((T (n + 1) j : ℚ) + T (n + 1) (j + 1) +
        (if n % 2 = 1 ∧ 2 * (j + 1) = n + 1 then (T n j : ℚ) else 0)) := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [T_rec n (j + 1) (by omega) (by omega), show j + 1 - 1 = j by omega]
    push_cast
    split_ifs <;> ring
  have e5 : ∑ j ∈ range (n + 1),
      (if n % 2 = 1 ∧ 2 * (j + 1) = n + 1 then (T n j : ℚ) else 0) =
      if n % 2 = 1 then (D (n / 2) : ℚ) else 0 := by
    by_cases hn : n % 2 = 1
    · rw [if_pos hn, sum_eq_single (n / 2)]
      · rw [if_pos ⟨hn, by omega⟩, show D (n / 2) = T (2 * (n / 2) + 1) (n / 2) from rfl,
          show 2 * (n / 2) + 1 = n by omega]
      · intro j _ hj
        rw [if_neg (by omega)]
      · intro h
        rw [mem_range] at h
        omega
    · rw [if_neg hn]
      exact sum_eq_zero (fun j _ => if_neg (by tauto))
  rw [e1, e4, sum_add_distrib, sum_add_distrib, e5]
  linarith [e2, e3]

/-- The row sums as a series. -/
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

/-- The subdiagonal series and Lw at w = X^2. -/
noncomputable def D2 : ℚ⟦X⟧ := Dw.subst (X ^ 2 : ℚ⟦X⟧)

noncomputable def L2 : ℚ⟦X⟧ := Lw.subst (X ^ 2 : ℚ⟦X⟧)

lemma G_eq : (1 - 2 * X) * G = 1 + X ^ 3 * D2 := by
  have h0 : a 0 = 1 := by decide
  have h1 : a 1 = 2 := by decide
  have hc : ∀ m, coeff (m + 1) ((1 - 2 * X) * G) = (a (m + 1) : ℚ) - 2 * a m := by
    intro m
    rw [sub_mul, one_mul, map_sub, mul_assoc, show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm,
      coeff_C_mul, coeff_succ_X_mul]
    simp [G]
  ext n
  rcases n with _ | _ | m
  · simp [G, h0]
  · rw [hc 0, map_add, coeff_one, if_neg (show ¬ (0 + 1 = 0) by omega), zero_add, coeff_X_pow_mul',
      if_neg (show ¬ (3 ≤ 0 + 1) by omega), h0, h1]
    norm_num
  · rw [hc (m + 1), rowsum_rec m, map_add, coeff_one, if_neg (show ¬ (m + 1 + 1 = 0) by omega),
      zero_add, coeff_X_pow_mul']
    by_cases hm : m % 2 = 1
    · rw [if_pos hm, if_pos (show 3 ≤ m + 1 + 1 by omega), D2, coeff_sub_X_pow 2 (by norm_num),
        if_pos (show 2 ∣ m + 1 + 1 - 3 by omega), Dw, coeff_mk,
        show (m + 1 + 1 - 3) / 2 = m / 2 by omega]
      ring
    · rw [if_neg hm]
      split_ifs with h3
      · rw [D2, coeff_sub_X_pow 2 (by norm_num), if_neg (show ¬ 2 ∣ m + 1 + 1 - 3 by omega)]
        ring
      · ring

/-- The row sums in closed form. -/
lemma hG : (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5) * G = (2 - X - 8 * X ^ 2 + 5 * X ^ 3 - 2 * X ^ 4) + (X - 5 * X ^ 3 + 4 * X ^ 5) * L2 := by
  have hq : 2 * X ^ 2 * (1 - 4 * X ^ 2 - (X ^ 2) ^ 2) * D2 =
      (1 - X ^ 2) * (1 - 4 * X ^ 2) * L2 - 1 + 5 * X ^ 2 := Dq_closed 2 (by norm_num)
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℚ)))
  linear_combination (2 * X ^ 2 * (1 - 4 * X ^ 2 - X ^ 4)) * G_eq + X ^ 3 * hq

/-- L2 = 1/sqrt(1 - 4X^2) satisfies a first-order equation. -/
lemma ode0 : (2 - 8 * X ^ 2) * θ L2 = (8 * X ^ 2) * L2 := by
  have hsq : L2 ^ 2 * (1 - 4 * X ^ 2) = 1 := Lq_sq 2 (by norm_num)
  have h := congrArg θ hsq
  simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg, Nat.cast_ofNat] at h
  have hL : L2 ≠ 0 := ne_zero_of_constantCoeff (by
    rw [show L2 = Lw.subst (X ^ 2 : ℚ⟦X⟧) from rfl, Lq_const 2 (by norm_num)]
    norm_num)
  apply mul_left_cancel₀ hL
  linear_combination h

/-- Mathar's recurrence as a differential equation: L G = B. -/
lemma ode : pl [-1, 0, 9, 0, -23, 0, 11, 0, 4] * θ (G) + pl [1, 2, -3, -10, 3, 6, -29, 2, 4] * G = pl [1, 2, -3, -8, 7, 18, -5] := by
  have e1 : (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5) * G = (2 - X - 8 * X ^ 2 + 5 * X ^ 3 - 2 * X ^ 4) + (X - 5 * X ^ 3 + 4 * X ^ 5) * L2 := hG
  have e2 : (-4 * X - 16 * X ^ 2 + 48 * X ^ 3 - 8 * X ^ 4 + 20 * X ^ 5) * G + (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5) * θ (G) =
      (-X - 16 * X ^ 2 + 15 * X ^ 3 - 8 * X ^ 4) + (X - 15 * X ^ 3 + 20 * X ^ 5) * L2 + (X - 5 * X ^ 3 + 4 * X ^ 5) * θ (L2) := by
    have h := congrArg θ e1
    simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg, Nat.cast_ofNat] at h
    linear_combination h
  have o1 := ode0
  have hK : ((-4 + 8 * X) : ℚ⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff (by simp [cc_ofNat])
  have h : (-4 + 8 * X) * ((-1 + 9 * X ^ 2 - 23 * X ^ 4 + 11 * X ^ 6 + 4 * X ^ 8) * θ (G) + (1 + 2 * X - 3 * X ^ 2 - 10 * X ^ 3 + 3 * X ^ 4 + 6 * X ^ 5 - 29 * X ^ 6 + 2 * X ^ 7 + 4 * X ^ 8) * G) = (-4 + 8 * X) * (1 + 2 * X - 3 * X ^ 2 - 8 * X ^ 3 + 7 * X ^ 4 + 18 * X ^ 5 - 5 * X ^ 6) := by
    linear_combination (-2 + 22 * X ^ 2 - 32 * X ^ 4) * e1 + (2 - 10 * X ^ 2 + 8 * X ^ 4) * e2 + (X - 6 * X ^ 3 + 9 * X ^ 5 - 4 * X ^ 7) * o1
  have ha1 : pl [-1, 0, 9, 0, -23, 0, 11, 0, 4] = (-1 + 9 * X ^ 2 - 23 * X ^ 4 + 11 * X ^ 6 + 4 * X ^ 8) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha0 : pl [1, 2, -3, -10, 3, 6, -29, 2, 4] = (1 + 2 * X - 3 * X ^ 2 - 10 * X ^ 3 + 3 * X ^ 4 + 6 * X ^ 5 - 29 * X ^ 6 + 2 * X ^ 7 + 4 * X ^ 8) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have hB : pl [1, 2, -3, -8, 7, 18, -5] = (1 + 2 * X - 3 * X ^ 2 - 8 * X ^ 3 + 7 * X ^ 4 + 18 * X ^ 5 - 5 * X ^ 6) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  rw [ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

/-- Mathar's recurrence. -/
theorem recur : ∀ n : ℕ, 8 ≤ n →
    (-(n : ℤ) + 1) * (a n : ℤ) + 2 * (a (n - 1) : ℤ) + 3 * (3 * (n : ℤ) - 7) * (a (n - 2) : ℤ) - 10 * (a (n - 3) : ℤ) + (-23 * (n : ℤ) + 95) * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) + (11 * (n : ℤ) - 95) * (a (n - 6) : ℤ) + 2 * (a (n - 7) : ℤ) + 4 * ((n : ℤ) - 7) * (a (n - 8) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) ode
  rw [map_add, coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_big _ _ (by norm_num; omega)] at h
  simp only [coeff_θ, G, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.sub_zero] at h
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c8 : ((n - 8 : ℕ) : ℚ) = (n : ℚ) - 8 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [c1, c2, c3, c4, c5, c6, c7, c8] at h
  have goal : (-(n : ℚ) + 1) * (a n : ℚ) + 2 * (a (n - 1) : ℚ) + 3 * (3 * (n : ℚ) - 7) * (a (n - 2) : ℚ) - 10 * (a (n - 3) : ℚ) + (-23 * (n : ℚ) + 95) * (a (n - 4) : ℚ) + 6 * (a (n - 5) : ℚ) + (11 * (n : ℚ) - 95) * (a (n - 6) : ℚ) + 2 * (a (n - 7) : ℚ) + 4 * ((n : ℚ) - 7) * (a (n - 8) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal


/-- Mathar's conjecture. -/
theorem conjecture : ∀ n : ℕ, 8 ≤ n →
      (-(n : ℤ) + 1) * (a n : ℤ) + 2 * (a (n - 1) : ℤ) + 3 * (3 * (n : ℤ) - 7) * (a (n - 2) : ℤ) - 10 * (a (n - 3) : ℤ) + (-23 * (n : ℤ) + 95) * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) + (11 * (n : ℤ) - 95) * (a (n - 6) : ℤ) + 2 * (a (n - 7) : ℤ) + 4 * ((n : ℤ) - 7) * (a (n - 8) : ℤ) = 0 :=
  recur

end OMA.S_oeis_a026732

theorem OMA.solution : type_of% @OMA.S_oeis_a026732.main :=
  OMA.S_oeis_a026732.conjecture
