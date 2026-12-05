import OMAStatements.S_oeis_a249120

namespace OMA.A249120Proof

open PowerSeries Finset

noncomputable section

/-- q^binom(j,2) times the Gaussian binomial [m,j], with q = X. -/
def qa : ℕ → ℕ → PowerSeries ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, j + 1 => qa m (j + 1) + X ^ m * qa m j

theorem qa_zero_right (m : ℕ) : qa m 0 = 1 := by
  cases m <;> rfl

theorem qa_succ_succ (m j : ℕ) : qa (m + 1) (j + 1) = qa m (j + 1) + X ^ m * qa m j := rfl

theorem qa_eq_zero : ∀ m j, m < j → qa m j = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j + 1, h => by
    rw [qa_succ_succ, qa_eq_zero m (j + 1) (by omega), qa_eq_zero m j (by omega)]; ring

def qq (n : ℕ) : PowerSeries ℤ := ∏ i ∈ range n, (1 - X ^ (i + 1))

theorem qq_succ (n : ℕ) : qq (n + 1) = qq n * (1 - X ^ (n + 1)) := by
  simp only [qq, prod_range_succ]

theorem choose_two_succ (j : ℕ) : (j + 1).choose 2 = j + j.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

theorem qa_prod : ∀ m i j, i + j = m → qa m j * qq j * qq i = X ^ (j.choose 2) * qq m := by
  intro m
  induction m with
  | zero =>
    intro i j h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [qa, qq]
  | succ m ih =>
    intro i j h
    cases j with
    | zero =>
      obtain rfl : i = m + 1 := by omega
      simp [qa_zero_right, qq]
    | succ j =>
      cases i with
      | zero =>
        obtain rfl : j = m := by omega
        have h1 := ih 0 j (by omega)
        rw [qa_succ_succ, qa_eq_zero j (j + 1) (by omega), choose_two_succ, qq_succ]
        simp only [qq, prod_range_zero, mul_one] at h1 ⊢
        rw [pow_add]
        linear_combination (X ^ j * (1 - X ^ (j + 1))) * h1
      | succ i =>
        have h1 := ih i (j + 1) (by omega)
        have h2 := ih (i + 1) j (by omega)
        have hm : m = i + j + 1 := by omega
        subst hm
        rw [qa_succ_succ, choose_two_succ, qq_succ, qq_succ, qq_succ]
        rw [choose_two_succ, qq_succ] at h1
        rw [qq_succ] at h2
        linear_combination (1 - X ^ (i + 1)) * h1 + X ^ (i + j + 1) * (1 - X ^ (j + 1)) * h2

abbrev D := DualNumber (PowerSeries ℤ)

open TrivSqZeroExt

theorem rothe (x y : D) (m : ℕ) : ∏ i ∈ range m, (x + y * inl (X ^ i)) =
    ∑ p ∈ antidiagonal m, inl (qa m p.2) * x ^ p.1 * y ^ p.2 := by
  induction m with
  | zero => simp [qa]
  | succ m ih =>
    have S1 := (Nat.sum_antidiagonal_succ (n := m)
        (f := fun p : ℕ × ℕ => inl (qa m p.2) * x ^ p.1 * y ^ p.2)).symm.trans
      (Nat.sum_antidiagonal_succ' (n := m) (f := fun p : ℕ × ℕ => inl (qa m p.2) * x ^ p.1 * y ^ p.2))
    simp only [qa_eq_zero m (m + 1) (by omega), qa_zero_right, inl_zero, inl_one, zero_mul,
      zero_add, pow_zero, mul_one, one_mul] at S1
    rw [prod_range_succ, ih, Nat.sum_antidiagonal_succ']
    simp only [qa_succ_succ, qa_zero_right, inl_one, one_mul, pow_zero, mul_one]
    rw [mul_add, Finset.sum_mul, Finset.sum_mul]
    have e1 : ∑ p ∈ antidiagonal m, inl (qa m p.2) * x ^ p.1 * y ^ p.2 * x =
        ∑ p ∈ antidiagonal m, inl (qa m p.2) * x ^ (p.1 + 1) * y ^ p.2 :=
      Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ antidiagonal m, inl (qa m p.2) * x ^ p.1 * y ^ p.2 * (y * inl (X ^ m)) =
        ∑ p ∈ antidiagonal m, inl (X ^ m * qa m p.2) * x ^ p.1 * y ^ (p.2 + 1) :=
      Finset.sum_congr rfl fun p _ => by rw [inl_mul]; ring
    rw [e1, e2, S1]
    simp only [inl_add, add_mul, Finset.sum_add_distrib]
    ring

theorem fst_prod_range (f : ℕ → D) (n : ℕ) :
    (∏ i ∈ range n, f i).fst = ∏ i ∈ range n, (f i).fst := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, prod_range_succ, TrivSqZeroExt.fst_mul, ih]

theorem prodA (n : ℕ) :
    ∏ x ∈ range n, (X ^ n - X ^ x : PowerSeries ℤ) = (-1) ^ n * X ^ (n.choose 2) * qq n := by
  have h1 : ∏ x ∈ range n, (X ^ n - X ^ x : PowerSeries ℤ) =
      ∏ x ∈ range n, (X ^ x * (X ^ (n - 1 - x + 1) - 1)) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    rw [mul_sub, ← pow_add, mul_one]
    congr 2
    omega
  have h2 : ∏ x ∈ range n, (X ^ (n - 1 - x + 1) - 1 : PowerSeries ℤ) =
      ∏ x ∈ range n, (X ^ (x + 1) - 1) :=
    Finset.prod_range_reflect (fun j => (X ^ (j + 1) - 1 : PowerSeries ℤ)) n
  have h3 : ∏ x ∈ range n, (X ^ (x + 1) - 1 : PowerSeries ℤ) =
      ∏ x ∈ range n, ((-1) * (1 - X ^ (x + 1))) :=
    Finset.prod_congr rfl fun x _ => by ring
  have h4 : ∑ x ∈ range n, x = n.choose 2 := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  rw [h1, prod_mul_distrib, h2, h3, prod_mul_distrib, prod_const, card_range,
    prod_pow_eq_pow_sum, h4, qq]
  ring

theorem prodB (n : ℕ) :
    ∏ x ∈ range n, (X ^ n + (-1) * X ^ (n + (x + 1)) : PowerSeries ℤ) = X ^ (n * n) * qq n := by
  have h1 : ∏ x ∈ range n, (X ^ n + (-1) * X ^ (n + (x + 1)) : PowerSeries ℤ) =
      ∏ x ∈ range n, (X ^ n * (1 - X ^ (x + 1))) :=
    Finset.prod_congr rfl fun x _ => by ring
  rw [h1, prod_mul_distrib, prod_const, card_range, ← pow_mul, qq]

theorem snd_inl_mul (r : PowerSeries ℤ) (z : D) : (inl r * z).snd = r * z.snd := by
  rw [DualNumber.snd_mul]
  simp

theorem snd_y_pow (j : ℕ) :
    ((inl (-1) + inr (-1) : D) ^ j).snd = (-1) ^ j * (j : PowerSeries ℤ) := by
  rw [TrivSqZeroExt.snd_pow]
  cases j with
  | zero => simp
  | succ j =>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, fst_inl, fst_inr, snd_inl, snd_inr,
      add_zero, zero_add, Nat.pred_succ, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- The z-derivative of the homogenized q-binomial theorem at the centre. -/
theorem MI (n : ℕ) :
    -((-1) ^ n * X ^ (n.choose 2) * qq n * (X ^ (n * n) * qq n) * X ^ n) =
      ∑ p ∈ antidiagonal (2 * n + 1),
        qa (2 * n + 1) p.2 * X ^ (n * p.1) * ((-1) ^ p.2 * (p.2 : PowerSeries ℤ)) := by
  have h := congrArg TrivSqZeroExt.snd
    (rothe (inl (X ^ n)) (inl (-1) + inr (-1)) (2 * n + 1))
  rw [TrivSqZeroExt.snd_sum] at h
  have hr : ∀ p ∈ antidiagonal (2 * n + 1),
      (inl (qa (2 * n + 1) p.2) * inl (X ^ n) ^ p.1 * (inl (-1) + inr (-1) : D) ^ p.2).snd =
        qa (2 * n + 1) p.2 * X ^ (n * p.1) * ((-1) ^ p.2 * (p.2 : PowerSeries ℤ)) := by
    intro p _
    rw [inl_pow, ← inl_mul, snd_inl_mul, snd_y_pow, ← pow_mul]
  rw [Finset.sum_congr rfl hr] at h
  rw [← h]
  rw [show 2 * n + 1 = n + (n + 1) by ring, prod_range_add, prod_range_succ']
  set f : ℕ → D := fun i => inl (X ^ n) + (inl (-1) + inr (-1)) * inl (X ^ i) with hf
  have hc0 : (f (n + 0)).fst = 0 := by simp [hf]
  have hc1 : (f (n + 0)).snd = -X ^ n := by simp [hf]
  have hA : (∏ x ∈ range n, f x).fst = (-1) ^ n * X ^ (n.choose 2) * qq n := by
    rw [fst_prod_range, ← prodA]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [hf]
    ring
  have hB : (∏ x ∈ range n, f (n + (x + 1))).fst = X ^ (n * n) * qq n := by
    rw [fst_prod_range, ← prodB]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [hf]
  rw [DualNumber.snd_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, hc0, hc1, hA, hB]
  ring

def Pr (a b : ℕ) : PowerSeries ℤ := ∏ i ∈ Ico a b, (1 - X ^ (i + 1))

theorem qq_split {i m : ℕ} (h : i ≤ m) : qq m = qq i * Pr i m := by
  rw [qq, qq, Pr, prod_range_mul_prod_Ico _ h]

theorem one_sub_X_pow_ne_zero (i : ℕ) : (1 - X ^ (i + 1) : PowerSeries ℤ) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp at this

theorem qq_ne_zero (n : ℕ) : qq n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => one_sub_X_pow_ne_zero i

theorem cfA (i j : ℕ) : qa (i + j) j * qq j = X ^ (j.choose 2) * Pr i (i + j) := by
  have h := qa_prod (i + j) i j rfl
  rw [qq_split (show i ≤ i + j by omega)] at h
  apply mul_right_cancel₀ (qq_ne_zero i)
  linear_combination h

theorem cfB (i j : ℕ) : qa (i + j) j * qq i = X ^ (j.choose 2) * Pr j (i + j) := by
  have h := qa_prod (i + j) i j rfl
  rw [qq_split (show j ≤ i + j by omega)] at h
  apply mul_right_cancel₀ (qq_ne_zero j)
  linear_combination h

def tri (k : ℕ) : ℕ := (k + 1).choose 2

def NN (n : ℕ) : ℕ := n.choose 2 + n * n + n

def U (n k : ℕ) : PowerSeries ℤ := Pr (n + 1 + k) (2 * n + 1) * Pr (n - k) n

def Fterm (n i : ℕ) : PowerSeries ℤ :=
  qa (2 * n + 1) (2 * n + 1 - i) * X ^ (n * i) *
    ((-1) ^ (2 * n + 1 - i) * ((2 * n + 1 - i : ℕ) : PowerSeries ℤ)) * qq n

theorem expo1 (r k : ℕ) : (r + k) * r + (r + 2 * k + 1).choose 2 = NN (r + k) + tri k := by
  apply Nat.cast_injective (R := ℚ)
  simp only [NN, tri]
  push_cast [Nat.cast_choose_two]
  ring

theorem expo2 (r k : ℕ) : (r + k) * (r + k + 1 + k) + r.choose 2 = NN (r + k) + tri k := by
  apply Nat.cast_injective (R := ℚ)
  simp only [NN, tri]
  push_cast [Nat.cast_choose_two]
  ring

theorem pairk (n k r : ℕ) (h : r + k = n) :
    Fterm n (n - k) + Fterm n (n + 1 + k) =
      ((-1) ^ (n + 1) * (-1) ^ k) *
        (X ^ NN n * ((2 * (k : PowerSeries ℤ) + 1) * X ^ tri k * U n k)) := by
  subst h
  have h1 : 2 * (r + k) + 1 - r = r + 2 * k + 1 := by omega
  have h2 : 2 * (r + k) + 1 - (r + k + 1 + k) = r := by omega
  have h3 : r + k - k = r := by omega
  simp only [Fterm, U, h3, h1, h2]
  have hq : qq (r + k) = qq r * Pr r (r + k) := qq_split (by omega)
  have T1 : qa (2 * (r + k) + 1) (r + 2 * k + 1) * X ^ ((r + k) * r) * qq (r + k) =
      X ^ (NN (r + k) + tri k) * (Pr (r + k + 1 + k) (2 * (r + k) + 1) * Pr r (r + k)) := by
    rw [← expo1, hq, show 2 * (r + k) + 1 = r + (r + 2 * k + 1) by ring,
      show r + k + 1 + k = r + 2 * k + 1 by ring]
    rw [pow_add]
    linear_combination (X ^ ((r + k) * r) * Pr r (r + k)) * cfB r (r + 2 * k + 1)
  have T2 : qa (2 * (r + k) + 1) r * X ^ ((r + k) * (r + k + 1 + k)) * qq (r + k) =
      X ^ (NN (r + k) + tri k) * (Pr (r + k + 1 + k) (2 * (r + k) + 1) * Pr r (r + k)) := by
    rw [← expo2, hq, show 2 * (r + k) + 1 = (r + k + 1 + k) + r by ring]
    rw [pow_add]
    linear_combination (X ^ ((r + k) * (r + k + 1 + k)) * Pr r (r + k)) * cfA (r + k + 1 + k) r
  have s1 : ((-1 : PowerSeries ℤ)) ^ (r + 2 * k + 1) = -(-1) ^ r := by
    rw [pow_add, pow_add, pow_mul]; simp
  have s2 : ((-1 : PowerSeries ℤ)) ^ (r + k + 1) * (-1) ^ k = -(-1) ^ r := by
    rw [← pow_add, show r + k + 1 + k = r + 2 * k + 1 by ring, s1]
  rw [s1, s2]
  push_cast
  linear_combination (-(-1) ^ r * ((r : PowerSeries ℤ) + 2 * k + 1)) * T1 +
    ((-1) ^ r * (r : PowerSeries ℤ)) * T2

theorem sum_split (n : ℕ) :
    (∑ p ∈ antidiagonal (2 * n + 1),
        qa (2 * n + 1) p.2 * X ^ (n * p.1) * ((-1) ^ p.2 * (p.2 : PowerSeries ℤ))) * qq n =
      ∑ k ∈ range (n + 1), (Fterm n (n - k) + Fterm n (n + 1 + k)) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => qa (2 * n + 1) b * X ^ (n * a) * ((-1) ^ b * (b : PowerSeries ℤ))), Finset.sum_mul]
  have e : ∑ i ∈ range (2 * n + 1).succ,
      qa (2 * n + 1) (2 * n + 1 - i) * X ^ (n * i) *
        ((-1) ^ (2 * n + 1 - i) * ((2 * n + 1 - i : ℕ) : PowerSeries ℤ)) * qq n =
      ∑ i ∈ range ((n + 1) + (n + 1)), Fterm n i := by
    rw [show (2 * n + 1).succ = (n + 1) + (n + 1) by omega]
    rfl
  rw [e, Finset.sum_range_add, ← Finset.sum_range_reflect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show n + 1 - 1 - k = n - k by omega]

def J (n : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ range (n + 1), (-1) ^ k * (2 * (k : PowerSeries ℤ) + 1) * X ^ tri k

theorem finJ (n : ℕ) :
    qq n ^ 3 = ∑ k ∈ range (n + 1), (-1) ^ k * (2 * (k : PowerSeries ℤ) + 1) * X ^ tri k * U n k := by
  have h := congrArg (· * qq n) (MI n)
  rw [sum_split] at h
  rw [Finset.sum_congr rfl fun k hk => pairk n k (n - k) (by simp at hk; omega)] at h
  have hne : ((-1 : PowerSeries ℤ) ^ (n + 1) * X ^ NN n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ hne
  rw [Finset.mul_sum]
  have e2 : ∀ k ∈ range (n + 1), ((-1) ^ (n + 1) * (-1) ^ k) *
        (X ^ NN n * ((2 * (k : PowerSeries ℤ) + 1) * X ^ tri k * U n k)) =
      (-1 : PowerSeries ℤ) ^ (n + 1) * X ^ NN n *
        ((-1) ^ k * (2 * (k : PowerSeries ℤ) + 1) * X ^ tri k * U n k) :=
    fun k _ => by ring
  rw [← Finset.sum_congr rfl e2, ← h, NN]
  ring

theorem Pr_cong_aux (a : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, a ≤ i) :
    X ^ (a + 1) ∣ ∏ i ∈ s, (1 - X ^ (i + 1) : PowerSeries ℤ) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h1 := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have h2 : (X : PowerSeries ℤ) ^ (a + 1) ∣ X ^ (i + 1) :=
      pow_dvd_pow _ (by have := hs i (Finset.mem_insert_self i s); omega)
    have e : (1 - X ^ (i + 1)) * ∏ j ∈ s, (1 - X ^ (j + 1) : PowerSeries ℤ) - 1 =
        (∏ j ∈ s, (1 - X ^ (j + 1) : PowerSeries ℤ) - 1) -
          X ^ (i + 1) * ∏ j ∈ s, (1 - X ^ (j + 1) : PowerSeries ℤ) := by ring
    rw [e]
    exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

theorem Pr_cong (a b : ℕ) : X ^ (a + 1) ∣ Pr a b - 1 :=
  Pr_cong_aux a _ fun _ hi => (Finset.mem_Ico.mp hi).1

theorem tri_ge (k : ℕ) : k ≤ tri k := by
  simp only [tri]
  induction k with
  | zero => simp
  | succ k ih => rw [choose_two_succ]; omega

theorem jacobi_cong (n : ℕ) : X ^ (n + 1) ∣ qq n ^ 3 - J n := by
  rw [finJ, J, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk => ?_
  have hk' : k ≤ n := by simp at hk; omega
  have hU : (X : PowerSeries ℤ) ^ (n - k + 1) ∣ U n k - 1 := by
    have e : U n k - 1 =
        (Pr (n + 1 + k) (2 * n + 1) - 1) * Pr (n - k) n + (Pr (n - k) n - 1) := by
      simp only [U]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans (Pr_cong _ _)) _)
      (Pr_cong _ _)
  have e2 : (-1) ^ k * (2 * (k : PowerSeries ℤ) + 1) * X ^ tri k * U n k -
      (-1) ^ k * (2 * (k : PowerSeries ℤ) + 1) * X ^ tri k =
      ((-1) ^ k * (2 * (k : PowerSeries ℤ) + 1)) * (X ^ tri k * (U n k - 1)) := by ring
  rw [e2]
  apply dvd_mul_of_dvd_right
  have h3 : (X : PowerSeries ℤ) ^ (n + 1) ∣ X ^ (tri k + (n - k + 1)) :=
    pow_dvd_pow _ (by have := tri_ge k; omega)
  rw [pow_add X (tri k) (n - k + 1)] at h3
  exact h3.trans (mul_dvd_mul_left _ hU)

open OMA.S_oeis_a249120 in
theorem geom_eq (k : ℕ) (hk : 0 < k) : geomSeries k = 1 + X ^ k * geomSeries k := by
  ext m
  simp only [map_add, coeff_X_pow_mul', geomSeries, coeff_mk, coeff_one]
  by_cases hkm : k ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have e : k + d - k = d := by omega
    have hd : k ∣ k + d ↔ k ∣ d := Nat.dvd_add_right (dvd_refl k)
    simp [e, hd, hk.ne']
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hk.ne']
    · simp [hkm, Nat.not_dvd_of_pos_of_lt hm (show m < k by omega), show m ≠ 0 by omega]

open OMA.S_oeis_a249120 in
theorem geom_inv (k : ℕ) (hk : 0 < k) : (1 - X ^ k) * geomSeries k = 1 := by
  have h := geom_eq k hk
  linear_combination h

open OMA.S_oeis_a249120 in
def GG (n : ℕ) : PowerSeries ℤ := ∏ k ∈ Icc 1 n, geomSeries k

theorem GG_succ (n : ℕ) : GG (n + 1) = GG n * OMA.S_oeis_a249120.geomSeries (n + 1) := by
  simp only [GG]
  rw [prod_Icc_succ_top (by omega)]

theorem qq_GG (n : ℕ) : qq n * GG n = 1 := by
  induction n with
  | zero => simp [qq, GG]
  | succ n ih =>
    rw [qq_succ, GG_succ]
    have h := geom_inv (n + 1) (by omega)
    linear_combination (1 - X ^ (n + 1)) * OMA.S_oeis_a249120.geomSeries (n + 1) * ih + h

open OMA.S_oeis_a249120 in
theorem coeff_GG_pow (j n : ℕ) (h : j ≤ n) : coeff j (GG n ^ 3) = a000716 j := by
  induction n, h using Nat.le_induction with
  | base => rw [a000716, prod_pow]; rfl
  | succ n hn ih =>
    rw [← ih, GG_succ, geom_eq (n + 1) (by omega)]
    have e : (GG n * (1 + X ^ (n + 1) * geomSeries (n + 1))) ^ 3 =
        GG n ^ 3 + X ^ (n + 1) * (GG n ^ 3 * (3 * geomSeries (n + 1) +
          3 * X ^ (n + 1) * geomSeries (n + 1) ^ 2 +
          X ^ (n + 1) * X ^ (n + 1) * geomSeries (n + 1) ^ 3)) := by ring
    rw [e, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- The Euler operator f ↦ x f'. -/
def th (f : PowerSeries ℤ) : PowerSeries ℤ := PowerSeries.mk fun m => (m : ℤ) * coeff m f

theorem coeff_th (f : PowerSeries ℤ) (m : ℕ) : coeff m (th f) = (m : ℤ) * coeff m f :=
  coeff_mk _ _

theorem th_mul (f g : PowerSeries ℤ) : th (f * g) = th f * g + f * th g := by
  ext m
  simp only [coeff_th, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]; push_cast; ring

theorem th_sub (f g : PowerSeries ℤ) : th (f - g) = th f - th g := by
  ext m; simp only [coeff_th, map_sub]; ring

theorem th_one : th 1 = 0 := by
  ext m; simp [coeff_th, coeff_one]

theorem th_X_pow (k : ℕ) : th (X ^ k) = C (k : ℤ) * X ^ k := by
  ext m
  rw [coeff_th, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · subst h; ring
  · ring

theorem th_C_mul_X_pow (a : ℤ) (k : ℕ) : th (C a * X ^ k) = C (a * k) * X ^ k := by
  ext m
  rw [coeff_th, coeff_C_mul, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · subst h; ring
  · ring

theorem th_sum (s : Finset ℕ) (f : ℕ → PowerSeries ℤ) :
    th (∑ k ∈ s, f k) = ∑ k ∈ s, th (f k) := by
  ext m; simp only [coeff_th, map_sum, Finset.mul_sum]

open OMA.S_oeis_a249120 in
def Lser (n : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ range n, C ((k : ℤ) + 1) * X ^ (k + 1) * geomSeries (k + 1)

theorem Lser_succ (n : ℕ) : Lser (n + 1) =
    Lser n + C ((n : ℤ) + 1) * X ^ (n + 1) * OMA.S_oeis_a249120.geomSeries (n + 1) := by
  simp only [Lser, sum_range_succ]

theorem th_qq (n : ℕ) : th (qq n ^ 3) = -(3 * (qq n ^ 3 * Lser n)) := by
  induction n with
  | zero => simp [qq, Lser, th_one]
  | succ n ih =>
    have hY : th (1 - X ^ (n + 1)) = -(C ((n : ℤ) + 1) * X ^ (n + 1)) := by
      rw [th_sub, th_one, th_X_pow]; push_cast; ring
    have h3 : th ((1 - X ^ (n + 1)) ^ 3) =
        3 * (1 - X ^ (n + 1)) ^ 2 * th (1 - X ^ (n + 1)) := by
      rw [pow_succ, th_mul, pow_two, th_mul]; ring
    have hg := geom_inv (n + 1) (by omega)
    rw [qq_succ, mul_pow, th_mul, ih, h3, hY, Lser_succ]
    linear_combination (3 * qq n ^ 3 * (1 - X ^ (n + 1)) ^ 2 * C ((n : ℤ) + 1) *
      X ^ (n + 1)) * hg

open OMA.S_oeis_a249120 in
theorem coeff_Lser (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    coeff m (Lser n) = (ArithmeticFunction.sigma 1 m : ℤ) := by
  have e : ∀ k ∈ range n, coeff m (C ((k : ℤ) + 1) * X ^ (k + 1) * geomSeries (k + 1)) =
      if k + 1 ∣ m then (k : ℤ) + 1 else 0 := by
    intro k _
    have hg := geom_eq (k + 1) (by omega)
    have e3 : (X ^ (k + 1) * geomSeries (k + 1) : PowerSeries ℤ) = geomSeries (k + 1) - 1 := by
      linear_combination -hg
    rw [mul_assoc, coeff_C_mul, e3, map_sub, geomSeries, coeff_mk, coeff_one,
      if_neg (show m ≠ 0 by omega)]
    split_ifs <;> ring
  have hsub : m.divisors ⊆ range (n + 1) := by
    intro d hd
    rw [mem_range]
    have := Nat.divisor_le hd
    omega
  have e2 : ∑ d ∈ m.divisors, (d : ℤ) =
      ∑ d ∈ range (n + 1), (if d ∈ m.divisors then (d : ℤ) else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  rw [Lser, map_sum, Finset.sum_congr rfl e, ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
    e2, sum_range_succ']
  simp [Nat.mem_divisors, show m ≠ 0 by omega]

theorem coeff_eq_of_dvd {A B : PowerSeries ℤ} (C' : PowerSeries ℤ) {n m : ℕ}
    (h : X ^ (n + 1) ∣ A - B) (hm : m ≤ n) : coeff m (A * C') = coeff m (B * C') := by
  have h2 : X ^ (n + 1) ∣ (A - B) * C' := dvd_mul_of_dvd_left h _
  rw [X_pow_dvd_iff] at h2
  have := h2 m (by omega)
  rw [sub_mul, map_sub, sub_eq_zero] at this
  exact this

theorem th_dvd {f : PowerSeries ℤ} {r : ℕ} (h : X ^ r ∣ f) : X ^ r ∣ th f := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_th, h m hm, mul_zero]

theorem th_J (n : ℕ) : th (J n) =
    ∑ k ∈ range (n + 1), C ((-1) ^ k * (2 * (k : ℤ) + 1) * (tri k : ℤ)) * X ^ tri k := by
  rw [J, th_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← th_C_mul_X_pow]
  congr 1
  simp [map_mul, map_pow, map_neg, map_add, map_one, map_natCast]

theorem three_S (k : ℕ) : (2 * k + 1) * tri k = 3 * OMA.S_oeis_a249120.a000330 k := by
  have h6 : 6 ∣ k * (k + 1) * (2 * k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) =
          k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) := by ring
      rw [e]
      exact dvd_add ih (dvd_mul_right 6 _)
  have h2 : 2 ∣ (k + 1) * k := by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
  have ht : tri k * 2 = (k + 1) * k := by
    rw [tri, Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel h2]
  have hs : OMA.S_oeis_a249120.a000330 k * 6 = k * (k + 1) * (2 * k + 1) := by
    rw [OMA.S_oeis_a249120.a000330, Nat.div_mul_cancel h6]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
  calc (2 * k + 1) * tri k * 2 = (2 * k + 1) * ((k + 1) * k) := by rw [mul_assoc, ht]
    _ = k * (k + 1) * (2 * k + 1) := by ring
    _ = OMA.S_oeis_a249120.a000330 k * 6 := hs.symm
    _ = 3 * OMA.S_oeis_a249120.a000330 k * 2 := by ring

theorem coeff_three_mul (m : ℕ) (f : PowerSeries ℤ) : coeff m (3 * f) = 3 * coeff m f := by
  rw [show (3 : PowerSeries ℤ) * f = f + f + f by ring, map_add, map_add]; ring

open OMA.S_oeis_a249120 in
theorem sigma_formula (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (ArithmeticFunction.sigma 1 m : ℤ) = ∑ k ∈ range (n + 1),
      (-1) ^ (k + 1) * (a000330 k : ℤ) * (if tri k ≤ m then a000716 (m - tri k) else 0) := by
  have h1 : th (qq n ^ 3) * GG n ^ 3 = -(3 * Lser n) := by
    rw [th_qq]
    have := qq_GG n
    linear_combination (-(3 * Lser n) * (qq n ^ 2 * GG n ^ 2 + qq n * GG n + 1)) * this
  have h2 := coeff_eq_of_dvd (A := th (qq n ^ 3)) (B := th (J n)) (GG n ^ 3)
    (by rw [← th_sub]; exact th_dvd (jacobi_cong n)) hmn
  rw [h1, th_J, Finset.sum_mul, map_sum] at h2
  rw [map_neg, coeff_three_mul, coeff_Lser n m hm hmn] at h2
  have e : ∀ k ∈ range (n + 1),
      coeff m (C ((-1) ^ k * (2 * (k : ℤ) + 1) * (tri k : ℤ)) * X ^ tri k * GG n ^ 3) =
        3 * -((-1) ^ (k + 1) * (a000330 k : ℤ) *
          (if tri k ≤ m then a000716 (m - tri k) else 0)) := by
    intro k _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    have h3 : (((2 * k + 1) * tri k : ℕ) : ℤ) = ((3 * a000330 k : ℕ) : ℤ) := by rw [three_S k]
    push_cast at h3
    split_ifs with h
    · rw [coeff_GG_pow _ _ (by omega)]
      linear_combination ((-1) ^ k * a000716 (m - tri k)) * h3
    · ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_neg_distrib] at h2
  apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
  linear_combination -h2

theorem inner_sum (f : ℕ → ℤ) (t : ℕ) (ht : 1 ≤ t) (n : ℕ) :
    ∑ m ∈ Icc 1 n, (if t ≤ m then f (m - t) else 0) =
      if t ≤ n then ∑ j ∈ range (n - t + 1), f j else 0 := by
  induction n with
  | zero => rw [if_neg (by omega)]; simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    by_cases h1 : t ≤ n
    · rw [if_pos h1, if_pos (show t ≤ n + 1 by omega), if_pos (show t ≤ n + 1 by omega),
        show n + 1 - t = n - t + 1 by omega, sum_range_succ (n := n - t + 1)]
    · by_cases h2 : t = n + 1
      · subst h2; simp
      · rw [if_neg h1, if_neg (show ¬ t ≤ n + 1 by omega), if_neg (show ¬ t ≤ n + 1 by omega)]
        simp

theorem a217_eq (k : ℕ) : OMA.S_oeis_a249120.a000217 k = tri k := by
  simp only [OMA.S_oeis_a249120.a000217, tri, Nat.choose_two_right, Nat.add_sub_cancel,
    mul_comm]

open OMA.S_oeis_a249120 in
theorem a024916_formula (n : ℕ) : (a024916 n : ℤ) = ∑ k ∈ range (n + 1),
    (-1) ^ (k + 1) * (a000330 k : ℤ) *
      (if tri k ≤ n then a210843 (n - tri k + 1) else 0) := by
  rw [a024916, Nat.cast_sum,
    Finset.sum_congr rfl fun m hm => sigma_formula n m (mem_Icc.1 hm).1 (mem_Icc.1 hm).2,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [a000330]
  · rw [inner_sum a000716 (tri k) (by have := tri_ge k; omega) n]
    split_ifs <;> simp [a210843]

end

open OMA.S_oeis_a249120 in
theorem solution_aux : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.Icc 1 (a003056 n), (-1 : ℤ) ^ (k - 1) * T n k = (a024916 n : ℤ) := by
  intro n _
  rw [a024916_formula]
  have hR : a000217 (a003056 n) ≤ n :=
    Nat.findGreatest_spec (P := fun k => a000217 k ≤ n) (Nat.zero_le n) (by simp [a000217])
  have hRn : a003056 n ≤ n := Nat.findGreatest_le n
  have hsub : Icc 1 (a003056 n) ⊆ range (n + 1) := by
    intro k hk
    rw [mem_Icc] at hk
    rw [mem_range]
    omega
  refine (Finset.sum_congr rfl fun k hk => ?_).trans (Finset.sum_subset hsub fun k hk hk' => ?_)
  · rw [mem_Icc] at hk
    have htk : tri k ≤ n := by
      rw [← a217_eq]
      refine le_trans ?_ hR
      rw [a217_eq, a217_eq]
      exact Nat.choose_le_choose 2 (by omega)
    rw [if_pos htk, T, a217_eq]
    have hs : (-1 : ℤ) ^ (k + 1) = (-1) ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; simp
    rw [hs]
    ring
  · rw [mem_range] at hk
    rw [mem_Icc] at hk'
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [a000330]
    · have hgt : a003056 n < k := by omega
      have hP : ¬ a000217 k ≤ n :=
        Nat.findGreatest_is_greatest (P := fun j => a000217 j ≤ n) (n := n) hgt (by omega)
      rw [a217_eq] at hP
      rw [if_neg hP, mul_zero]

end OMA.A249120Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a249120.main := OMA.A249120Proof.solution_aux
