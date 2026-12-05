import OMAStatements.S_oeis_a355870

-- Problem: A355870: G.f. A(x,y) = Sum_{n>=0} x^n/(1-y)^(2*n+1) * Sum_{k=0..3*n} T(n,k)*y^k satisfies: y = Sum_{n=-oo..+oo} (-1)^n * x^(n*(n+1)/2) * A(x,y)^n
-- Upstream: formal-conjectures statements/oeis-a355870.lean:0 (declaration OMA.S_oeis_a355870.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof outline (AI-assisted: Claude Code).
-- 1. Folding n with -1-n, the truncated theta sum G(A) = sum (-1)^n x^(n(n+1)/2) A^n factors as
--    G(A) = (A - 1) * Q(A), because G(1) = 0 (`G_eq`).
-- 2. Modulo y this forces A(x,0) = 1 (`eq_one_of`), so T(n,0) = 0 for n >= 1 and A - 1 = y * D.
-- 3. Cancelling y and reducing modulo y gives D(x,0) * J = 1, where
--    J = sum_{i>=0} (-1)^i (2i+1) x^(i(i+1)/2), and T(n,1) is the n-th coefficient of D(x,0).
-- 4. Jacobi's classical identity J = prod (1-x^k)^3 (`jac`, modulo x^(n+1)) is proved from the
--    q-binomial theorem (`qbinom`, Cauchy/Gauss) by differentiating at a root (`deriv_id`, `star`).

namespace OMA.P355870
open PowerSeries

section qbinom
variable {K : Type*} [CommRing K]

/-- Gaussian binomial coefficients, by the q-Pascal recurrence. -/
def gb (q : K) : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => gb q N j + q ^ (j + 1) * gb q N (j + 1)

lemma gb_zero (q : K) (N : ℕ) : gb q N 0 = 1 := by cases N <;> rfl

lemma gb_succ (q : K) (N j : ℕ) :
    gb q (N + 1) (j + 1) = gb q N j + q ^ (j + 1) * gb q N (j + 1) := rfl

lemma gb_eq_zero (q : K) : ∀ N j : ℕ, N < j → gb q N j = 0
  | 0, j + 1, _ => rfl
  | N + 1, j + 1, h => by
    rw [gb_succ, gb_eq_zero q N j (by omega), gb_eq_zero q N (j + 1) (by omega)]; simp

lemma gb_map {L : Type*} [CommRing L] (f : K →+* L) (q : K) :
    ∀ N j : ℕ, gb (f q) N j = f (gb q N j)
  | N, 0 => by simp [gb_zero]
  | 0, j + 1 => by simp [gb]
  | N + 1, j + 1 => by
    rw [gb_succ, gb_succ, gb_map f q N j, gb_map f q N (j + 1)]; simp

lemma tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

lemma tri_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

/-- The q-binomial theorem. -/
lemma qbinom (q : K) : ∀ (N : ℕ) (a t : K),
    ∏ k ∈ Finset.range N, (a - t * q ^ (k + 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * t ^ p.2 := by
  intro N
  induction N with
  | zero => intro a t; simp [gb_zero]
  | succ N ih =>
    intro a t
    have h1 := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    rw [h1] at h2
    simp only [gb_eq_zero q N (N + 1) (Nat.lt_succ_self N), gb_zero, mul_zero, zero_mul,
      zero_add] at h2
    have hk : ∀ k : ℕ, a - t * q ^ (k + 1 + 1) = a - (t * q) * q ^ (k + 1) := fun k => by ring
    rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [hk, ih a (t * q), Finset.sum_mul, gb_zero]
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2 *
            (a - t * q ^ (0 + 1)) -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q (N + 1) (p.2 + 1) *
            a ^ p.1 * t ^ (p.2 + 1) =
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ (p.1 + 1) * (t * q) ^ p.2 -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q N (p.2 + 1) *
            a ^ p.1 * (t * q) ^ (p.2 + 1) := by
      intro p _
      rw [gb_succ, tri_succ]
      ring
    have key2 := Finset.sum_congr rfl key
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key2
    simp only [pow_zero, mul_one, one_mul, Nat.zero_mul, Nat.zero_div] at h2 key2 ⊢
    linear_combination key2 + h2

/-- The finite product `(q;q)_k`. -/
def P (q : K) (k : ℕ) : K := ∏ j ∈ Finset.range k, (1 - q ^ (j + 1))

lemma P_succ (q : K) (k : ℕ) : P q (k + 1) = P q k * (1 - q ^ (k + 1)) :=
  Finset.prod_range_succ _ _

lemma gb_prod (q : K) : ∀ N j r : ℕ, j + r = N → gb q N j * P q j * P q r = P q N
  | 0, j, r, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
    simp [gb_zero, P]
  | N + 1, 0, r, h => by
    obtain rfl : r = N + 1 := by omega
    simp [gb_zero, P]
  | N + 1, j + 1, 0, h => by
    obtain rfl : j = N := by omega
    have h1 := gb_prod q j j 0 (by omega)
    rw [gb_succ, gb_eq_zero q j (j + 1) (by omega), P_succ q j]
    linear_combination (1 - q ^ (j + 1)) * h1
  | N + 1, j + 1, r + 1, h => by
    obtain rfl : N = j + r + 1 := by omega
    have h1 := gb_prod q (j + r + 1) j (r + 1) (by omega)
    have h2 := gb_prod q (j + r + 1) (j + 1) r (by omega)
    rw [P_succ q r] at h1
    rw [P_succ q j] at h2
    rw [gb_succ, P_succ q j, P_succ q r, P_succ q (j + r + 1)]
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (r + 1)) * h2

lemma prod_neg_pow (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (-q ^ (k + 1)) = (-1) ^ m * q ^ (m * (m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, tri_succ]; ring

lemma prodU (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1)) =
      (-1) ^ m * q ^ (m * (m + 1) / 2) * P q m := by
  have hr := Finset.prod_range_reflect (fun j => 1 - q ^ (j + 1)) m
  rw [← prod_neg_pow, P, ← hr, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have : q ^ (m + 1) = q ^ (k + 1) * q ^ (m - 1 - k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma prodV (q : K) (m : ℕ) :
    ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1)) =
      (q ^ (m + 1)) ^ m * P q m := by
  rw [Finset.prod_Ico_eq_prod_range, show 2 * m + 1 - (m + 1) = m by omega, P,
    show (q ^ (m + 1)) ^ m = ∏ _k ∈ Finset.range m, q ^ (m + 1) by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [show m + 1 + k + 1 = (m + 1) + (k + 1) by ring, pow_add]; ring

lemma deriv_id (q : K) (m : ℕ) :
    (∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1))) * (-q ^ (m + 1) *
        ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1),
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 * (q ^ (m + 1)) ^ p.1 *
          (p.2 : K) := by
  have h := qbinom (Polynomial.C q) (2 * m + 1) (Polynomial.C (q ^ (m + 1))) Polynomial.X
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : m ≤ 2 * m + 1),
    Finset.prod_eq_prod_Ico_succ_bot (by omega : m < 2 * m + 1)] at h
  have hterm : ∀ p : ℕ × ℕ,
      (-1 : Polynomial K) ^ p.2 * Polynomial.C q ^ (p.2 * (p.2 + 1) / 2) *
          gb (Polynomial.C q) (2 * m + 1) p.2 * Polynomial.C (q ^ (m + 1)) ^ p.1 *
          Polynomial.X ^ p.2 =
        Polynomial.C ((-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 *
          (q ^ (m + 1)) ^ p.1) * Polynomial.X ^ p.2 := by
    intro p
    rw [gb_map Polynomial.C]; simp
  simp only [hterm] at h
  have h' := congrArg (fun F => Polynomial.eval 1 (Polynomial.derivative F)) h
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
    zero_sub, one_mul, mul_zero, zero_mul,
    sub_self, add_zero, zero_add, Polynomial.eval_neg] at h'
  rw [← h']

lemma anti_fold {α : Type*} [AddCommMonoid α] (F : ℕ × ℕ → α) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1), F p =
      ∑ i ∈ Finset.range (m + 1), (F (m - i, m + 1 + i) + F (m + 1 + i, m - i)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_add_sum_Ico (fun k => F (k, 2 * m + 1 - k))
      (show m + 1 ≤ (2 * m + 1).succ by omega), Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show m + 1 - 1 - i = m - i by omega, show 2 * m + 1 - (m - i) = m + 1 + i by omega]
  · rw [Finset.sum_Ico_eq_sum_range, show (2 * m + 1).succ - (m + 1) = m + 1 by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show 2 * m + 1 - (m + 1 + i) = m - i by omega]

lemma ex1 (i d : ℕ) : (i + d + 1 + i) * (i + d + 1 + i + 1) / 2 + (i + d + 1) * d =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two (i + d + 1 + i)
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

lemma ex2 (i d : ℕ) : d * (d + 1) / 2 + (i + d + 1) * (i + d + 1 + i) =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two d
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

/-- Finite form of Jacobi's identity for `(q;q)^3`. -/
lemma star [IsDomain K] (q : K) (hq : q ≠ 0) (m : ℕ) :
    P q m ^ 2 = ∑ i ∈ Finset.range (m + 1), (-1) ^ i * q ^ (i * (i + 1) / 2) *
      (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
        ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i)) := by
  have h := deriv_id q m
  rw [prodU, prodV, anti_fold] at h
  dsimp only at h
  have hs : ∀ i ∈ Finset.range (m + 1),
      ((-1) ^ (m + 1 + i) * q ^ ((m + 1 + i) * (m + 1 + i + 1) / 2) *
          gb q (2 * m + 1) (m + 1 + i) * (q ^ (m + 1)) ^ (m - i) * ((m + 1 + i : ℕ) : K) +
        (-1) ^ (m - i) * q ^ ((m - i) * (m - i + 1) / 2) * gb q (2 * m + 1) (m - i) *
          (q ^ (m + 1)) ^ (m + 1 + i) * ((m - i : ℕ) : K)) =
      ((-1) ^ (m + 1) * q ^ (m * (m + 1) / 2 + (m + 1) * (m + 1))) *
        ((-1) ^ i * q ^ (i * (i + 1) / 2) *
          (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
            ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i))) := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp only [Nat.add_sub_cancel_left]
    have hp1 : q ^ ((i + d + 1 + i) * (i + d + 1 + i + 1) / 2) * (q ^ (i + d + 1)) ^ d =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex1]
    have hp2 : q ^ (d * (d + 1) / 2) * (q ^ (i + d + 1)) ^ (i + d + 1 + i) =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex2]
    have hsq : (-1 : K) ^ i * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hsgn : (-1 : K) ^ (i + d + 1 + i) = -(-1) ^ d := by
      rw [show i + d + 1 + i = 2 * i + d + 1 by ring, pow_succ, pow_add, pow_mul]; simp
    rw [hsgn]
    linear_combination
      (-(-1) ^ d * gb q (2 * (i + d) + 1) (i + d + 1 + i) *
        ((i + d + 1 + i : ℕ) : K)) * hp1 +
      ((-1) ^ d * gb q (2 * (i + d) + 1) d * ((d : ℕ) : K)) * hp2 +
      ((-1) ^ d * q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) *
        q ^ (i * (i + 1) / 2) * (((i + d + 1 + i : ℕ) : K) * gb q (2 * (i + d) + 1) (i + d + 1 + i)
          - ((d : ℕ) : K) * gb q (2 * (i + d) + 1) d)) * hsq
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum] at h
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero (m * (m + 1) / 2 + (m + 1) * (m + 1)) hq)) ?_
  rw [← h]; ring

end qbinom


section jacobi

/-- Reduction of integer power series modulo `x^(n+1)`. -/
noncomputable def pr (n : ℕ) :
    PowerSeries ℤ →+* (PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) :=
  Ideal.Quotient.mk _

lemma pr_X_pow (n k : ℕ) (h : n < k) : pr n (X ^ k) = 0 := by
  rw [pr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow X h

lemma pr_eq (n : ℕ) (f g : PowerSeries ℤ) (h : pr n f = pr n g) : coeff n f = coeff n g := by
  rw [pr, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have h' := h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h'

lemma pr_P (n : ℕ) : ∀ k : ℕ, n ≤ k → pr n (P X k) = pr n (P X n) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [P_succ, map_mul, ih, map_sub, map_one, pr_X_pow n (k + 1) (by omega), sub_zero, mul_one]

lemma constantCoeff_P (n : ℕ) : constantCoeff (P (X : PowerSeries ℤ) n) = 1 := by
  simp [P, map_prod]

lemma isUnit_pr_P (n : ℕ) : IsUnit (pr n (P X n)) := by
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_P]
  exact isUnit_one

lemma pr_gb (n j r : ℕ) (hj : n ≤ j) (hr : n ≤ r) :
    pr n (gb X (j + r) j) * pr n (P X n) = 1 := by
  have h := congrArg (pr n) (gb_prod (X : PowerSeries ℤ) (j + r) j r rfl)
  rw [map_mul, map_mul, pr_P n j hj, pr_P n r hr, pr_P n (j + r) (by omega)] at h
  exact (isUnit_pr_P n).mul_right_cancel (h.trans (one_mul _).symm)

/-- Partial sums of Jacobi's series `∑ (-1)^i (2i+1) x^(i(i+1)/2)`. -/
noncomputable def J (M : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range M, (-1) ^ i * ((2 * i + 1 : ℕ) : PowerSeries ℤ) * X ^ (i * (i + 1) / 2)

lemma le_tri (i : ℕ) : i ≤ i * (i + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases i with _ | i
  · simp
  · nlinarith

lemma pr_J (n : ℕ) : ∀ M : ℕ, n + 1 ≤ M → pr n (J M) = pr n (J (n + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have := le_tri M
    rw [J, Finset.sum_range_succ, map_add, map_mul, pr_X_pow n _ (by omega), mul_zero, add_zero]
    exact ih

/-- Jacobi's identity `(x;x)^3 = ∑ (-1)^i (2i+1) x^(i(i+1)/2)`, modulo `x^(n+1)`. -/
lemma jac (n : ℕ) : pr n (P X n) ^ 3 = pr n (J (n + 1)) := by
  rw [← pr_J n (2 * n + 1) (by omega)]
  have h := congrArg (pr n) (star (X : PowerSeries ℤ) X_ne_zero (2 * n))
  rw [map_pow, pr_P n (2 * n) (by omega), map_sum] at h
  rw [show pr n (P X n) ^ 3 = pr n (P X n) ^ 2 * pr n (P X n) from pow_succ _ 2, h,
    Finset.sum_mul, J, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases hin : i ≤ n
  · have g1 := pr_gb n (2 * n + 1 + i) (2 * n - i) (by omega) (by omega)
    have g2 := pr_gb n (2 * n - i) (2 * n + 1 + i) (by omega) (by omega)
    rw [show 2 * n + 1 + i + (2 * n - i) = 2 * (2 * n) + 1 by omega] at g1
    rw [show 2 * n - i + (2 * n + 1 + i) = 2 * (2 * n) + 1 by omega] at g2
    have hc : ((2 * n + 1 + i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) -
        ((2 * n - i : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) =
        ((2 * i + 1 : ℕ) : PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ (n + 1)}) := by
      rw [← Nat.cast_sub (by omega)]; congr 1; omega
    simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, mul_assoc, sub_mul,
      g1, g2, mul_one, hc]
    ring
  · have := le_tri i
    simp only [map_mul, pr_X_pow n (i * (i + 1) / 2) (by omega), mul_zero, zero_mul]

end jacobi

section main

lemma sum_Ico_fold {α : Type*} [AddCommMonoid α] (f : ℤ → α) (M : ℕ) :
    ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), f n = ∑ i ∈ Finset.range M, (f i + f (-1 - i)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hset : Finset.Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-1 - (M : ℤ)) (insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    abel

variable {R : Type*} [CommRing R]

lemma term_pair (A : (PowerSeries R)ˣ) (i : ℕ) :
    ((((i : ℤ).negOnePow : ℤˣ) : ℤ) : PowerSeries R) * X ^ ((i : ℤ) * ((i : ℤ) + 1) / 2).toNat *
        ((A ^ (i : ℤ) : (PowerSeries R)ˣ) : PowerSeries R) +
      ((((-1 - (i : ℤ)).negOnePow : ℤˣ) : ℤ) : PowerSeries R) *
        X ^ ((-1 - (i : ℤ)) * ((-1 - (i : ℤ)) + 1) / 2).toNat *
        ((A ^ (-1 - (i : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R) =
    (-1) ^ i * X ^ (i * (i + 1) / 2) *
      ((A : PowerSeries R) ^ i - ((A⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ (i + 1)) := by
  have e1 : ((i : ℤ) * ((i : ℤ) + 1) / 2).toNat = i * (i + 1) / 2 := by
    have : (i : ℤ) * ((i : ℤ) + 1) / 2 = ((i * (i + 1) / 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  have e2 : (-1 - (i : ℤ)) * ((-1 - (i : ℤ)) + 1) = (i : ℤ) * ((i : ℤ) + 1) := by ring
  have s2 : (-1 - (i : ℤ)).negOnePow = -(i : ℤ).negOnePow := by
    rw [Int.negOnePow_sub, Int.negOnePow_neg, Int.negOnePow_one]; simp
  have z2 : A ^ (-1 - (i : ℤ)) = A⁻¹ ^ (i + 1) := by
    rw [show (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  rw [e2, e1, s2, z2, zpow_natCast, Units.val_neg, Int.cast_neg, Int.cast_negOnePow_natCast]
  push_cast
  ring

/-- The cofactor of `a - 1` in the truncated theta sum. -/
noncomputable def Q (a b : PowerSeries R) (M : ℕ) : PowerSeries R :=
  ∑ i ∈ Finset.range M, (-1) ^ i * X ^ (i * (i + 1) / 2) *
    (∑ j ∈ Finset.range i, a ^ j + b * ∑ j ∈ Finset.range (i + 1), b ^ j)

lemma factor (a b : PowerSeries R) (hab : a * b = 1) (i : ℕ) :
    a ^ i - b ^ (i + 1) =
      (a - 1) * (∑ j ∈ Finset.range i, a ^ j + b * ∑ j ∈ Finset.range (i + 1), b ^ j) := by
  have h1 := mul_geom_sum a i
  have h2 := mul_neg_geom_sum b (i + 1)
  linear_combination (-1 : PowerSeries R) * h1 - h2 - (∑ j ∈ Finset.range (i + 1), b ^ j) * hab

lemma G_eq (A : (PowerSeries R)ˣ) (M : ℕ) :
    ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      (((n.negOnePow : ℤˣ) : ℤ) : PowerSeries R) * X ^ (n * (n + 1) / 2).toNat *
        ((A ^ n : (PowerSeries R)ˣ) : PowerSeries R) =
    ((A : PowerSeries R) - 1) * Q (A : PowerSeries R) ((A⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) M := by
  rw [sum_Ico_fold, Q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [term_pair, factor _ _ (Units.mul_inv A) i]
  ring

lemma constQ (a b : PowerSeries R) (M : ℕ) :
    constantCoeff (Q a b (M + 1)) = constantCoeff b := by
  rw [Q, Finset.sum_range_succ', map_add, map_sum, Finset.sum_eq_zero]
  · simp
  · intro i _
    have : (i + 1) * (i + 1 + 1) / 2 ≠ 0 := by rw [tri_succ]; omega
    simp [this]

lemma Q_map {R' : Type*} [CommRing R'] (f : R →+* R') (a b : PowerSeries R) (M : ℕ) :
    PowerSeries.map f (Q a b M) = Q (PowerSeries.map f a) (PowerSeries.map f b) M := by
  simp [Q, map_sum]

lemma Q_one (M : ℕ) : Q (1 : PowerSeries ℤ) 1 M = J M := by
  simp only [Q, J, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

lemma eq_one_of (a b : PowerSeries ℤ) (hab : a * b = 1)
    (h : ∀ N : ℕ, coeff N ((a - 1) * Q a b (N + 1)) = 0) : a = 1 := by
  have hb : constantCoeff b ≠ 0 := by
    intro h0
    have := congrArg constantCoeff hab
    simp [h0] at this
  suffices hs : ∀ N : ℕ, coeff N (a - 1) = 0 by
    ext N
    have := hs N
    rw [map_sub] at this
    exact sub_eq_zero.mp this
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hN := h N
    rw [coeff_mul, Finset.sum_eq_single (N, 0)] at hN
    · rw [coeff_zero_eq_constantCoeff_apply, constQ] at hN
      exact (mul_eq_zero.mp hN).resolve_right hb
    · rintro ⟨x, y⟩ hp hne
      have hxy := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hx : x < N := by
        rcases Nat.eq_zero_or_pos y with hy | hy
        · exact absurd (by subst hy; simp at hxy; simp [hxy]) hne
        · simp at hxy; omega
      rw [ih x hx, zero_mul]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero N)) hnot

lemma prod_Icc_range (f : ℕ → PowerSeries ℤ) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, f k = ∏ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

end main

end OMA.P355870

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a355870.main := by
  intro A hA n hn
  have H : ∀ N M : ℕ, N < M →
      coeff N (((A : PowerSeries (PowerSeries ℤ)) - 1) *
        OMA.P355870.Q (A : PowerSeries (PowerSeries ℤ))
          ((A⁻¹ : (PowerSeries (PowerSeries ℤ))ˣ) : PowerSeries (PowerSeries ℤ)) M) =
      coeff N (C (X : PowerSeries ℤ)) := by
    intro N M h
    rw [← OMA.P355870.G_eq]
    exact hA N M h
  generalize hae : (A : PowerSeries (PowerSeries ℤ)) = a at H ⊢
  generalize hbe : ((A⁻¹ : (PowerSeries (PowerSeries ℤ))ˣ) : PowerSeries (PowerSeries ℤ)) = b at H
  have hab : a * b = 1 := by rw [← hae, ← hbe]; exact Units.mul_inv A
  have hφab : PowerSeries.map (constantCoeff (R := ℤ)) a *
      PowerSeries.map (constantCoeff (R := ℤ)) b = 1 := by
    rw [← map_mul, hab, map_one]
  have ha1 : PowerSeries.map (constantCoeff (R := ℤ)) a = 1 := by
    apply OMA.P355870.eq_one_of _ _ hφab
    intro N
    have h1 := congrArg (constantCoeff (R := ℤ)) (H N (N + 1) (Nat.lt_succ_self N))
    rw [← coeff_map, map_mul, map_sub, map_one, OMA.P355870.Q_map] at h1
    rw [h1, coeff_C]
    split_ifs <;> simp
  have hb1 : PowerSeries.map (constantCoeff (R := ℤ)) b = 1 := by
    rw [ha1, one_mul] at hφab; exact hφab
  have h0 : ∀ N : ℕ, constantCoeff (coeff N (a - 1)) = 0 := by
    intro N
    have h1 : coeff N (PowerSeries.map (constantCoeff (R := ℤ)) (a - 1)) = 0 := by
      rw [map_sub, ha1, map_one, sub_self, map_zero]
    rwa [coeff_map] at h1
  obtain ⟨D, hD⟩ : ∃ D : PowerSeries (PowerSeries ℤ), a - 1 = C X * D := by
    refine ⟨PowerSeries.mk fun N => PowerSeries.mk fun p => coeff (p + 1) (coeff N (a - 1)), ?_⟩
    apply PowerSeries.ext
    intro N
    rw [coeff_C_mul, coeff_mk]
    conv_lhs => rw [eq_X_mul_shift_add_const (coeff N (a - 1))]
    rw [h0, map_zero, add_zero]
  have hQ : ∀ M : ℕ, PowerSeries.map (constantCoeff (R := ℤ)) (OMA.P355870.Q a b M) =
      OMA.P355870.J M := by
    intro M
    rw [OMA.P355870.Q_map, ha1, hb1, OMA.P355870.Q_one]
  have key : ∀ N M : ℕ, N < M →
      coeff N (PowerSeries.map (constantCoeff (R := ℤ)) D * OMA.P355870.J M) =
        if N = 0 then 1 else 0 := by
    intro N M h
    have h1 := H N M h
    rw [hD, mul_assoc, coeff_C_mul, coeff_C] at h1
    have h2 := congrArg (coeff 1) h1
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      ← coeff_map, map_mul, hQ] at h2
    rw [h2]
    split_ifs <;> simp
  have hT : coeff 1 (coeff n a * (1 - X) ^ (2 * n + 1)) =
      coeff n (PowerSeries.map (constantCoeff (R := ℤ)) D) := by
    have hn0 : n ≠ 0 := by omega
    have hc : constantCoeff (coeff n a) = 0 := by
      have h1 := h0 n
      rwa [map_sub, map_sub, coeff_one, if_neg hn0, map_zero, sub_zero] at h1
    have hf : coeff n a = X * PowerSeries.mk fun p => coeff (p + 1) (coeff n a) := by
      conv_lhs => rw [eq_X_mul_shift_add_const (coeff n a)]
      rw [hc, map_zero, add_zero]
    have hd : coeff n (a - 1) = X * coeff n D := by rw [hD, coeff_C_mul]
    have hd' : coeff 1 (coeff n a) = constantCoeff (coeff n D) := by
      have h1 := congrArg (coeff 1) hd
      rwa [map_sub, map_sub, coeff_one, if_neg hn0, map_zero, sub_zero,
        show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h1
    rw [coeff_map, ← hd', hf, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_succ_X_mul]
    simp
  have hdiv : OMA.P355870.pr n (PowerSeries.map (constantCoeff (R := ℤ)) D) *
      OMA.P355870.pr n (OMA.P355870.J (n + 1)) = 1 := by
    rw [← map_mul, ← map_one (OMA.P355870.pr n), OMA.P355870.pr, Ideal.Quotient.eq,
      Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro N hN
    rw [map_sub, key N (n + 1) hN, coeff_one, sub_self]
  have hW : OMA.P355870.P (X : PowerSeries ℤ) n ^ 3 *
      invOfUnit (∏ k ∈ Finset.Icc 1 n, (1 - (X : PowerSeries ℤ) ^ k) ^ 3) 1 = 1 := by
    have hprod : ∏ k ∈ Finset.Icc 1 n, (1 - (X : PowerSeries ℤ) ^ k) ^ 3 =
        OMA.P355870.P (X : PowerSeries ℤ) n ^ 3 := by
      rw [Finset.prod_pow, OMA.P355870.prod_Icc_range, OMA.P355870.P]
    rw [hprod]
    exact mul_invOfUnit _ 1 (by rw [map_pow, OMA.P355870.constantCoeff_P]; simp)
  rw [hT, OMA.S_oeis_a355870.a000716]
  apply OMA.P355870.pr_eq
  calc OMA.P355870.pr n (PowerSeries.map (constantCoeff (R := ℤ)) D)
      = OMA.P355870.pr n (PowerSeries.map (constantCoeff (R := ℤ)) D) *
          (OMA.P355870.pr n (OMA.P355870.P X n) ^ 3 * OMA.P355870.pr n
            (invOfUnit (∏ k ∈ Finset.Icc 1 n, (1 - (X : PowerSeries ℤ) ^ k) ^ 3) 1)) := by
        rw [← map_pow, ← map_mul, hW, map_one, mul_one]
    _ = (OMA.P355870.pr n (PowerSeries.map (constantCoeff (R := ℤ)) D) *
          OMA.P355870.pr n (OMA.P355870.J (n + 1))) * OMA.P355870.pr n
            (invOfUnit (∏ k ∈ Finset.Icc 1 n, (1 - (X : PowerSeries ℤ) ^ k) ^ 3) 1) := by
        rw [OMA.P355870.jac]; ring
    _ = _ := by rw [hdiv, one_mul]
